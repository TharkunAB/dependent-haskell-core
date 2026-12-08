{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Plain algebraic syntax and source-table functions for contextual,
proof-carrying superoptimization of Dependent Core and Tromp BLC.

Kept in a dedicated plain-ADT module so every rewrite, bit-length guard,
hoisting plan, and helper predicate exports compiled source tables before
"DHCore.Dep.Superopt.Core" and "DHCore.Dep.Superopt.Lower" use them in types.
-}
module DHCore.Dep.Superopt.Syntax (
    -- * Monotonic BLC bit-length comparison and guards
    leNatBool (..),
    ltNatBool (..),
    chooseSmallerIf (..),
    chooseSmaller (..),
    isPureLam (..),
    varsBelowL (..),
    closedL (..),

    -- * Scoped dead-branch lowering and retained-case refinement stripping
    deadBranchTerm (..),
    stripDeadLamAtZero (..),
    stripDeadLamAtWrap (..),
    stripDeadLamAt (..),
    combineStrip (..),
    stripCaseRAlts (..),

    -- * Generalized proof-carrying CSE hoisting over arbitrary scopes
    abstractSubMatch (..),
    abstractSub (..),
    hoistOnePure (..),
    hoistOne (..),
    hoistCandidates (..),
    HoistPlan (..),
    applyHoistPlan (..),
    hasSubterm (..),
    collectRepeatAcc (..),
    collectRepeated (..),
    autoHoistPlan (..),

    -- * End-to-end BLC superoptimization wrappers
    superoptBLCWithPlan (..),
    superoptBLC (..),

    -- * Plain Core-level syntactic helpers for superoptimization
    listLenNat (..),
    eqExprBool (..),
    eqExprsBool (..),
    isTrivialExpr (..),
    countUseAlts (..),
    isIdentityVarSpine (..),
    peelLamRBody (..),
    stripTrailingCoLam (..),
    stripCaseRCoreAlts (..),

    -- * Counterexample signatures and terms (for SourceTable reduction in Core.hs)
    efixReflSig (..),
    efixReflLoop (..),
    efixReflCaseExpr (..),
    keepBotSig (..),
    keepBotLoop (..),
    keepBotCaseExprWith (..),
    keepBotCaseExpr (..),
) where

import DHCore.Dep.Comb.BLCSyntax (
    blcBitLen (..),
    countFreeL (..),
    elimYLam (..),
    eqLTerm (..),
    hoistDup (..),
    optLamIter (..),
 )
import DHCore.Dep.Comb.Lambda (
    LTerm (..),
    lId (..),
    shiftLN (..),
    substL (..),
 )
import DHCore.Dep.Hilbert.Syntax (andBool (..), orBool (..))
import DHCore.Dep.Sig (Con (..), Decl (..), Eqn (..), Sig, Slot (..))
import DHCore.Dep.Syntax (Co (..), Expr (..), Kind (..), RetVis (..), TermMode (..), Ty (..), tConApp (..), termModeTag (..))
import DHCore.Type (shiftVar (..))
import Data.Nat.Dependent (Nat (..), eqNat (..))
import GHC.List (List)

{- Note [Proof-carrying HoistPlan and generalized CSE hoisting]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'BLCSyntax.hoistDup' only hoists adjacent identical compound arguments
@LApp (LApp e x) x@. Real compiled Core closures such as @checkLFDag.blc@
contain repeated closed helpers (inlined @eqNat@, @plus@, @Y_Tromp@) and
repeated locally-scoped projections (such as mutual-group tuple selectors)
at arbitrary positions inside a lambda body.

'abstractSub d sub t' replaces every occurrence of @shiftLN d sub@ inside @t@
with @LVar d@ while shifting all non-matching variables with @shiftVar d@.
By structural induction on @t@, @substL d (shiftLN d sub) (abstractSub d sub t)@
equals @t@ unconditionally, even when @sub@ contains free variables from the
enclosing scope. Therefore @LApp (LLam (abstractSub Zero sub body)) sub@
beta-reduces back to @body@ in one 'BetaRoot' step.

A 'HoistPlan' separates untrusted candidate discovery (for example a fast
host frequency table) from kernel verification: 'applyHoistPlan' checks
'isPureLam' and 'chooseSmaller' (strict 'blcBitLen' decrease) at every node,
guaranteeing 'PureLam', exact backward 'BetaStepsTo', and bit-length
monotonicity ('LE (blcBitLen opt) (blcBitLen base)') with zero trust in the
plan generator.
-}

-- ---------------------------------------------------------------------------
-- Monotonic BLC bit-length comparison and guards
-- ---------------------------------------------------------------------------

-- | Decide @m <= n@ on Peano naturals.
leNatBool :: Nat -> Nat -> Bool
leNatBool Zero _ = True
leNatBool (Succ _) Zero = False
leNatBool (Succ m) (Succ n) = leNatBool m n

-- | Decide @m < n@ on Peano naturals.
ltNatBool :: Nat -> Nat -> Bool
ltNatBool m n = leNatBool (Succ m) n

-- | Helper for 'chooseSmaller' branching on strict bit-length decrease.
chooseSmallerIf :: LTerm -> LTerm -> Bool -> LTerm
chooseSmallerIf _ cand True = cand
chooseSmallerIf base _ False = base

-- | Return @cand@ only when its BLC bit length is strictly smaller than @base@.
chooseSmaller :: LTerm -> LTerm -> LTerm
chooseSmaller base cand = chooseSmallerIf base cand (ltNatBool (blcBitLen cand) (blcBitLen base))

-- | Decide whether an 'LTerm' contains no 'LY' or 'LProbe' nodes.
isPureLam :: LTerm -> Bool
isPureLam (LVar _) = True
isPureLam (LLam b) = isPureLam b
isPureLam (LApp f a) = andBool (isPureLam f) (isPureLam a)
isPureLam LY = False
isPureLam (LProbe _) = False

-- | Decide whether every free variable of an 'LTerm' is strictly below @depth@.
varsBelowL :: Nat -> LTerm -> Bool
varsBelowL depth (LVar x) = ltNatBool x depth
varsBelowL depth (LLam b) = varsBelowL (Succ depth) b
varsBelowL depth (LApp f a) = andBool (varsBelowL depth f) (varsBelowL depth a)
varsBelowL _ LY = True
varsBelowL _ (LProbe _) = True

-- | Decide whether an 'LTerm' is closed (zero free variables).
closedL :: LTerm -> Bool
closedL = varsBelowL Zero

-- ---------------------------------------------------------------------------
-- Scoped dead-branch lowering and retained-case refinement stripping
-- ---------------------------------------------------------------------------

{- | Smallest well-scoped pure 'LTerm' for an unreachable GADT branch at
de Bruijn binder depth @depth@. Emits the 2-bit variable @LVar Zero@ when
@depth > 0@ and closed 4-bit @lId@ when @depth == 0@.
-}
deadBranchTerm :: Nat -> LTerm
deadBranchTerm Zero = LLam (LVar Zero)
deadBranchTerm (Succ _) = LVar Zero

-- | Helper for 'stripDeadLamAt' at depth @Zero@.
stripDeadLamAtZero :: LTerm -> Bool -> Maybe LTerm
stripDeadLamAtZero b True = Just (substL Zero (LLam (LVar Zero)) b)
stripDeadLamAtZero _ False = Nothing

-- | Helper for 'stripDeadLamAt' wrapping a stripped lambda body.
stripDeadLamAtWrap :: Maybe LTerm -> Maybe LTerm
stripDeadLamAtWrap (Just b') = Just (LLam b')
stripDeadLamAtWrap Nothing = Nothing

{- | Strip a dead lambda binder at depth @n@ (zero free occurrences of that
binder), lowering variables above it via 'substL'. Returns 'Nothing' when
the binder is used or the term does not have @n + 1@ leading lambdas.
-}
stripDeadLamAt :: Nat -> LTerm -> Maybe LTerm
stripDeadLamAt Zero (LLam b) = stripDeadLamAtZero b (eqNat (countFreeL Zero b) Zero)
stripDeadLamAt Zero (LVar _) = Nothing
stripDeadLamAt Zero (LApp _ _) = Nothing
stripDeadLamAt Zero LY = Nothing
stripDeadLamAt Zero (LProbe _) = Nothing
stripDeadLamAt (Succ n) (LLam b) = stripDeadLamAtWrap (stripDeadLamAt n b)
stripDeadLamAt (Succ _) (LVar _) = Nothing
stripDeadLamAt (Succ _) (LApp _ _) = Nothing
stripDeadLamAt (Succ _) LY = Nothing
stripDeadLamAt (Succ _) (LProbe _) = Nothing

-- | Combine a stripped head alternative and stripped tail list.
combineStrip :: Maybe LTerm -> Maybe (List LTerm) -> Maybe (List LTerm)
combineStrip (Just h) (Just ts) = Just (h : ts)
combineStrip Nothing _ = Nothing
combineStrip (Just _) Nothing = Nothing

{- | Strip the dead refinement-coercion lambda at the declared field arity of
every alternative in a retained match ('RCaseR'). Returns 'Nothing' if any
alternative cannot be stripped cleanly.
-}
stripCaseRAlts :: List Nat -> List LTerm -> Maybe (List LTerm)
stripCaseRAlts [] [] = Just []
stripCaseRAlts (ar : ars) (alt : alts) = combineStrip (stripDeadLamAt ar alt) (stripCaseRAlts ars alts)
stripCaseRAlts [] (_ : _) = Nothing
stripCaseRAlts (_ : _) [] = Nothing

-- ---------------------------------------------------------------------------
-- Generalized proof-carrying CSE hoisting over arbitrary scopes
-- ---------------------------------------------------------------------------

-- | Helper for 'abstractSub' branching on structural equality with @shiftLN d sub@.
abstractSubMatch :: Nat -> LTerm -> LTerm -> Bool -> LTerm
abstractSubMatch d _ _ True = LVar d
abstractSubMatch d sub (LVar x) False = LVar (shiftVar d x)
abstractSubMatch d sub (LLam b) False = LLam (abstractSub (Succ d) sub b)
abstractSubMatch d sub (LApp f a) False = LApp (abstractSub d sub f) (abstractSub d sub a)
abstractSubMatch _ _ LY False = LY
abstractSubMatch _ _ (LProbe k) False = LProbe k

{- | Abstract every occurrence of @shiftLN d sub@ inside @t@ to @LVar d@,
shifting all remaining variables at or above @d@.
-}
abstractSub :: Nat -> LTerm -> LTerm -> LTerm
abstractSub d sub t = abstractSubMatch d sub t (eqLTerm t (shiftLN d sub))

-- | Guard 'hoistOne' on 'isPureLam' so arbitrary untrusted plans preserve 'PureLam'.
hoistOnePure :: LTerm -> LTerm -> Bool -> LTerm
hoistOnePure _ body False = body
hoistOnePure sub body True = chooseSmaller body (LApp (LLam (abstractSub Zero sub body)) sub)

{- | Hoist one pure candidate subterm @sub@ out of @body@ when doing so
strictly reduces 'blcBitLen'.
-}
hoistOne :: LTerm -> LTerm -> LTerm
hoistOne sub body = hoistOnePure sub body (isPureLam sub)

-- | Fold 'hoistOne' across a list of candidate subterms.
hoistCandidates :: List LTerm -> LTerm -> LTerm
hoistCandidates [] body = body
hoistCandidates (c : cs) body = hoistCandidates cs (hoistOne c body)

{- | Untrusted tree of hoisting candidate lists verified node-by-node by
'applyHoistPlan'. See Note [Proof-carrying HoistPlan and generalized CSE hoisting].
-}
data HoistPlan
    = HPHere (List LTerm)
    | HPLam (List LTerm) HoistPlan
    | HPApp (List LTerm) HoistPlan HoistPlan
    deriving (Eq, Show)

-- | Apply a 'HoistPlan' bottom-up while enforcing 'PureLam' and strict 'blcBitLen' decrease.
applyHoistPlan :: HoistPlan -> LTerm -> LTerm
applyHoistPlan (HPHere cs) t = hoistCandidates cs t
applyHoistPlan (HPLam cs p) (LLam b) = hoistCandidates cs (LLam (applyHoistPlan p b))
applyHoistPlan (HPLam cs _) t = hoistCandidates cs t
applyHoistPlan (HPApp cs pf pa) (LApp f a) = hoistCandidates cs (LApp (applyHoistPlan pf f) (applyHoistPlan pa a))
applyHoistPlan (HPApp cs _ _) t = hoistCandidates cs t

-- | Decide whether @shiftLN d target@ occurs anywhere inside @t@.
hasSubterm :: Nat -> LTerm -> LTerm -> Bool
hasSubterm d target t = case eqLTerm t (shiftLN d target) of
    True -> True
    False -> case t of
        LVar _ -> False
        LLam b -> hasSubterm (Succ d) target b
        LApp f a -> orBool (hasSubterm d target f) (hasSubterm d target a)
        LY -> False
        LProbe _ -> False

-- | Collect non-trivial pure subterms that appear inside both @left@ and @right@.
collectRepeatAcc :: Nat -> LTerm -> LTerm -> List LTerm -> List LTerm
collectRepeatAcc Zero _ _ acc = acc
collectRepeatAcc (Succ k) left right acc = case left of
    LVar _ -> acc
    LY -> acc
    LProbe _ -> acc
    LLam b ->
        let acc1 = case andBool (isPureLam (LLam b)) (hasSubterm Zero (LLam b) right) of
                True -> LLam b : acc
                False -> acc
         in collectRepeatAcc k b right acc1
    LApp f a ->
        let acc1 = case andBool (isPureLam (LApp f a)) (hasSubterm Zero (LApp f a) right) of
                True -> LApp f a : acc
                False -> acc
            acc2 = collectRepeatAcc k f right acc1
         in collectRepeatAcc k a right acc2

-- | Find shared subterms between the function and argument of an 'LApp'.
collectRepeated :: Nat -> LTerm -> LTerm -> List LTerm
collectRepeated budget f a = collectRepeatAcc budget f a []

-- | Build a small in-kernel 'HoistPlan' up to recursion depth @budget@.
autoHoistPlan :: Nat -> LTerm -> HoistPlan
autoHoistPlan Zero _ = HPHere []
autoHoistPlan (Succ _) (LVar _) = HPHere []
autoHoistPlan (Succ _) LY = HPHere []
autoHoistPlan (Succ _) (LProbe _) = HPHere []
autoHoistPlan (Succ k) (LLam b) = HPLam [] (autoHoistPlan k b)
autoHoistPlan (Succ k) (LApp f a) =
    HPApp (collectRepeated (Succ (Succ (Succ (Succ Zero)))) f a) (autoHoistPlan k f) (autoHoistPlan k a)

-- ---------------------------------------------------------------------------
-- End-to-end BLC superoptimization wrappers
-- ---------------------------------------------------------------------------

-- | Apply 'optLamIter 4', a verified 'HoistPlan', 'hoistDup', and monotonic 'chooseSmaller'.
superoptBLCWithPlan :: HoistPlan -> LTerm -> LTerm
superoptBLCWithPlan plan t =
    let base = hoistDup (optLamIter (Succ (Succ (Succ (Succ Zero)))) (elimYLam t))
        hoisted = hoistDup (applyHoistPlan plan base)
     in chooseSmaller base hoisted

-- | In-kernel automatic BLC superoptimization using 'autoHoistPlan'.
superoptBLC :: LTerm -> LTerm
superoptBLC t =
    let base = hoistDup (optLamIter (Succ (Succ (Succ (Succ Zero)))) (elimYLam t))
     in superoptBLCWithPlan (autoHoistPlan (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) base) t

-- ---------------------------------------------------------------------------
-- Plain Core-level syntactic helpers for superoptimization
-- ---------------------------------------------------------------------------

-- | Length of a list as a Peano 'Nat'.
listLenNat :: List a -> Nat
listLenNat [] = Zero
listLenNat (_ : xs) = Succ (listLenNat xs)

-- | Conservative structural equality on Core 'Expr' (for branch-invariant checks).
eqExprBool :: Expr -> Expr -> Bool
eqExprBool (EVar x) (EVar y) = eqNat x y
eqExprBool (EApp f1 a1) (EApp f2 a2) = andBool (eqExprBool f1 f2) (eqExprBool a1 a2)
eqExprBool (ELam tm1 _ _ b1) (ELam tm2 _ _ b2) = andBool (eqNat (termModeTag tm1) (termModeTag tm2)) (eqExprBool b1 b2)
eqExprBool (ELamR tm1 _ _ _ b1) (ELamR tm2 _ _ _ b2) = andBool (eqNat (termModeTag tm1) (termModeTag tm2)) (eqExprBool b1 b2)
eqExprBool (ETLam tm1 _ b1) (ETLam tm2 _ b2) = andBool (eqNat (termModeTag tm1) (termModeTag tm2)) (eqExprBool b1 b2)
eqExprBool (ECoLam _ _ b1) (ECoLam _ _ b2) = eqExprBool b1 b2
eqExprBool (ECoLamR _ _ b1) (ECoLamR _ _ b2) = eqExprBool b1 b2
eqExprBool (ECon d1 i1 _ _ _ _ es1) (ECon d2 i2 _ _ _ _ es2) =
    andBool (andBool (eqNat d1 d2) (eqNat i1 i2)) (eqExprsBool es1 es2)
eqExprBool (ECase _ e1 _ as1) (ECase _ e2 _ as2) = andBool (eqExprBool e1 e2) (eqExprsBool as1 as2)
eqExprBool (ELet _ _ e1 b1) (ELet _ _ e2 b2) = andBool (eqExprBool e1 e2) (eqExprBool b1 b2)
eqExprBool _ _ = False

-- | Pointwise conservative equality on expression lists.
eqExprsBool :: List Expr -> List Expr -> Bool
eqExprsBool [] [] = True
eqExprsBool (x : xs) (y : ys) = andBool (eqExprBool x y) (eqExprsBool xs ys)
eqExprsBool [] (_ : _) = False
eqExprsBool (_ : _) [] = False

{- | Decide whether an outer alternative is trivial (nullary constructor or
variable), so duplicating it across multiple inner branches in case-of-case
fusion cannot cause code blowup.
-}
isTrivialExpr :: Expr -> Bool
isTrivialExpr (EVar _) = True
isTrivialExpr (EMatch _) = True
isTrivialExpr (ELit _) = True
isTrivialExpr (ECon _ _ _ _ [] [] []) = True
isTrivialExpr (EAbsurd _ _) = True
isTrivialExpr _ = False

-- | Count how many times target index @k@ appears in a list of constructor tags.
countUseAlts :: Nat -> List Nat -> Nat
countUseAlts _ [] = Zero
countUseAlts k (j : js) = case eqNat k j of
    True -> Succ (countUseAlts k js)
    False -> countUseAlts k js

{- | Check whether @es@ is the exact identity forwarding spine
@[EVar (n - 1), ..., EVar 0]@ for @n@ field binders.
-}
isIdentityVarSpine :: Nat -> List Expr -> Bool
isIdentityVarSpine Zero [] = True
isIdentityVarSpine (Succ n) (EVar x : es) = andBool (eqNat x n) (isIdentityVarSpine n es)
isIdentityVarSpine _ _ = False

-- | Peel @n@ outer 'ELam' or 'ELamR' binders from an expression, returning the inner body.
peelLamRBody :: Nat -> Expr -> Maybe Expr
peelLamRBody Zero e = Just e
peelLamRBody (Succ n) (ELam _ _ _ b) = peelLamRBody n b
peelLamRBody (Succ n) (ELamR _ _ _ _ b) = peelLamRBody n b
peelLamRBody (Succ _) _ = Nothing

-- | Strip an outer 'ECoLam' after @n@ 'ELamR' binders if syntactically present.
stripTrailingCoLam :: Nat -> Expr -> Maybe Expr
stripTrailingCoLam Zero (ECoLam _ _ b) = Just b
stripTrailingCoLam Zero _ = Nothing
stripTrailingCoLam (Succ n) (ELamR tm vis mp a b) = case stripTrailingCoLam n b of
    Just b' -> Just (ELamR tm vis mp a b')
    Nothing -> Nothing
stripTrailingCoLam (Succ _) _ = Nothing

-- | Apply 'stripTrailingCoLam' across every alternative of a retained match.
stripCaseRCoreAlts :: List Nat -> List Expr -> Maybe (List Expr)
stripCaseRCoreAlts [] [] = Just []
stripCaseRCoreAlts (ar : ars) (alt : alts) = case stripTrailingCoLam ar alt of
    Nothing -> Nothing
    Just alt' -> case stripCaseRCoreAlts ars alts of
        Nothing -> Nothing
        Just alts' -> Just (alt' : alts')
stripCaseRCoreAlts [] (_ : _) = Nothing
stripCaseRCoreAlts (_ : _) [] = Nothing

-- ---------------------------------------------------------------------------
-- Counterexample signatures and terms (Pass C termination guard necessity)
-- ---------------------------------------------------------------------------

-- | Minimal signature with @Bool@ (d=0) and @EqBool (a :: Bool) (b :: Bool)@ (d=1).
efixReflSig :: Sig
efixReflSig =
    [ MkDecl [] [MkCon [], MkCon []]
    , MkDecl
        [KTy (TCon Zero), KTy (TCon Zero)]
        [MkCon [SEq (MkEqn (TVar Zero) (TVar (Succ Zero)))]]
    ]

-- | Divergent closed equality proof @fix (x :: EqBool True True) -> x@.
efixReflLoop :: Expr
efixReflLoop =
    EFix
        (TApp (TApp (TCon (Succ Zero)) (TPro Zero (Succ Zero) [] [])) (TPro Zero (Succ Zero) [] []))
        (EVar Zero)

-- | Scrutinizing the divergent equality proof @case efixReflLoop of { Refl _ -> True }@.
efixReflCaseExpr :: Expr
efixReflCaseExpr =
    ECase
        TMultMany
        ( EFix
            (TApp (TApp (TCon (Succ Zero)) (TPro Zero (Succ Zero) [] [])) (TPro Zero (Succ Zero) [] []))
            (EVar Zero)
        )
        (TCon Zero)
        [ECoLam (TPro Zero (Succ Zero) [] []) (TPro Zero (Succ Zero) [] []) (ECon Zero (Succ Zero) [] [] [] [] [])]

-- | Minimal signature with @Nat@ (d=0), @Bool@ (d=1), and @Tag (n :: Nat) = MkTag Bool@ (d=2).
keepBotSig :: Sig
keepBotSig =
    [ MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]]
    , MkDecl [] [MkCon [], MkCon []]
    , MkDecl [KTy (TCon Zero)] [MkCon [SField TMultMany (TCon (Succ Zero))]]
    ]

-- | Divergent closed natural number @fix (n :: Nat) -> n@.
keepBotLoop :: Expr
keepBotLoop = EFix (TCon Zero) (EVar Zero)

-- | Branch-invariant retained match on @keepBotLoop@ parameterized by its step coercion.
keepBotCaseExprWith :: Co -> Expr
keepBotCaseExprWith co =
    ECaseR
        TMultMany
        (TTm keepBotLoop)
        keepBotLoop
        co
        (TCon (Succ Zero))
        [ ECoLam (TTm keepBotLoop) (TPro Zero Zero [] []) (ECon (Succ Zero) (Succ Zero) [] [] [] [] [])
        , ELamR ModeP Required TMultMany (TCon Zero) (ECoLam (TTm keepBotLoop) (TPro Zero (Succ Zero) [] [TVar Zero]) (ECon (Succ Zero) (Succ Zero) [] [] [] [] []))
        ]

-- | Branch-invariant retained match on @keepBotLoop@ returning @True@ in every branch.
keepBotCaseExpr :: Expr
keepBotCaseExpr = keepBotCaseExprWith (CoRefl (TTm keepBotLoop))
