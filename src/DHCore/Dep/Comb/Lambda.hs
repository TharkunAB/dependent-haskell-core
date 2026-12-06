{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Untyped de Bruijn lambda calculus ('LTerm') and Scott-encoding translation
from erased runtime terms ('RTerm').

Kept in a dedicated plain-ADT module so every syntax, substitution, and
translation helper exports compiled source tables before
"DHCore.Dep.Comb.Scott" and "DHCore.Dep.Comb.Bracket" use them in types.
-}
module DHCore.Dep.Comb.Lambda (
    LTerm (..),
    lId (..),
    shiftL (..),
    shiftLList (..),
    shiftLN (..),
    shiftLNList (..),
    substLVar (..),
    substL (..),
    substLList (..),
    lookupTailL (..),
    lookupAtDepthL (..),
    psubstL (..),
    psubstLList (..),
    subNat (..),
    wrapLams (..),
    appList (..),
    revAccL (..),
    revL (..),
    appendL (..),
    conListLen (..),
    declConCount (..),
    conCount (..),
    scottCon (..),
    lowerArgs (..),
    rtermToLam (..),
    rtermsToLam (..),
    probeListL (..),
    appProbesL (..),
) where

import DHCore.Dep.EraseThm.Runtime (RTerm (..))
import DHCore.Dep.Prim (PrimLit (..))
import DHCore.Dep.Sig (Con (..), Decl (..), Sig)
import DHCore.Dep.Syntax (SlotTag (..))
import DHCore.Type (shiftVar (..), thick (..))
import Data.Nat.Dependent (Nat (..), plus (..))
import GHC.List (List)

{- Note [Scott encoding into untyped de Bruijn lambda terms]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Following Scott (1962), Mogensen (1992, JFP 2(3):345-364), and MicroHs
(@MicroHs.EncodeData@), 'rtermToLam' translates every pure erased runtime term
('RTerm') into an untyped de Bruijn lambda term ('LTerm'):

  * Erased type and coercion abstractions ('RBox', 'RCoLam') become ordinary
    lambdas; their eliminators ('RUnbox', 'RCoApp') apply 'lId' (@\x. x@),
    matching 'RAbsurd'.
  * 'RLet rhs body' becomes @(\x. [[body]]) [[rhs]]@.
  * 'RFix body' becomes @LY (\x. [[body]])@.
  * 'RCon d i ord es' looks up the constructor count @n = conCount sig d@
    (@2@ for 'MatchFlag' at @d = Zero@; @listLen cs@ for @MkDecl _ cs@ at
    @d = Succ d'@), lowers the non-primitive slot arguments via 'lowerArgs'
    (passing 'lId' for erased slots and @[[e]]@ for 'TagTm'/'TagRet'), and
    builds the @n@-argument Scott selector @\f_0 ... f_{n-1}. f_i args@.
  * 'RCase e alts' applies @[[e]]@ to all alternatives in order; 'RCaseR'
    additionally applies 'lId' to discharge the refinement coercion binder.
-}

-- | Untyped de Bruijn lambda term with a primitive fixpoint constant and inert observation probes.
data LTerm
    = LVar Nat
    | LLam LTerm
    | LApp LTerm LTerm
    | LY
    | LProbe Nat
    deriving (Eq, Show)

-- | Identity lambda term @\x. x@.
lId :: LTerm
lId = LLam (LVar Zero)

-- | Shift free de Bruijn variables at or above cutoff @c@ by one.
shiftL :: Nat -> LTerm -> LTerm
shiftL c (LVar x) = LVar (shiftVar c x)
shiftL c (LLam b) = LLam (shiftL (Succ c) b)
shiftL c (LApp f a) = LApp (shiftL c f) (shiftL c a)
shiftL _ LY = LY
shiftL _ (LProbe k) = LProbe k

-- | Shift every lambda term in a list at cutoff @c@.
shiftLList :: Nat -> List LTerm -> List LTerm
shiftLList _ [] = []
shiftLList c (t : ts) = shiftL c t : shiftLList c ts

-- | Shift free de Bruijn variables at cutoff @Zero@ by @k@.
shiftLN :: Nat -> LTerm -> LTerm
shiftLN Zero t = t
shiftLN (Succ k) t = shiftL Zero (shiftLN k t)

-- | Shift every lambda term in a list at cutoff @Zero@ by @k@.
shiftLNList :: Nat -> List LTerm -> List LTerm
shiftLNList _ [] = []
shiftLNList k (t : ts) = shiftLN k t : shiftLNList k ts

-- | Variable substitution helper for 'LTerm'.
substLVar :: LTerm -> Maybe Nat -> LTerm
substLVar s Nothing = s
substLVar _ (Just y) = LVar y

-- | Substitute @s@ for de Bruijn variable @c@ in a lambda term.
substL :: Nat -> LTerm -> LTerm -> LTerm
substL c s (LVar x) = substLVar s (thick c x)
substL c s (LLam b) = LLam (substL (Succ c) (shiftL Zero s) b)
substL c s (LApp f a) = LApp (substL c s f) (substL c s a)
substL _ _ LY = LY
substL _ _ (LProbe k) = LProbe k

-- | Substitute @s@ for variable @c@ across a list of lambda terms.
substLList :: Nat -> LTerm -> List LTerm -> List LTerm
substLList _ _ [] = []
substLList c s (t : ts) = substL c s t : substLList c s ts

-- | Look up offset @j@ in @es@ shifted by @orig@ (or free variable @orig + r@ past the end).
lookupTailL :: Nat -> List LTerm -> Nat -> LTerm
lookupTailL orig [] r = LVar (plus orig r)
lookupTailL orig (e : _) Zero = shiftLN orig e
lookupTailL orig (_ : es) (Succ j) = lookupTailL orig es j

-- | Compare @x@ against binder depth @u@ while preserving original variable @origX@ and depth @origU@.
lookupAtDepthL :: Nat -> Nat -> List LTerm -> Nat -> Nat -> LTerm
lookupAtDepthL origU _ es Zero x = lookupTailL origU es x
lookupAtDepthL _ origX _ (Succ _) Zero = LVar origX
lookupAtDepthL origU origX es (Succ u) (Succ x) = lookupAtDepthL origU origX es u x

-- | Parallel substitution of @es@ starting at de Bruijn depth @u@.
psubstL :: Nat -> List LTerm -> LTerm -> LTerm
psubstL u es (LVar x) = lookupAtDepthL u x es u x
psubstL u es (LLam b) = LLam (psubstL (Succ u) es b)
psubstL u es (LApp f a) = LApp (psubstL u es f) (psubstL u es a)
psubstL _ _ LY = LY
psubstL _ _ (LProbe k) = LProbe k

-- | Parallel substitution across a list of lambda terms.
psubstLList :: Nat -> List LTerm -> List LTerm -> List LTerm
psubstLList _ _ [] = []
psubstLList u es (t : ts) = psubstL u es t : psubstLList u es ts

-- | Truncating Peano subtraction @m - k@.
subNat :: Nat -> Nat -> Nat
subNat m Zero = m
subNat Zero (Succ _) = Zero
subNat (Succ m) (Succ k) = subNat m k

-- | Wrap @n@ lambda abstractions around a body.
wrapLams :: Nat -> LTerm -> LTerm
wrapLams Zero body = body
wrapLams (Succ n) body = LLam (wrapLams n body)

-- | Left-associated application of a function to a list of arguments.
appList :: LTerm -> List LTerm -> LTerm
appList f [] = f
appList f (a : as) = appList (LApp f a) as

-- | Accumulating list reversal for 'LTerm'.
revAccL :: List LTerm -> List LTerm -> List LTerm
revAccL [] acc = acc
revAccL (x : xs) acc = revAccL xs (x : acc)

-- | Reverse a list of 'LTerm'.
revL :: List LTerm -> List LTerm
revL xs = revAccL xs []

-- | Append two lists of 'LTerm'.
appendL :: List LTerm -> List LTerm -> List LTerm
appendL [] ys = ys
appendL (x : xs) ys = x : appendL xs ys

-- | Count constructors in a datatype constructor list.
conListLen :: List Con -> Nat
conListLen [] = Zero
conListLen (_ : xs) = Succ (conListLen xs)

-- | Constructor count of a single datatype declaration ('Zero' for newtypes and type families).
declConCount :: Decl -> Nat
declConCount (MkDecl _ cs) = conListLen cs
declConCount (MkNewDecl _ _) = Zero
declConCount (MkFamilyDecl _ _ _) = Zero

-- | Constructor count of an erased datatype index ('Zero' is 'MatchFlag' with 2 constructors).
conCount :: Sig -> Nat -> Nat
conCount _ Zero = Succ (Succ Zero)
conCount [] (Succ _) = Zero
conCount (d0 : _) (Succ Zero) = declConCount d0
conCount (_ : ds) (Succ (Succ d)) = conCount ds (Succ d)

-- | Scott selector for constructor tag @i@ of an @n@-constructor datatype with lowered fields @args@.
scottCon :: Nat -> Nat -> List LTerm -> LTerm
scottCon Zero _ _ = LLam (LVar Zero)
scottCon (Succ n') i args =
    wrapLams (Succ n') (appList (LVar (subNat n' i)) (shiftLNList (Succ n') args))

-- | Lower constructor field arguments in telescope slot order (pure fragment: no 'TagPrim').
lowerArgs :: Sig -> List SlotTag -> List RTerm -> List LTerm
lowerArgs _ [] _ = []
lowerArgs sig (TagTy : ord) es = LLam (LVar Zero) : lowerArgs sig ord es
lowerArgs sig (TagTyK : ord) es = LLam (LVar Zero) : lowerArgs sig ord es
lowerArgs sig (TagTyArr : ord) es = LLam (LVar Zero) : lowerArgs sig ord es
lowerArgs sig (TagCo : ord) es = LLam (LVar Zero) : lowerArgs sig ord es
lowerArgs _ (TagPrim : _) [] = []
lowerArgs sig (TagPrim : ord) (e : es) = LLam (shiftL Zero (rtermToLam sig e)) : lowerArgs sig ord es
lowerArgs _ (TagTm : _) [] = []
lowerArgs sig (TagTm : ord) (e : es) = rtermToLam sig e : lowerArgs sig ord es
lowerArgs _ (TagRet : _) [] = []
lowerArgs sig (TagRet : ord) (e : es) = rtermToLam sig e : lowerArgs sig ord es

-- | Translate an erased runtime term ('RTerm') to an untyped Scott-encoded lambda term ('LTerm').
rtermToLam :: Sig -> RTerm -> LTerm
rtermToLam _ (RVar x) = LVar x
rtermToLam sig (RLam b) = LLam (rtermToLam sig b)
rtermToLam sig (RApp f a) = LApp (rtermToLam sig f) (rtermToLam sig a)
rtermToLam sig (RBox b) = LLam (rtermToLam sig b)
rtermToLam sig (RUnbox e) = LApp (rtermToLam sig e) (LLam (LVar Zero))
rtermToLam sig (RCoLam b) = LLam (rtermToLam sig b)
rtermToLam sig (RCoApp e) = LApp (rtermToLam sig e) (LLam (LVar Zero))
rtermToLam sig (RCon d i ord es) = scottCon (conCount sig d) i (lowerArgs sig ord es)
rtermToLam sig (RCase e alts) = appList (rtermToLam sig e) (rtermsToLam sig alts)
rtermToLam sig (RCaseR e alts) = LApp (appList (rtermToLam sig e) (rtermsToLam sig alts)) (LLam (LVar Zero))
rtermToLam sig (RLet e b) = LApp (LLam (rtermToLam sig b)) (rtermToLam sig e)
rtermToLam sig (RFix b) = LApp LY (LLam (rtermToLam sig b))
rtermToLam _ (RCaseLit _ _ _ _) = LLam (LVar Zero)
rtermToLam _ (RLit _) = LLam (LVar Zero)
rtermToLam _ RAbsurd = LLam (LVar Zero)

-- | Translate a list of erased runtime terms to lambda terms.
rtermsToLam :: Sig -> List RTerm -> List LTerm
rtermsToLam _ [] = []
rtermsToLam sig (e : es) = rtermToLam sig e : rtermsToLam sig es

-- | Construct the probe list @[LProbe k, LProbe (k+1), ..., LProbe (k+n-1)]@.
probeListL :: Nat -> Nat -> List LTerm
probeListL _ Zero = []
probeListL k (Succ n) = LProbe k : probeListL (Succ k) n

-- | Apply a lambda term to @n@ fresh observation probes @LProbe 0 .. LProbe (n-1)@.
appProbesL :: LTerm -> Nat -> LTerm
appProbesL t n = appList t (probeListL Zero n)
