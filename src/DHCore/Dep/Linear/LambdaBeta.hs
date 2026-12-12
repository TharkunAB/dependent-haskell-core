{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Graded preservation of the ordinary lambda beta rule.
module DHCore.Dep.Linear.LambdaBeta (
    LambdaBetaResult (..),
    LambdaChain (..),
    LambdaChainCut (..),
    checkLambdaChain,
    lambdaChainTyped,
    cutLambdaChain,
    lambdaTypedUsage,
    preserveLambdaBeta,
    weakenLambda,
) where

import DHCore.Arith (LE (..), thickEq)
import DHCore.Dep.Context (Insert (..), entryAt, lookupWk)
import DHCore.Dep.Fresh (FreshTy, freshIndepTy)
import DHCore.Dep.Lemmas (shiftInstTy, substSubstTy)
import DHCore.Dep.Linear.Mult
import DHCore.Dep.Linear.Preserve
import DHCore.Dep.Linear.Tier (LambdaMultiplicity (..), LambdaUsage (..), checkLambdaUsage)
import DHCore.Dep.Linear.TypedUsage (MultOfTy (..), TypedUsageOk (..), typedUsageBF, typedUsageLen)
import DHCore.Dep.Linear.Usage
import DHCore.Dep.Sig (Is (..), Sig)
import DHCore.Dep.StepLemmas (shiftCohEvidence)
import DHCore.Dep.Subst (Hit (..), LookupSub (..), SubstAt (..), Thick (..), lookupSubst, thickOf, under)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing (Entry (..), HasType)
import DHCore.Type (shiftVar (..), thick (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)
import GHC.Tuple (Tuple2)

-- | Recover the typed usage derivation for the admitted fragment.
lambdaTypedUsage :: foreach (g :: List Entry) (e :: Expr) -> LambdaUsage allowMany g e a d -> TypedUsageOk sig g e a d
lambdaTypedUsage g (EVar x) (LUVar l) = TUOVar (Is g) (Is x) l
lambdaTypedUsage g (ELam _ _ a b) (LULam p mult db use) =
    TUOLam (Is p) (lambdaMultOfTy mult) (lambdaTypedUsage (ETerm a : g) b db) use
lambdaTypedUsage g (EApp f a) (LUApp p mult df da) =
    TUOApp (Is p) (lambdaMultOfTy mult) (lambdaTypedUsage g f df) (lambdaTypedUsage g a da)

-- | Recover the typed usage witness for a closed lambda multiplicity.
lambdaMultOfTy :: LambdaMultiplicity allowMany mp p -> MultOfTy depth mp p
lambdaMultOfTy LambdaOne = MOOne
lambdaMultOfTy LambdaMany = MOMany

-- | A closed multiplicity is unchanged by weakening.
weakenMultiplicity ::
    foreach (c :: Nat) ->
    LambdaMultiplicity allowMany mp p ->
    LambdaMultiplicity allowMany (shiftTy c mp) p
weakenMultiplicity _ LambdaOne = LambdaOne
weakenMultiplicity _ LambdaMany = LambdaMany

-- | A closed multiplicity is unchanged by substitution.
substituteMultiplicity ::
    foreach (c :: Nat) (s :: Repl) ->
    LambdaMultiplicity allowMany mp p ->
    LambdaMultiplicity allowMany (substTy c s mp) p
substituteMultiplicity _ _ LambdaOne = LambdaOne
substituteMultiplicity _ _ LambdaMany = LambdaMany

-- | Recover the precise type of a term in the fragment.
lambdaType :: foreach (g :: List Entry) (e :: Expr) -> LambdaUsage allowMany g e a d -> Is a
lambdaType g (EVar _) (LUVar l) = case entryAt g l of
    Is (ETerm a) -> Is a
lambdaType g (ELam mode mp a b) (LULam _ _ db _) = case lambdaType (ETerm a : g) b db of
    Is r -> Is (TArr mode (TTm (EMatch Unmatchable)) mp a (lowerTy r))
lambdaType g (EApp f _) (LUApp _ _ df _) = case lambdaType g f df of
    Is (TArr _ _ _ _ b) -> Is b

-- | An inserted entry gets zero usage in a weakened term.
weakenZero ::
    foreach (c :: Nat) (g :: List Entry) (g' :: List Entry) ->
    Insert c en g g' ->
    insertAt c UZero (zeroCtx g) :~: zeroCtx g'
weakenZero Zero _ (_ : _) InsZ = Refl
weakenZero (Succ c) (_ : g) (_ : g') (InsS ins) = case weakenZero c g g' ins of
    Refl -> Refl

-- | The occupied usage slot follows the weakened variable.
weakenSingle ::
    foreach (c :: Nat) (g :: List Entry) (g' :: List Entry) (x :: Nat) ->
    Insert c en g g' ->
    insertAt c UZero (singleCtx g x) :~: singleCtx g' (shiftVar c x)
weakenSingle Zero _ (_ : _) _ InsZ = Refl
weakenSingle (Succ c) (_ : g) (_ : g') Zero (InsS ins) = case weakenZero c g g' ins of
    Refl -> Refl
weakenSingle (Succ c) (_ : g) (_ : g') (Succ x) (InsS ins) = case weakenSingle c g g' x ins of
    Refl -> Refl

-- | Weaken a fragment derivation through an arbitrary context position.
weakenLambda ::
    foreach (c :: Nat) (g :: List Entry) (g' :: List Entry) (e :: Expr) ->
    Insert c en g g' ->
    LambdaUsage allowMany g e a d ->
    LambdaUsage allowMany g' (shiftE c e) (shiftTy c a) (insertAt c UZero d)
weakenLambda c g g' (EVar x) ins (LUVar l) =
    case weakenSingle c g g' x ins of Refl -> LUVar (lookupWk g ins l)
weakenLambda c g g' (ELam _ _ a b) ins (LULam p mult db use) = case lambdaType (ETerm a : g) b db of
    Is r -> case shiftInstTy Zero c LEZero (coerRepl (CoRefl unitBody)) r of
        Refl -> LULam p (weakenMultiplicity c mult) (weakenLambda (Succ c) (ETerm a : g) (ETerm (shiftTy c a) : g') b (InsS ins) db) use
weakenLambda c g g' (EApp f a) ins (LUApp p mult df da) =
    let lenF = typedUsageLen (lambdaTypedUsage g f df)
        lenA = typedUsageLen (lambdaTypedUsage g a da)
        l = sameLenTrans (sameLenSym lenF) (scaleCtxLen p lenA)
     in case sameLenR lenA of
            Is us -> case uScaleZeroEq p of
                Refl -> case insertAtScaleCtx c p UZero us of
                    Refl -> case insertAtAddCtx c UZero UZero l of
                        Refl -> LUApp p (weakenMultiplicity c mult) (weakenLambda c g g' f ins df) (weakenLambda c g g' a ins da)

-- | The surviving contexts have the same number of slots after substitution.
cutLen ::
    foreach (c :: Nat) (g :: List Entry) (g' :: List Entry) ->
    SubstAt sig c g g' k0 arg h ->
    SameLen (removeAt c g) g'
cutLen Zero (_ : _) g' (SZ _ _) = sameLenRefl g'
cutLen (Succ c) (b : g) (b' : g') (SS _ _ sub) = SameLenCons b b' (cutLen c g g' sub)

-- | Cutting a zero context leaves zero usage in each surviving slot.
cutZero ::
    foreach (c :: Nat) (g :: List Entry) (g' :: List Entry) ->
    SubstAt sig c g g' k0 arg h ->
    removeAt c (zeroCtx g) :~: zeroCtx g'
cutZero Zero (_ : _) _ (SZ _ _) = Refl
cutZero (Succ c) (_ : g) (_ : g') (SS _ _ sub) = case cutZero c g g' sub of
    Refl -> Refl

-- | A hit consumes the removed slot exactly once.
cutHit ::
    foreach (c :: Nat) (g :: List Entry) (g' :: List Entry) ->
    SubstAt sig c g g' k0 arg h ->
    Tuple2 (removeAt c (singleCtx g c) :~: zeroCtx g') (usageAt c (singleCtx g c) :~: UMult MOne)
cutHit Zero (_ : _) _ (SZ _ _) = (Refl, Refl)
cutHit (Succ c) (_ : g) (_ : g') (SS _ _ sub) = case cutHit c g g' sub of
    (Refl, Refl) -> (Refl, Refl)

-- | A miss leaves the occupied slot at the renumbered variable.
cutMiss ::
    foreach (c :: Nat) (g :: List Entry) (g' :: List Entry) (x :: Nat) (y :: Nat) ->
    SubstAt sig c g g' k0 arg h ->
    Thick c x y ->
    Tuple2 (removeAt c (singleCtx g x) :~: singleCtx g' y) (usageAt c (singleCtx g x) :~: UZero)
cutMiss Zero (_ : _) _ (Succ _) _ (SZ _ _) ThZ = (Refl, Refl)
cutMiss (Succ c) (_ : g) (_ : g') Zero Zero (SS _ _ sub) ThS0 = case cutZero c g g' sub of
    Refl -> case usageAtZeroCtx c g of Refl -> (Refl, Refl)
cutMiss (Succ c) (_ : g) (_ : g') (Succ x) (Succ y) (SS _ _ sub) (ThSS pos) = case cutMiss c g g' x y sub pos of
    (Refl, Refl) -> (Refl, Refl)

-- | The substituted term stays in the admitted lambda fragment within its graded budget.
type LambdaSubstitution :: Bool -> List Entry -> Expr -> Ty -> UsageCtx -> Type
data LambdaSubstitution allowMany g e a bound where
    LambdaSubstitution ::
        foreach (d :: UsageCtx) -> LambdaUsage allowMany g e a d -> SubCtx d bound -> LambdaSubstitution allowMany g e a bound

{- Note [Lambda beta preserves typed usage]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The existing typed substitution locates the replaced entry and checks the
de Bruijn shift under a binder. Use the same context relation here. The
usage bound charges the replacement in each subterm at that subterm's
usage of the removed variable. The proof distributes this charge across
applications and removes the inserted zero slot under a lambda. Rebuild
the ordinary typed usage rules for the result. See Note [Graded
substitution and usage preservation] in "DHCore.Dep.Linear.Preserve".
-}

-- | Substitute a typed term for a variable in the ordinary lambda fragment.
substituteLambda ::
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (arg :: Expr) (e :: Expr) ->
    SubstAt sig c g g' k0 arg (ETerm a) ->
    LambdaUsage allowMany g' arg a da ->
    LambdaUsage allowMany g e b de ->
    LambdaSubstitution allowMany g' (substE c (cohEvidence k0 arg) e) (substTy c (cohEvidence k0 arg) b) (combineSubstCtx c de da)
substituteLambda _ c g g' _ arg (EVar x) sub da (LUVar l) =
    let la = typedUsageLen (lambdaTypedUsage g' arg da)
     in case sameLenR la of
            Is ua -> case lookupSubst g sub l of
                LSHit Refl -> case thickEq c of
                    Refl -> case cutHit c g g' sub of
                        (Refl, Refl) -> case scaleUOneCtx ua of
                            Refl -> case addCtxZeroL la of
                                Refl -> LambdaSubstitution ua da (subCtxRefl ua)
                LSMiss (pos :: Thick cut old new) entry ->
                    case Pair (thick c x) (thickOf pos) :: (some (found :: Maybe Nat) | found :~: Just new) of
                        Pair Nothing impossible -> case impossible of {}
                        Pair (Just y) Refl -> case thickOf pos of
                            Refl -> case cutMiss c g g' x y sub pos of
                                (Refl, Refl) -> case scaleUZeroCtx la of
                                    Refl -> case addCtxZeroR (singleCtxLen g' y) of
                                        Refl -> LambdaSubstitution (singleCtx g' y) (LUVar entry) (subCtxRefl (singleCtx g' y))
substituteLambda sig c g g' k0 arg (ELam _ _ a b) sub da (LULam p mult db use) =
    let bodyTyped = lambdaTypedUsage (ETerm a : g) b db
        argTyped = lambdaTypedUsage g' arg da
        s = cohEvidence k0 arg
        a' = substTy c s a
     in case (lambdaType (ETerm a : g) b db, typedUsageLen bodyTyped, typedUsageBF bodyTyped, sameLenR (typedUsageLen argTyped)) of
            (Is r, SameLenCons _ u ld, BFCCons _ _ bd, Is ua) -> case sameLenR ld of
                Is ub -> case substSubstTy Zero c LEZero s (coerRepl (CoRefl unitBody)) r of
                    Refl -> case shiftCohEvidence Zero k0 arg of
                        Refl -> case combineSubstBinder c u ub ua bd of
                            Refl ->
                                let newArg = weakenLambda Zero g' (ETerm a' : g') arg InsZ da
                                 in case substituteLambda sig (Succ c) (ETerm a : g) (ETerm a' : g') (shiftRArg Zero k0) (shiftE Zero arg) b (under sig c g' sub) newArg db of
                                        LambdaSubstitution [] _ impossible -> case impossible of {}
                                        LambdaSubstitution (_ : d) newBody (SCCons _ _ below rest) ->
                                            LambdaSubstitution d (LULam p (substituteMultiplicity c s mult) newBody (subUsageTrans u below use)) rest
substituteLambda sig c g g' k0 arg (EApp f a) sub dv (LUApp p mult df da) =
    let fTyped = lambdaTypedUsage g f df
        aTyped = lambdaTypedUsage g a da
        vTyped = lambdaTypedUsage g' arg dv
        lf = typedUsageLen fTyped
        la = typedUsageLen aTyped
        lv = typedUsageLen vTyped
        lfa = sameLenTrans (sameLenSym lf) (scaleCtxLen p la)
        cut = cutLen c g g' sub
        lRemF = sameLenTrans (sameLenSym (removeAtLen c lf)) (sameLenTrans cut lv)
        lRemA = sameLenTrans (sameLenSym (removeAtLen c la)) (sameLenTrans cut lv)
        bfF = typedUsageBF fTyped
        bfA = typedUsageBF aTyped
        bfV = typedUsageBF vTyped
     in case (sameLenR lf, sameLenR la, sameLenR lv) of
            (Is uf, Is ua, Is uv) -> case (substituteLambda sig c g g' k0 arg f sub dv df, substituteLambda sig c g g' k0 arg a sub dv da) of
                (LambdaSubstitution uf' df' subF, LambdaSubstitution ua' da' subA) ->
                    let bfA' = typedUsageBF (lambdaTypedUsage g' (substE c (cohEvidence k0 arg) a) da')
                        subScale = subCtxTrans (subCtxScaleBF p p bfA' SMRefl subA) (combineSubstScale c p ua uv lRemA bfA bfV)
                        subComb = combineSubstAdd c uf (scaleCtx p ua) uv lfa lRemF bfF (scaleCtxBF p bfA) bfV
                     in LambdaSubstitution (addCtx uf' (scaleCtx p ua')) (LUApp p (substituteMultiplicity c (cohEvidence k0 arg) mult) df' da') (subCtxTrans (subCtxAdd subF subScale) subComb)

-- | The actual beta reduct checks within the original application budget.
type LambdaBetaResult :: Bool -> Sig -> List Entry -> Expr -> Ty -> UsageCtx -> Type
data LambdaBetaResult allowMany sig g e a bound where
    LambdaBetaResult ::
        LambdaUsage allowMany g e a d ->
        TypedUsageOk sig g e a d ->
        SubCtx d bound ->
        LambdaBetaResult allowMany sig g e a bound

-- | Preserve typed usage under capture-avoiding substitution for 'SBeta'.
preserveLambdaBeta ::
    forall allowMany r u db da.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (body :: Expr) (arg :: Expr) (p :: Mult) ->
    FreshTy Zero r ->
    HasType sig g arg dom ->
    LambdaUsage allowMany (ETerm dom : g) body r (u : db) ->
    SubUsage u (UMult p) ->
    LambdaUsage allowMany g arg dom da ->
    LambdaBetaResult allowMany sig g (substE Zero (termRepl arg) body) (lowerTy r) (addCtx db (scaleCtx p da))
preserveLambdaBeta sig g dom body arg p fresh typed db use da =
    case freshIndepTy @(termRepl arg) @(coerRepl (CoRefl unitBody)) fresh of
        Refl ->
            let argTyped = lambdaTypedUsage g arg da
                bodyTyped = lambdaTypedUsage (ETerm dom : g) body db
                sub = SZ (Is (ETerm dom)) (HitTerm (Is arg) typed)
             in case (typedUsageLen bodyTyped, typedUsageBF bodyTyped, sameLenR (typedUsageLen argTyped)) of
                    (SameLenCons _ u l, BFCCons _ bf _, Is ua) -> case sameLenR l of
                        Is ub -> case substituteLambda sig Zero (ETerm dom : g) g (RANom (CoRefl unitBody)) arg body sub da db of
                            LambdaSubstitution _ reduct below -> case scaleUCtxMultEq p ua of
                                Refl ->
                                    let scale = subCtxScaleUBF u (UMult p) bf (typedUsageBF argTyped) use (subCtxRefl ua)
                                     in LambdaBetaResult
                                            reduct
                                            (lambdaTypedUsage g (substE Zero (termRepl arg) body) reduct)
                                            (subCtxTrans below (subCtxAdd (subCtxRefl ub) scale))

-- | An ordinary lambda term with a prefix of opaque Many let bindings.
type LambdaChain :: List Entry -> Expr -> Ty -> UsageCtx -> Type
data LambdaChain g e a d where
    LambdaEntry :: LambdaUsage True g e a d -> LambdaChain g e a d
    LambdaLet ::
        LambdaUsage True g rhs a dr ->
        LambdaChain (ETerm a : g) body r (u : db) ->
        SubUsage u (UMult MMany) ->
        LambdaChain g (ELet TMultMany a rhs body) (lowerTy r) (addCtx db (scaleCtx MMany dr))

-- | Check the shape of the existing typed usage derivation for a batch.
checkLambdaChain :: TypedUsageOk sig g e a d -> Maybe (LambdaChain g e a d)
checkLambdaChain (TUOLet _ MOMany rhs body use _) =
    case checkLambdaUsage True rhs of
        Just dr -> case checkLambdaChain body of
            Just db -> Just (LambdaLet dr db use)
            Nothing -> Nothing
        Nothing -> Nothing
checkLambdaChain usage = case checkLambdaUsage True usage of
    Just entry -> Just (LambdaEntry entry)
    Nothing -> Nothing

-- | Recover the typed usage derivation for a batch.
lambdaChainTyped :: foreach (g :: List Entry) (e :: Expr) -> LambdaChain g e a d -> TypedUsageOk sig g e a d
lambdaChainTyped g e (LambdaEntry entry) = lambdaTypedUsage g e entry
lambdaChainTyped g (ELet TMultMany a rhs body) (LambdaLet dr db use) =
    TUOLet (Is MMany) MOMany (lambdaTypedUsage g rhs dr) (lambdaChainTyped (ETerm a : g) body db) use (LTVMany SMRefl)

-- | Recover the precise type from a batch usage derivation.
lambdaChainType :: foreach (g :: List Entry) (e :: Expr) -> LambdaChain g e a d -> Is a
lambdaChainType g e (LambdaEntry entry) = lambdaType g e entry
lambdaChainType g (ELet TMultMany a _ body) (LambdaLet _ db _) =
    case lambdaChainType (ETerm a : g) body db of
        Is r -> Is (lowerTy r)

-- | Substitution preserves a batch's shape and bounds its use of the replacement.
type LambdaChainCut :: List Entry -> Expr -> Ty -> UsageCtx -> Type
data LambdaChainCut g e a bound where
    LambdaChainCut ::
        foreach (d :: UsageCtx) ->
        LambdaChain g e a d ->
        SubCtx d bound ->
        LambdaChainCut g e a bound

{- Note [Substituting through opaque Many lets]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
An opaque worker closure is a sequence of ordinary Many lets. A later
worker can refer to an earlier one. Substituting the earlier RHS into the
next let therefore changes both that let's RHS and its body. The two
substitutions use the same context relation, lifted under the body binder.
The replacement still has zero usage of that binder. The new let's bound
adds the body usage to the RHS usage scaled by Many.
-}

-- | Substitute a lambda term for a variable in a batch.
substituteChain ::
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (arg :: Expr) (e :: Expr) ->
    SubstAt sig c g g' k0 arg (ETerm a) ->
    LambdaUsage True g' arg a da ->
    LambdaChain g e b de ->
    LambdaChainCut g' (substE c (cohEvidence k0 arg) e) (substTy c (cohEvidence k0 arg) b) (combineSubstCtx c de da)
substituteChain sig c g g' k0 arg e sub da (LambdaEntry entry) =
    case substituteLambda sig c g g' k0 arg e sub da entry of
        LambdaSubstitution d reduct bound -> LambdaChainCut d (LambdaEntry reduct) bound
substituteChain sig c g g' k0 arg (ELet TMultMany a rhs body) sub da (LambdaLet dr db use) =
    let bodyTyped = lambdaChainTyped (ETerm a : g) body db
        rhsTyped = lambdaTypedUsage g rhs dr
        argTyped = lambdaTypedUsage g' arg da
        lr = typedUsageLen rhsTyped
        lv = typedUsageLen argTyped
        bfR = typedUsageBF rhsTyped
        bfV = typedUsageBF argTyped
        remR = sameLenTrans (sameLenSym (removeAtLen c lr)) (sameLenTrans (cutLen c g g' sub) lv)
        s = cohEvidence k0 arg
        a' = substTy c s a
     in case (lambdaChainType (ETerm a : g) body db, typedUsageLen bodyTyped, typedUsageBF bodyTyped, sameLenR lr, sameLenR lv) of
            (Is r, SameLenCons _ u lb, BFCCons _ _ bfB, Is ur, Is uv) -> case sameLenR lb of
                Is ub -> case substSubstTy Zero c LEZero s (coerRepl (CoRefl unitBody)) r of
                    Refl -> case shiftCohEvidence Zero k0 arg of
                        Refl -> case combineSubstBinder c u ub uv bfB of
                            Refl ->
                                let newArg = weakenLambda Zero g' (ETerm a' : g') arg InsZ da
                                 in case substituteChain sig (Succ c) (ETerm a : g) (ETerm a' : g') (shiftRArg Zero k0) (shiftE Zero arg) body (under sig c g' sub) newArg db of
                                        LambdaChainCut [] _ impossible -> case impossible of {}
                                        LambdaChainCut (_ : ub') newBody (SCCons _ _ below useBody) ->
                                            case substituteLambda sig c g g' k0 arg rhs sub da dr of
                                                LambdaSubstitution ur' newRhs useRhs ->
                                                    let bfR' = typedUsageBF (lambdaTypedUsage g' (substE c s rhs) newRhs)
                                                        scaleRhs = subCtxTrans (subCtxScaleBF MMany MMany bfR' SMRefl useRhs) (combineSubstScale c MMany ur uv remR bfR bfV)
                                                        lbr = sameLenTrans (sameLenSym lb) (scaleCtxLen MMany lr)
                                                        remB = sameLenTrans (sameLenSym (removeAtLen c lb)) (sameLenTrans (cutLen c g g' sub) lv)
                                                        add = combineSubstAdd c ub (scaleCtx MMany ur) uv lbr remB bfB (scaleCtxBF MMany bfR) bfV
                                                     in LambdaChainCut
                                                            (addCtx ub' (scaleCtx MMany ur'))
                                                            (LambdaLet newRhs newBody (subUsageTrans u below use))
                                                            (subCtxTrans (subCtxAdd useBody scaleRhs) add)

-- | Remove the outer Many let while retaining the typed usage of later workers.
cutLambdaChain ::
    forall r u db da.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (body :: Expr) (arg :: Expr) ->
    FreshTy Zero r ->
    HasType sig g arg dom ->
    LambdaChain (ETerm dom : g) body r (u : db) ->
    SubUsage u (UMult MMany) ->
    LambdaUsage True g arg dom da ->
    LambdaChainCut g (substE Zero (termRepl arg) body) (lowerTy r) (addCtx db (scaleCtx MMany da))
cutLambdaChain sig g dom body arg fresh typed (LambdaEntry entry) use da =
    case preserveLambdaBeta sig g dom body arg MMany fresh typed entry use da of
        LambdaBetaResult reduct du below ->
            case sameLenR (typedUsageLen du) of
                Is grade -> LambdaChainCut grade (LambdaEntry reduct) below
cutLambdaChain sig g dom body arg fresh typed (LambdaLet rhs rest useLet) use da =
    case freshIndepTy @(termRepl arg) @(coerRepl (CoRefl unitBody)) fresh of
        Refl ->
            let argTyped = lambdaTypedUsage g arg da
                db = LambdaLet rhs rest useLet
                bodyTyped = lambdaChainTyped (ETerm dom : g) body db
                sub = SZ (Is (ETerm dom)) (HitTerm (Is arg) typed)
             in case (typedUsageLen bodyTyped, typedUsageBF bodyTyped, sameLenR (typedUsageLen argTyped)) of
                    (SameLenCons _ u l, BFCCons _ bf _, Is ua) -> case sameLenR l of
                        Is ub -> case substituteChain sig Zero (ETerm dom : g) g (RANom (CoRefl unitBody)) arg body sub da db of
                            LambdaChainCut d reduct below -> case scaleUCtxMultEq MMany ua of
                                Refl ->
                                    let scale = subCtxScaleUBF u (UMult MMany) bf (typedUsageBF argTyped) use (subCtxRefl ua)
                                     in LambdaChainCut d reduct (subCtxTrans below (subCtxAdd (subCtxRefl ub) scale))
