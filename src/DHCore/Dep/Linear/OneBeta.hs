{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Graded preservation of the ordinary One beta rule.
module DHCore.Dep.Linear.OneBeta (
    OneBetaResult (..),
    oneTyped,
    preserveOneBeta,
) where

import DHCore.Arith (LE (..), thickEq)
import DHCore.Dep.Context (Insert (..), entryAt, lookupWk)
import DHCore.Dep.Fresh (FreshTy, freshIndepTy)
import DHCore.Dep.Lemmas (shiftInstTy, substSubstTy)
import DHCore.Dep.Linear.Mult
import DHCore.Dep.Linear.Preserve
import DHCore.Dep.Linear.Tier (OneLambda (..))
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
oneTyped :: foreach (g :: List Entry) (e :: Expr) -> OneLambda g e a d -> TypedUsageOk sig g e a d
oneTyped g (EVar x) (OLVar l) = TUOVar (Is g) (Is x) l
oneTyped g (ELam _ _ a b) (OLLam db use) = TUOLam (Is MOne) MOOne (oneTyped (ETerm a : g) b db) use
oneTyped g (EApp f a) (OLApp df da) = TUOApp (Is MOne) MOOne (oneTyped g f df) (oneTyped g a da)

-- | Recover the precise type of a term in the fragment.
oneType :: foreach (g :: List Entry) (e :: Expr) -> OneLambda g e a d -> Is a
oneType g (EVar _) (OLVar l) = case entryAt g l of
    Is (ETerm a) -> Is a
oneType g (ELam mode _ a b) (OLLam db _) = case oneType (ETerm a : g) b db of
    Is r -> Is (TArr mode (TTm (EMatch Unmatchable)) TMultOne a (lowerTy r))
oneType g (EApp f _) (OLApp df _) = case oneType g f df of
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
weakenOne ::
    foreach (c :: Nat) (g :: List Entry) (g' :: List Entry) (e :: Expr) ->
    Insert c en g g' ->
    OneLambda g e a d ->
    OneLambda g' (shiftE c e) (shiftTy c a) (insertAt c UZero d)
weakenOne c g g' (EVar x) ins (OLVar l) =
    case weakenSingle c g g' x ins of Refl -> OLVar (lookupWk g ins l)
weakenOne c g g' (ELam _ _ a b) ins (OLLam db use) = case oneType (ETerm a : g) b db of
    Is r -> case shiftInstTy Zero c LEZero (coerRepl (CoRefl unitBody)) r of
        Refl -> OLLam (weakenOne (Succ c) (ETerm a : g) (ETerm (shiftTy c a) : g') b (InsS ins) db) use
weakenOne c g g' (EApp f a) ins (OLApp df da) =
    let lenF = typedUsageLen (oneTyped g f df)
        lenA = typedUsageLen (oneTyped g a da)
        l = sameLenTrans (sameLenSym lenF) (scaleCtxLen MOne lenA)
     in case sameLenR lenA of
            Is us -> case insertAtScaleCtx c MOne UZero us of
                Refl -> case insertAtAddCtx c UZero UZero l of
                    Refl -> OLApp (weakenOne c g g' f ins df) (weakenOne c g g' a ins da)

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

-- | The substituted term stays in the One fragment within its graded budget.
type OneSubstitution :: List Entry -> Expr -> Ty -> UsageCtx -> Type
data OneSubstitution g e a bound where
    OneSubstitution ::
        foreach (d :: UsageCtx) -> OneLambda g e a d -> SubCtx d bound -> OneSubstitution g e a bound

{- Note [One beta preserves typed usage]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The existing typed substitution locates the replaced entry and checks the
de Bruijn shift under a binder. Use the same context relation here. The
usage bound charges the replacement in each subterm at that subterm's
usage of the removed variable. The proof distributes this charge across
applications and removes the inserted zero slot under a lambda. Rebuild
the ordinary typed usage rules for the result. See Note [Graded
substitution and usage preservation] in "DHCore.Dep.Linear.Preserve".
-}

-- | Substitute a typed term for a variable in the One fragment.
substituteOne ::
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (arg :: Expr) (e :: Expr) ->
    SubstAt sig c g g' k0 arg (ETerm a) ->
    OneLambda g' arg a da ->
    OneLambda g e b de ->
    OneSubstitution g' (substE c (cohEvidence k0 arg) e) (substTy c (cohEvidence k0 arg) b) (combineSubstCtx c de da)
substituteOne _ c g g' _ arg (EVar x) sub da (OLVar l) =
    let la = typedUsageLen (oneTyped g' arg da)
     in case sameLenR la of
            Is ua -> case lookupSubst g sub l of
                LSHit Refl -> case thickEq c of
                    Refl -> case cutHit c g g' sub of
                        (Refl, Refl) -> case scaleUOneCtx ua of
                            Refl -> case addCtxZeroL la of
                                Refl -> OneSubstitution ua da (subCtxRefl ua)
                LSMiss (pos :: Thick cut old new) entry ->
                    case Pair (thick c x) (thickOf pos) :: (some (found :: Maybe Nat) | found :~: Just new) of
                        Pair Nothing impossible -> case impossible of {}
                        Pair (Just y) Refl -> case thickOf pos of
                            Refl -> case cutMiss c g g' x y sub pos of
                                (Refl, Refl) -> case scaleUZeroCtx la of
                                    Refl -> case addCtxZeroR (singleCtxLen g' y) of
                                        Refl -> OneSubstitution (singleCtx g' y) (OLVar entry) (subCtxRefl (singleCtx g' y))
substituteOne sig c g g' k0 arg (ELam _ _ a b) sub da (OLLam db use) =
    let bodyTyped = oneTyped (ETerm a : g) b db
        argTyped = oneTyped g' arg da
        s = cohEvidence k0 arg
        a' = substTy c s a
     in case (oneType (ETerm a : g) b db, typedUsageLen bodyTyped, typedUsageBF bodyTyped, sameLenR (typedUsageLen argTyped)) of
            (Is r, SameLenCons _ u ld, BFCCons _ _ bd, Is ua) -> case sameLenR ld of
                Is ub -> case substSubstTy Zero c LEZero s (coerRepl (CoRefl unitBody)) r of
                    Refl -> case shiftCohEvidence Zero k0 arg of
                        Refl -> case combineSubstBinder c u ub ua bd of
                            Refl ->
                                let newArg = weakenOne Zero g' (ETerm a' : g') arg InsZ da
                                 in case substituteOne sig (Succ c) (ETerm a : g) (ETerm a' : g') (shiftRArg Zero k0) (shiftE Zero arg) b (under sig c g' sub) newArg db of
                                        OneSubstitution [] _ impossible -> case impossible of {}
                                        OneSubstitution (_ : d) newBody (SCCons _ _ below rest) ->
                                            OneSubstitution d (OLLam newBody (subUsageTrans u below use)) rest
substituteOne sig c g g' k0 arg (EApp f a) sub dv (OLApp df da) =
    let fTyped = oneTyped g f df
        aTyped = oneTyped g a da
        vTyped = oneTyped g' arg dv
        lf = typedUsageLen fTyped
        la = typedUsageLen aTyped
        lv = typedUsageLen vTyped
        lfa = sameLenTrans (sameLenSym lf) (scaleCtxLen MOne la)
        cut = cutLen c g g' sub
        lRemF = sameLenTrans (sameLenSym (removeAtLen c lf)) (sameLenTrans cut lv)
        lRemA = sameLenTrans (sameLenSym (removeAtLen c la)) (sameLenTrans cut lv)
        bfF = typedUsageBF fTyped
        bfA = typedUsageBF aTyped
        bfV = typedUsageBF vTyped
     in case (sameLenR lf, sameLenR la, sameLenR lv) of
            (Is uf, Is ua, Is uv) -> case (substituteOne sig c g g' k0 arg f sub dv df, substituteOne sig c g g' k0 arg a sub dv da) of
                (OneSubstitution uf' df' subF, OneSubstitution ua' da' subA) ->
                    let bfA' = typedUsageBF (oneTyped g' (substE c (cohEvidence k0 arg) a) da')
                        subScale = subCtxTrans (subCtxScaleBF MOne MOne bfA' SMRefl subA) (combineSubstScale c MOne ua uv lRemA bfA bfV)
                        subComb = combineSubstAdd c uf (scaleCtx MOne ua) uv lfa lRemF bfF (scaleCtxBF MOne bfA) bfV
                     in OneSubstitution (addCtx uf' (scaleCtx MOne ua')) (OLApp df' da') (subCtxTrans (subCtxAdd subF subScale) subComb)

-- | The actual beta reduct checks within the original application budget.
type OneBetaResult :: Sig -> List Entry -> Expr -> Ty -> UsageCtx -> Type
data OneBetaResult sig g e a bound where
    OneBetaResult ::
        OneLambda g e a d ->
        TypedUsageOk sig g e a d ->
        SubCtx d bound ->
        OneBetaResult sig g e a bound

-- | Preserve typed usage under capture-avoiding substitution for 'SBeta'.
preserveOneBeta ::
    forall r u db da.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (body :: Expr) (arg :: Expr) ->
    FreshTy Zero r ->
    HasType sig g arg dom ->
    OneLambda (ETerm dom : g) body r (u : db) ->
    SubUsage u (UMult MOne) ->
    OneLambda g arg dom da ->
    OneBetaResult sig g (substE Zero (termRepl arg) body) (lowerTy r) (addCtx db (scaleCtx MOne da))
preserveOneBeta sig g dom body arg fresh typed db use da =
    case freshIndepTy @(termRepl arg) @(coerRepl (CoRefl unitBody)) fresh of
        Refl ->
            let argTyped = oneTyped g arg da
                bodyTyped = oneTyped (ETerm dom : g) body db
                sub = SZ (Is (ETerm dom)) (HitTerm (Is arg) typed)
             in case (typedUsageLen bodyTyped, typedUsageBF bodyTyped, sameLenR (typedUsageLen argTyped)) of
                    (SameLenCons _ u l, BFCCons _ bf _, Is ua) -> case sameLenR l of
                        Is ub -> case substituteOne sig Zero (ETerm dom : g) g (RANom (CoRefl unitBody)) arg body sub da db of
                            OneSubstitution _ reduct below -> case scaleUCtxMultEq MOne ua of
                                Refl ->
                                    let scale = subCtxScaleUBF u (UMult MOne) bf (typedUsageBF argTyped) use (subCtxRefl ua)
                                     in OneBetaResult
                                            reduct
                                            (oneTyped g (substE Zero (termRepl arg) body) reduct)
                                            (subCtxTrans below (subCtxAdd (subCtxRefl ub) scale))
