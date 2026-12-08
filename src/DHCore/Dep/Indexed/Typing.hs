{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Typing and preservation on syntax in a bounded context.
module DHCore.Dep.Indexed.Typing where

import qualified DHCore.Dep.Context as C
import qualified DHCore.Dep.Indexed as I
import DHCore.Dep.Indexed.Context
import DHCore.Dep.Indexed.Context.Action
import qualified DHCore.Dep.Indexed.Operations as O
import DHCore.Dep.Indexed.Reflect (UnitAt (..), unitAt)
import DHCore.Dep.Lemmas (substShiftTy)
import DHCore.Dep.Preserve (preserve)
import DHCore.Dep.Retained (lowerFresh)
import DHCore.Dep.Sig (Is (..))
import DHCore.Dep.Step (Step (..))
import qualified DHCore.Dep.Subst as S
import qualified DHCore.Dep.Syntax as Raw
import qualified DHCore.Dep.Typing as R
import qualified DHCore.Dep.Weaken as W
import Data.Fin.Dependent (Fin (..), finToNat (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

{- Note [Typing finite syntax]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Each entry stores its annotation in the scope before its binder. A finite
expression and its result type belong to the same context. Projection
interprets their typing derivation in the existing Core rules. The
commutation laws for finite weakening and substitution transport that
derivation to the finite result without checking the result again.
-}

-- | Typing evidence for an expression and type in the same telescope.
type HasType :: forall {n :: Nat}. R.Sig -> Context n -> I.Expr (Local n) -> I.Ty (Local n) -> Type
type HasType sig g e a = R.HasType sig (forgetContext g) (I.forgetE e) (I.forgetTy a)

-- | Kinding evidence for a finite type and its kind.
type HasKind :: forall {n :: Nat}. R.Sig -> Context n -> I.Ty (Local n) -> I.Kind (Local n) -> Type
type HasKind sig g t k = R.HasKind sig (forgetContext g) (I.forgetTy t) (I.forgetK k)

-- | Nominal evidence between two types in the same telescope.
type CoHas :: forall {n :: Nat}. R.Sig -> Context n -> I.Co (Local n) -> I.Ty (Local n) -> I.Ty (Local n) -> Type
type CoHas sig g co a b = R.CoHas sig (forgetContext g) (I.forgetCo co) (I.forgetTy a) (I.forgetTy b)

-- | Representational evidence between two types in the same telescope.
type RCoHas :: forall {n :: Nat}. R.Sig -> Context n -> I.RCo (Local n) -> I.Ty (Local n) -> I.Ty (Local n) -> Type
type RCoHas sig g co a b = R.RCoHas sig (forgetContext g) (I.forgetRCo co) (I.forgetTy a) (I.forgetTy b)

-- | Preserve the finite result type of a closed expression across a step.
preserveClosed ::
    foreach (sig :: R.Sig) ->
    R.WfSig sig ->
    foreach (e :: I.Expr (Local Zero)) (target :: I.Expr (Local Zero)) (a :: I.Ty (Local Zero)) ->
    HasType sig Empty e a -> Step sig [] (I.forgetE e) (I.forgetE target) -> HasType sig Empty target a
preserveClosed sig _ (I.EFix annotation body) _ result typing@(R.TyFix _ bodyTyping) SFix =
    termSubstitution sig annotation (I.EFix annotation body) body result typing bodyTyping
preserveClosed sig _ (I.ELet _ annotation value body) _ result (R.TyLet _ _ valueTyping bodyTyping fresh _) SLet =
    case C.typeOfD sig [R.ETerm (I.forgetTy annotation)] (I.forgetE body) bodyTyping of
        Is b -> case lowerFresh b fresh of
            Refl -> termSubstitution sig annotation value body result valueTyping bodyTyping
preserveClosed sig _ (I.EApp (I.ELam _ _ annotation body) value) _ result (R.TyApp (R.TyLam _ _ bodyTyping fresh) valueTyping) SBeta =
    case C.typeOfD sig [R.ETerm (I.forgetTy annotation)] (I.forgetE body) bodyTyping of
        Is b -> case lowerFresh b fresh of
            Refl -> termSubstitution sig annotation value body result valueTyping bodyTyping
preserveClosed sig ws e _ _ d st = preserve sig ws (I.forgetE e) d st

-- | Instantiate a finite body at an ordinary binder and cancel weakening of its result type.
termSubstitution ::
    foreach (sig :: R.Sig) (annotation :: I.Ty (Local Zero)) (value :: I.Expr (Local Zero)) ->
    foreach (body :: I.Expr (Local (Succ Zero))) (result :: I.Ty (Local Zero)) ->
    HasType sig Empty value annotation ->
    R.HasType sig [R.ETerm (I.forgetTy annotation)] (I.forgetE body) (Raw.shiftTy Zero (I.forgetTy result)) ->
    R.HasType sig [] (Raw.substE Zero (Raw.termRepl (I.forgetE value)) (I.forgetE body)) (I.forgetTy result)
termSubstitution sig annotation value body result valueTyping bodyTyping = case unitAt of
    UnitAt u Refl ->
        case O.forgetShiftTy FZ FZ Refl result of
            Refl -> case O.forgetCohEvidence (I.RANom (I.CoRefl u)) value of
                Refl -> case O.forgetSubstE FZ FZ Refl (O.cohEvidence (I.RANom (I.CoRefl u)) value) body of
                    Refl -> case O.forgetSubstTy FZ FZ Refl (O.cohEvidence (I.RANom (I.CoRefl u)) value) (O.shiftTy FZ FZ result) of
                        Refl -> case substShiftTy Zero (Raw.termRepl (I.forgetE value)) (I.forgetTy result) of
                            Refl -> substituteTyping sig FZ (Extend (TermVar annotation) Empty) Empty (I.RANom (I.CoRefl u)) value body (O.shiftTy FZ FZ result) (ReplaceHere (Is (TermVar annotation)) (S.HitTerm (Is (I.forgetE value)) valueTyping)) bodyTyping

-- | Weaken a typing derivation at a finite cutoff.
weakenTyping ::
    forall {n :: Nat} en.
    foreach (sig :: R.Sig) (c :: Fin (Succ n)) (g :: Context n) (out :: Context (Succ n)) ->
    foreach (e :: I.Expr (Local n)) (a :: I.Ty (Local n)) ->
    Insertion c g out en ->
    HasType sig g e a ->
    HasType sig out (O.shiftE c c e) (O.shiftTy c c a)
weakenTyping sig c g _ e a action d =
    case O.forgetShiftE c c Refl e of
        Refl ->
            case O.forgetShiftTy c c Refl a of
                Refl ->
                    W.tyWk sig (finToNat c) (forgetContext g) (I.forgetE e) (forgetInsertion action) d

-- | Weaken a kinding derivation at a finite cutoff.
weakenKinding ::
    forall {n :: Nat} en.
    foreach (sig :: R.Sig) (c :: Fin (Succ n)) (g :: Context n) (out :: Context (Succ n)) ->
    foreach (t :: I.Ty (Local n)) (k :: I.Kind (Local n)) ->
    Insertion c g out en ->
    HasKind sig g t k ->
    HasKind sig out (O.shiftTy c c t) (O.shiftK c c k)
weakenKinding sig c g _ t k action d =
    case O.forgetShiftTy c c Refl t of
        Refl ->
            case O.forgetShiftK c c Refl k of
                Refl ->
                    W.kindWk sig (finToNat c) (forgetContext g) (I.forgetTy t) (forgetInsertion action) d

-- | Weaken a nominal equality at a finite cutoff.
weakenNominal ::
    forall {n :: Nat} en.
    foreach (sig :: R.Sig) (c :: Fin (Succ n)) (g :: Context n) (out :: Context (Succ n)) ->
    foreach (co :: I.Co (Local n)) (a :: I.Ty (Local n)) (b :: I.Ty (Local n)) ->
    Insertion c g out en ->
    CoHas sig g co a b ->
    CoHas sig out (O.shiftCo c c co) (O.shiftTy c c a) (O.shiftTy c c b)
weakenNominal sig c g _ co a b action d =
    case O.forgetShiftCo c c Refl co of
        Refl ->
            case O.forgetShiftTy c c Refl a of
                Refl ->
                    case O.forgetShiftTy c c Refl b of
                        Refl ->
                            W.coWk sig (finToNat c) (forgetContext g) (I.forgetCo co) (forgetInsertion action) d

-- | Weaken a representational equality at a finite cutoff.
weakenRepresentational ::
    forall {n :: Nat} en.
    foreach (sig :: R.Sig) (c :: Fin (Succ n)) (g :: Context n) (out :: Context (Succ n)) ->
    foreach (co :: I.RCo (Local n)) (a :: I.Ty (Local n)) (b :: I.Ty (Local n)) ->
    Insertion c g out en ->
    RCoHas sig g co a b ->
    RCoHas sig out (O.shiftRCo c c co) (O.shiftTy c c a) (O.shiftTy c c b)
weakenRepresentational sig c g _ co a b action d =
    case O.forgetShiftRCo c c Refl co of
        Refl ->
            case O.forgetShiftTy c c Refl a of
                Refl ->
                    case O.forgetShiftTy c c Refl b of
                        Refl ->
                            W.rcoWk sig (finToNat c) (forgetContext g) (I.forgetRCo co) (forgetInsertion action) d

-- | Substitute in a typing derivation at a finite cutoff.
substituteTyping ::
    forall {n :: Nat} h.
    foreach (sig :: R.Sig) (c :: Fin (Succ n)) (g :: Context (Succ n)) (out :: Context n) ->
    foreach (evidence :: I.RArg (Local n)) (value :: I.Expr (Local n)) ->
    foreach (e :: I.Expr (Local (Succ n))) (a :: I.Ty (Local (Succ n))) ->
    Substitution sig c g out evidence value h ->
    HasType sig g e a ->
    HasType sig out (O.substE c c (O.cohEvidence evidence value) e) (O.substTy c c (O.cohEvidence evidence value) a)
substituteTyping sig c g out evidence value e a action d =
    case O.forgetCohEvidence evidence value of
        Refl ->
            case O.forgetSubstE c c Refl (O.cohEvidence evidence value) e of
                Refl ->
                    case O.forgetSubstTy c c Refl (O.cohEvidence evidence value) a of
                        Refl ->
                            S.tySubst sig (finToNat c) (forgetContext g) (forgetContext out) (I.forgetRArg evidence) (I.forgetE value) (I.forgetE e) (forgetSubstitution sig action) d

-- | Substitute in a kinding derivation at a finite cutoff.
substituteKinding ::
    forall {n :: Nat} h.
    foreach (sig :: R.Sig) (c :: Fin (Succ n)) (g :: Context (Succ n)) (out :: Context n) ->
    foreach (evidence :: I.RArg (Local n)) (value :: I.Expr (Local n)) ->
    foreach (t :: I.Ty (Local (Succ n))) (k :: I.Kind (Local (Succ n))) ->
    Substitution sig c g out evidence value h ->
    HasKind sig g t k ->
    HasKind sig out (O.substTy c c (O.cohEvidence evidence value) t) (O.substK c c (O.cohEvidence evidence value) k)
substituteKinding sig c g out evidence value t k action d =
    case O.forgetCohEvidence evidence value of
        Refl ->
            case O.forgetSubstTy c c Refl (O.cohEvidence evidence value) t of
                Refl ->
                    case O.forgetSubstK c c Refl (O.cohEvidence evidence value) k of
                        Refl ->
                            S.kindSubst sig (finToNat c) (forgetContext g) (forgetContext out) (I.forgetRArg evidence) (I.forgetE value) (I.forgetTy t) (forgetSubstitution sig action) d

-- | Substitute in a nominal equality at a finite cutoff.
substituteNominal ::
    forall {n :: Nat} h.
    foreach (sig :: R.Sig) (c :: Fin (Succ n)) (g :: Context (Succ n)) (out :: Context n) ->
    foreach (evidence :: I.RArg (Local n)) (value :: I.Expr (Local n)) ->
    foreach (co :: I.Co (Local (Succ n))) (a :: I.Ty (Local (Succ n))) (b :: I.Ty (Local (Succ n))) ->
    Substitution sig c g out evidence value h ->
    CoHas sig g co a b ->
    CoHas sig out (O.substCo c c (O.cohEvidence evidence value) co) (O.substTy c c (O.cohEvidence evidence value) a) (O.substTy c c (O.cohEvidence evidence value) b)
substituteNominal sig c g out evidence value co a b action d =
    case O.forgetCohEvidence evidence value of
        Refl ->
            case O.forgetSubstCo c c Refl (O.cohEvidence evidence value) co of
                Refl ->
                    case O.forgetSubstTy c c Refl (O.cohEvidence evidence value) a of
                        Refl ->
                            case O.forgetSubstTy c c Refl (O.cohEvidence evidence value) b of
                                Refl ->
                                    S.coSubst sig (finToNat c) (forgetContext g) (forgetContext out) (I.forgetRArg evidence) (I.forgetE value) (I.forgetCo co) (forgetSubstitution sig action) d

-- | Substitute in a representational equality at a finite cutoff.
substituteRepresentational ::
    forall {n :: Nat} h.
    foreach (sig :: R.Sig) (c :: Fin (Succ n)) (g :: Context (Succ n)) (out :: Context n) ->
    foreach (evidence :: I.RArg (Local n)) (value :: I.Expr (Local n)) ->
    foreach (co :: I.RCo (Local (Succ n))) (a :: I.Ty (Local (Succ n))) (b :: I.Ty (Local (Succ n))) ->
    Substitution sig c g out evidence value h ->
    RCoHas sig g co a b ->
    RCoHas sig out (O.substRCo c c (O.cohEvidence evidence value) co) (O.substTy c c (O.cohEvidence evidence value) a) (O.substTy c c (O.cohEvidence evidence value) b)
substituteRepresentational sig c g out evidence value co a b action d =
    case O.forgetCohEvidence evidence value of
        Refl ->
            case O.forgetSubstRCo c c Refl (O.cohEvidence evidence value) co of
                Refl ->
                    case O.forgetSubstTy c c Refl (O.cohEvidence evidence value) a of
                        Refl ->
                            case O.forgetSubstTy c c Refl (O.cohEvidence evidence value) b of
                                Refl ->
                                    S.rcoSubst sig (finToNat c) (forgetContext g) (forgetContext out) (I.forgetRArg evidence) (I.forgetE value) (I.forgetRCo co) (forgetSubstitution sig action) d
