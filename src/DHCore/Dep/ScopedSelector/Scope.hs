{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | A constructor WHNF and its observer under two retained lexical binders.
module DHCore.Dep.ScopedSelector.Scope (Scope (..), Plug, plug (..), FromCase (..), Selected (..), observe (..), ClosedR) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Context
import DHCore.Dep.EraseThm.Step (RTerm (..), eraseTerm (..), substRTerm (..))
import DHCore.Dep.Lemmas (shiftShiftTy, substShiftTy)
import DHCore.Dep.Meta (applyGAlt)
import DHCore.Dep.Preserve.PackageCase (openCaseAtWitness)
import DHCore.Dep.Sig (AlgDecl (..), AlgEq (..), LookupAlg (..), galtTy (..), lookupAlgUnique, lookupVal)
import DHCore.Dep.Step (Step (..), StepsTo, Value (..), applyOrd (..))
import DHCore.Dep.StepLemmas (applyOrdSlotOrder)
import DHCore.Dep.StrictFields
import DHCore.Dep.Subst (Hit (..), SubstAt (..), tySubst)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import DHCore.Dep.Weaken (tyWk)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | The body remains open. Its result has the type of the original outer context.
data Scope (sig :: Sig) (g :: List Entry) (p :: Expr) (e :: Expr) (r :: Ty) where
    Scope ::
        Is k ->
        Is b ->
        HasType sig g p (TExists f k b) ->
        HasType sig (ETerm b : EType k : g) e (shiftTy Zero (shiftTy Zero r)) ->
        Scope sig g p e r

-- | Substitute the scoped producer below the two private binders.
type Plug e frame = substE Zero (termRepl e) (shiftE (Succ Zero) (shiftE (Succ Zero) frame))

-- | Move a one-hole consumer under the private witness and payload. The consumer may return a function.
plug ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) (a :: Ty) (r :: Ty) (frame :: Expr) ->
    Scope sig g p e a -> HasType sig (ETerm a : g) frame (shiftTy Zero r) -> Scope sig g p (Plug e frame) r
plug sig g e a r frame (Scope (Is k) (Is b) dp de) df =
    let one = Succ Zero
        g1 = EType k : g
        g2 = ETerm b : g1
        a1 = shiftTy Zero a
        a2 = shiftTy Zero a1
        r1 = shiftTy Zero r
        r2 = shiftTy Zero r1
        f1 = shiftE one frame
        f2 = shiftE one f1
        d1 = tyWk @(EType k) sig one (ETerm a : g) frame (InsS InsZ) df
        d2 = tyWk @(ETerm b) sig one (ETerm a1 : g1) f1 (InsS InsZ) d1
        sub = SZ (Is (ETerm a2)) (HitTerm (Is e) de)
     in case shiftShiftTy @Zero @Zero LEZero r of
            Refl -> case shiftShiftTy @Zero @Zero LEZero r1 of
                Refl -> case substShiftTy Zero (termRepl e) r2 of
                    Refl -> Scope (Is k) (Is b) dp (tySubst sig Zero (ETerm a2 : g2) g2 (RANom (CoRefl unitBody)) e f2 sub d2)

-- | Select the actual alternative and type it at the constructor telescope.
data Chosen sig g q alts i slots ts r where
    Chosen :: Is alt -> Lookup alts i alt -> SlotMultsOk q slots (tyArgs (revTys ts)) pis -> HasType sig g alt (galtTy slots pis (tyArgs (revTys ts)) r) -> Chosen sig g q alts i slots ts r

choose :: foreach (alts :: List Expr) -> AltsOk sig g q alts cs ts r -> Lookup cs i (MkCon slots) -> Chosen sig g q alts i slots ts r
choose [] AltsNil hit = case hit of {}
choose (a : _) (AltsCons smOk da _) LHere = Chosen (Is a) LHere smOk da
choose (_ : as) (AltsCons _ _ ds) (LThere h) = case choose as ds h of
    Chosen a at smOk da -> Chosen a (LThere at) smOk da

-- | The alternative selected from the actual constructor tag.
data FromCase (src :: Expr) (target :: Expr) where
    FromCase ::
        Is alt ->
        Lookup (substEs Zero (typeRepl w) arms) i alt ->
        FromCase (EUnpackCase schema (EPack schema w (ECon d i ts ord xs kos es)) r arms) (applyOrd ord alt xs kos es)

-- | Keep the typed reduct and its existing operational trace beneath both binders.
data Selected sig g p src r where
    Selected :: Is target -> FromCase src target -> StepsTo sig ctx src target -> Scope sig g p target r -> Selected sig g p src r

-- | Open the result package and select its visible constructor without inspecting the original package.
observe ::
    foreach (sig :: Sig) (g :: List Entry) (schema :: Ty) (w :: Ty) (d :: Nat) (i :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (r :: Ty) (arms :: List Expr) ->
    FieldsReady ELit ord es ->
    Scope sig g p (EUnpackCase schema (EPack schema w (ECon d i ts ord xs kos es)) (shiftTy Zero (shiftTy Zero r)) arms) r ->
    Selected sig g p (EUnpackCase schema (EPack schema w (ECon d i ts ord xs kos es)) (shiftTy Zero (shiftTy Zero r)) arms) r
observe sig g schema w d i ts ord xs kos es r arms ready (Scope (Is k) (Is b) dp (TyUnpackCase (Is hd) (Is args) _ (TyPack _ kw field) l ka kr da)) = case schema of
    TExists _ ki _ -> case l of
        LookupAlg l' alg -> case alg of
            AlgInd -> case lookupVal sig l' of
                Is (MkDecl ks cs) ->
                    let ctx = ETerm b : EType k : g
                        result = shiftTy Zero (shiftTy Zero r)
                        alts = substEs Zero (typeRepl w) arms
                     in observeOpened sig g schema w d i ts ord xs kos es r arms ready (Is k) (Is b) dp ctx result alts Refl Refl Refl (openCaseAtWitness sig ctx ki hd args ks cs w (ECon d i ts ord xs kos es) result arms kw field l ka kr da)
            AlgCo -> case lookupVal sig l' of
                Is (MkCoDecl ks cs) ->
                    let ctx = ETerm b : EType k : g
                        result = shiftTy Zero (shiftTy Zero r)
                        alts = substEs Zero (typeRepl w) arms
                     in observeOpened sig g schema w d i ts ord xs kos es r arms ready (Is k) (Is b) dp ctx result alts Refl Refl Refl (openCaseAtWitness sig ctx ki hd args ks cs w (ECon d i ts ord xs kos es) result arms kw field l ka kr da)

observeOpened ::
    foreach (sig :: Sig) (g :: List Entry) (schema :: Ty) (w :: Ty) (d :: Nat) (i :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (r :: Ty) (arms :: List Expr) ->
    FieldsReady ELit ord es ->
    Is k ->
    Is b ->
    HasType sig g p (TExists f k b) ->
    foreach (ctx :: List Entry) (result :: Ty) (alts :: List Expr) ->
    ctx :~: (ETerm b : EType k : g) ->
    result :~: shiftTy Zero (shiftTy Zero r) ->
    alts :~: substEs Zero (typeRepl w) arms ->
    HasType sig ctx (ECase TMultMany (ECon d i ts ord xs kos es) result alts) result ->
    Selected sig g p (EUnpackCase schema (EPack schema w (ECon d i ts ord xs kos es)) (shiftTy Zero (shiftTy Zero r)) arms) r
observeOpened sig g schema w d i ts ord xs kos es r arms ready (Is k) (Is b) dp ctx result alts Refl Refl Refl (TyCase _ (TyCon lc hit _ slotsOk) ld@(LookupAlg ld' _) argsK _ branches) =
    case conPartsKArgs ld' (Is (tConApp d ts)) argsK of
        Is2 hd2 ts2 -> case tConSpineConApp d ts of
            Refl -> case tConSpineConApp hd2 ts2 of
                Refl -> case lookupAlgUnique ld lc of
                    AlgEq Refl Refl -> case lc of
                        LookupAlg lc' AlgInd -> case lookupVal sig lc' of
                            Is (MkDecl _ cons) -> case lookupVal cons hit of
                                Is (MkCon slots) -> case choose alts branches hit of
                                    Chosen (Is alt) at smOk dal -> case slotMultsPis TMultMany slots (tyArgs (revTys ts)) smOk of
                                        Is pis -> case applyOrdSlotOrder slots alt xs kos es of
                                            Refl ->
                                                let trace :: StepsTo sig ctx (EUnpackCase schema (EPack schema w (ECon d i ts ord xs kos es)) result arms) (applyOrd ord alt xs kos es)
                                                    trace = StarStep (SOpenCasePack (VCon ready)) (StarStep (SCase ready at) StarRefl)
                                                 in Selected (Is (applyOrd ord alt xs kos es)) (FromCase (Is alt) at) trace (Scope (Is k) (Is b) dp (applyGAlt sig ctx alt slots pis xs kos es (tyArgs (revTys ts)) result dal slotsOk))
                        LookupAlg lc' AlgCo -> case lookupVal sig lc' of
                            Is (MkCoDecl _ cons) -> case lookupVal cons hit of
                                Is (MkCon slots) -> case choose alts branches hit of
                                    Chosen (Is alt) at smOk dal -> case slotMultsPis TMultMany slots (tyArgs (revTys ts)) smOk of
                                        Is pis -> case applyOrdSlotOrder slots alt xs kos es of
                                            Refl ->
                                                let trace :: StepsTo sig ctx (EUnpackCase schema (EPack schema w (ECon d i ts ord xs kos es)) result arms) (applyOrd ord alt xs kos es)
                                                    trace = StarStep (SOpenCasePack (VCon ready)) (StarStep (SCase ready at) StarRefl)
                                                 in Selected (Is (applyOrd ord alt xs kos es)) (FromCase (Is alt) at) trace (Scope (Is k) (Is b) dp (applyGAlt sig ctx alt slots pis xs kos es (tyArgs (revTys ts)) result dal slotsOk))

-- | Close only the erased term, where the private type has no runtime representation.
type ClosedR p e = substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd (eraseTerm e))
