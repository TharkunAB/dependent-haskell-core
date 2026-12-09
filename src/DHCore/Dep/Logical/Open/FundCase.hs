{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The cases of the open fundamental theorem for the case eliminators
(step 13b-3e). See Note [The open fundamental theorem] in
"DHCore.Dep.Logical.Open.FundBase".
-}
module DHCore.Dep.Logical.Open.FundCase (
    reflectAtO,
    fundCaseMatchO,
    litBranchO,
    fundCaseLitO,
) where

import DHCore.Dep.Context
import DHCore.Dep.Lemmas (substShiftTy (..))
import DHCore.Dep.Logical.NbE (LogicalTypeHit (..), SubList (..), lenEntries (..))
import DHCore.Dep.Logical.Neutral (Ne (..), NeReach (..), NeVal (..), forceNeVal (..))
import DHCore.Dep.Logical.Open.Elim (reflect0)
import DHCore.Dep.Logical.Open.FundBase (FundIH, FundRes, LitIH (..))
import DHCore.Dep.Logical.Open.FundTerm (redAtExpandO)
import DHCore.Dep.Logical.Open.Relation
import DHCore.Dep.Logical.Open.SemSub (SemHitO (..), SemPartO (..), SemSub (..), semSubToSubOk)
import DHCore.Dep.Logical.Open.Steps (CastStack (..), ncsSingle, ncsTrans, preserveSteps, stepsCaseLitScrut, stepsCaseMatchScrut)
import DHCore.Dep.Logical.Skeleton (primFromTagTag, skel0 (..))
import DHCore.Dep.Logical.SubAction (actEAt (..), actEsAt (..), actTyAt (..))
import DHCore.Dep.Logical.SubActionAlt (actEAtBranchAt)
import DHCore.Dep.Logical.SubActionCon (actEAtCaseLit, actEAtCaseMatch, actTyAtMatch, actTyAtPrim, actTyAtShift)
import DHCore.Dep.Logical.SubstCompose (hasTypeSubstList)
import DHCore.Dep.Logical.Typing (Level (..), LogicalHasType, LogicalRuntimeType (..), logicalToHasType)
import DHCore.Dep.Logical.Wk (Wk (..))
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Sig
import DHCore.Dep.Subst (Hit (..))
import DHCore.Dep.Syntax hiding (shiftEN)
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | 'reflect0' and 'R1Ne' at a level.
reflectAtO :: foreach (sig :: Sig) (rt :: RoleTable) (lvl :: Level) (t :: Ty) -> NeVal sig g e -> RedAtO sig rt lvl t g e
reflectAtO sig rt L0 t nv = reflect0 sig rt (skel0 sig rt t) nv
reflectAtO _ _ L1 _ nv = R1Ne nv

-- | 'LTyCaseMatch'.
fundCaseMatchO ::
    foreach (sig :: Sig) (rt :: RoleTable) (gt :: List Entry) (sl :: SubList) (lvl :: Level) (e :: Expr) (r :: Ty) (m :: Expr) (u :: Expr) ->
    FundRes sig rt gt sl L0 e TMatchability ->
    FundRes sig rt gt sl lvl m r ->
    FundRes sig rt gt sl lvl u r ->
    FundRes sig rt gt sl lvl (ECaseMatch e r m u) r
fundCaseMatchO sig rt gt sl lvl e r m u re rm ru =
    case actEAtCaseMatch (lenEntries gt) Zero sl e r m u of
        Refl -> case actTyAtMatch (lenEntries gt) Zero sl of
            Refl -> case re of
                MVBare (Is mFlag) st -> case mFlag of
                    Matchable -> redAtExpandO sig rt lvl (actTyAt (lenEntries gt) Zero sl r) (ncsTrans (stepsCaseMatchScrut st) (ncsSingle Refl SCaseMatchM)) rm
                    Unmatchable -> redAtExpandO sig rt lvl (actTyAt (lenEntries gt) Zero sl r) (ncsTrans (stepsCaseMatchScrut st) (ncsSingle Refl SCaseMatchU)) ru
                MVCast (Is mFlag) _ st -> case mFlag of
                    Matchable -> redAtExpandO sig rt lvl (actTyAt (lenEntries gt) Zero sl r) (ncsTrans (stepsCaseMatchScrut st) (ncsSingle Refl SCaseMatchCastM)) rm
                    Unmatchable -> redAtExpandO sig rt lvl (actTyAt (lenEntries gt) Zero sl r) (ncsTrans (stepsCaseMatchScrut st) (ncsSingle Refl SCaseMatchCastU)) ru
                MVNe nv -> case forceNeVal CSNone nv of
                    NeReach n st ne ->
                        reflectAtO
                            sig
                            rt
                            lvl
                            (actTyAt (lenEntries gt) Zero sl r)
                            (NVBase (ECaseMatch n (actTyAt (lenEntries gt) Zero sl r) (actEAt (lenEntries gt) Zero sl m) (actEAt (lenEntries gt) Zero sl u)) (NeCaseMatch ne) (stepsCaseMatchScrut st))

-- | Select the result of the branch at an index of a literal case.
litBranchO ::
    foreach (idx :: Maybe Nat) (ks :: List PrimLit) (arms :: List Expr) (def :: Expr) ->
    LitIH sig rt gt sl g lvl ks arms t ->
    FundRes sig rt gt sl lvl def t ->
    FundRes sig rt gt sl lvl (branchAt idx arms def) t
litBranchO Nothing _ _ _ _ rdef = rdef
litBranchO (Just _) [] [] _ LIHNil rdef = rdef
litBranchO (Just Zero) (_ : _) (_ : _) _ (LIHCons _ ra _) _ = ra
litBranchO (Just (Succ n)) (_ : ks) (_ : arms) def (LIHCons _ _ rest) rdef = litBranchO (Just n) ks arms def rest rdef

-- | The semantic substitution extended by a literal, at the same target.
litSemSubO ::
    foreach (gt :: List Entry) (sl :: SubList) (l :: PrimLit) ->
    SemSub sig rt gt sl g ->
    SemSub sig rt gt (SLCons (RANom (CoRefl unitBody)) (ELit l) sl) (ETerm (TPrim (litType l)) : g)
litSemSubO gt sl l ss = case actTyAtPrim (lenEntries gt) Zero sl (litType l) of
    Refl -> case primFromTagTag (litType l) of
        Refl -> SSCons ss (SemHitO (HitTerm (Is (ELit l)) TyLit) LTHTerm (SPTerm (R1Base LPrimitiveResult (PVBare (Is l) Refl StarRefl))))

{- | The branch of a literal case at the literal @l@: the semantic
substitution extended by the literal, at the same target.
-}
litCaseBranchO ::
    foreach (sig :: Sig) (rt :: RoleTable) (gt :: List Entry) (g :: List Entry) (sl :: SubList) (lvl :: Level) (l :: PrimLit) (r :: Ty) (ks :: List PrimLit) (arms :: List Expr) (def :: Expr) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    FundIH sig rt (ETerm (TPrim (litType l)) : g) lvl def (shiftTy Zero r) ->
    ( foreach (gt1 :: List Entry) (sl1 :: SubList) ->
      World sig WkId gt1 gt1 ->
      SemSub sig rt gt1 sl1 (ETerm (TPrim (litType l)) : g) ->
      LitIH sig rt gt1 sl1 (ETerm (TPrim (litType l)) : g) lvl ks arms (shiftTy Zero r)
    ) ->
    RedAtO
        sig
        rt
        lvl
        (actTyAt (lenEntries gt) Zero sl r)
        gt
        (substE Zero (termRepl (ELit l)) (branchAt (findLit l ks) (actEsAt (lenEntries gt) (Succ Zero) sl arms) (actEAt (lenEntries gt) (Succ Zero) sl def)))
litCaseBranchO sig rt gt g sl lvl l r ks arms def wd ss ihDef ihLits =
    case actTyAtShift (lenEntries gt) Zero sl r of
        Refl -> case substShiftTy Zero (termRepl (ELit l)) (actTyAt (lenEntries gt) Zero sl r) of
            Refl -> case actEAtBranchAt (lenEntries gt) (Succ Zero) sl (findLit l ks) arms def of
                Refl ->
                    litBranchO
                        (findLit l ks)
                        ks
                        arms
                        def
                        (ihLits gt (SLCons (RANom (CoRefl unitBody)) (ELit l) sl) wd (litSemSubO gt sl l ss))
                        (ihDef gt (SLCons (RANom (CoRefl unitBody)) (ELit l) sl) wd (litSemSubO gt sl l ss))

-- | 'LTyCaseLit'.
fundCaseLitO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (lvl :: Level) (p :: PrimTy) (e :: Expr) (r :: Ty) (ks :: List PrimLit) (arms :: List Expr) (def :: Expr) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalHasType sig g L0 e (TPrim p) ->
    FundRes sig rt gt sl L0 e (TPrim p) ->
    FundIH sig rt (ETerm (TPrim p) : g) lvl def (shiftTy Zero r) ->
    ( foreach (gt1 :: List Entry) (sl1 :: SubList) ->
      World sig WkId gt1 gt1 ->
      SemSub sig rt gt1 sl1 (ETerm (TPrim p) : g) ->
      LitIH sig rt gt1 sl1 (ETerm (TPrim p) : g) lvl ks arms (shiftTy Zero r)
    ) ->
    FundRes sig rt gt sl lvl (ECaseLit e r ks arms def) r
fundCaseLitO sig rt ws gt g sl lvl p e r ks arms def wd ss de re ihDef ihLits =
    case actEAtCaseLit (lenEntries gt) Zero sl e r ks arms def of
        Refl -> case actTyAtPrim (lenEntries gt) Zero sl p of
            Refl -> case primFromTagTag p of
                Refl -> case re of
                    PVBare (Is l) eqL st -> case eqL of
                        Refl ->
                            redAtExpandO
                                sig
                                rt
                                lvl
                                (actTyAt (lenEntries gt) Zero sl r)
                                (ncsTrans (stepsCaseLitScrut st) (ncsSingle Refl SLitCase))
                                (litCaseBranchO sig rt gt g sl lvl l r ks arms def wd ss ihDef ihLits)
                    PVCast (Is l) (Is r0) eqL st -> case eqL of
                        Refl ->
                            redAtExpandO
                                sig
                                rt
                                lvl
                                (actTyAt (lenEntries gt) Zero sl r)
                                ( ncsTrans
                                    (stepsCaseLitScrut st)
                                    ( ncsSingle
                                        Refl
                                        ( SLitCaseCast
                                            ( case preserveSteps sig gt ws (actEAt (lenEntries gt) Zero sl e) (ECastR (ELit l) r0) (hasTypeSubstList sig gt g sl [] e (semSubToSubOk ss) (logicalToHasType sig de)) st of
                                                TyCastR TyLit h _ -> h
                                                TyCastRPrim TyLit h -> h
                                            )
                                        )
                                    )
                                )
                                (litCaseBranchO sig rt gt g sl lvl l r ks arms def wd ss ihDef ihLits)
                    PVNe nv -> case forceNeVal CSNone nv of
                        NeReach n st ne ->
                            reflectAtO
                                sig
                                rt
                                lvl
                                (actTyAt (lenEntries gt) Zero sl r)
                                (NVBase (ECaseLit n (actTyAt (lenEntries gt) Zero sl r) ks (actEsAt (lenEntries gt) (Succ Zero) sl arms) (actEAt (lenEntries gt) (Succ Zero) sl def)) (NeCaseLit ne) (stepsCaseLitScrut st))
