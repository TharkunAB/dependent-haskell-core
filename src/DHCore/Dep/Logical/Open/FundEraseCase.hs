{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The cases of the binary fundamental lemma for erasure (steps 13b-5b
and 13b-5b') for the matchability case, the literal case and 'let', at
Level 0 and at Level 1. See Note [The binary fundamental lemma] in
"DHCore.Dep.Logical.Open.FundEraseBase". The Level 1 copies have the
same proofs, with 'RelE1' at the type in place of 'RelE0' at its
skeleton.
-}
module DHCore.Dep.Logical.Open.FundEraseCase (
    fundCaseMatchE,
    LitE (..),
    litBranchE,
    fundCaseLitE,
    fundLetE,
    fundCaseMatchE1,
    LitE1 (..),
    litBranchE1,
    fundCaseLitE1,
    fundLetE1,
) where

import DHCore.Dep.Context
import DHCore.Dep.EraseThm (RStep (..), RStepsTo, RTerm (..), substRTerm (..))
import DHCore.Dep.EraseThm.RuntimePSubst (psubstR (..), psubstRBranchAt, psubstRCons, psubstRs (..))
import DHCore.Dep.Fresh (FreshTy)
import DHCore.Dep.Hilbert.SystemTCompileCore (rStepsCaseScrut)
import DHCore.Dep.Lemmas (substShiftTy (..))
import DHCore.Dep.Logical.NbE (LogicalTypeHit (..), SubList (..))
import DHCore.Dep.Logical.Open.EraseRel (RelE0, RelE1 (..), RelMatch (..), RelPrim (..), SrcVal (..), relE1ExpandR, relE1ExpandS, relExpandR, relExpandS)
import DHCore.Dep.Logical.Open.FundEraseBase
import DHCore.Dep.Logical.Open.Steps (ncsSingle, ncsTrans, preserveSteps, stepsCaseLitScrut, stepsCaseMatchScrut)
import DHCore.Dep.Logical.Skeleton (primFromTagTag (..), skel0 (..))
import DHCore.Dep.Logical.SubAction (actEAt (..), actEsAt (..), actTyAt (..))
import DHCore.Dep.Logical.SubActionAlt (actEAtBranchAt, actTyAtFreshZero)
import DHCore.Dep.Logical.SubActionCon (actEAtCaseLit, actEAtCaseMatch, actEAtLet, actTyAtMatch, actTyAtPrim, actTyAtShift)
import DHCore.Dep.Logical.SubActionHelp (actTyAtLower)
import DHCore.Dep.Logical.SubstCompose (hasTypeSubstList)
import DHCore.Dep.Logical.Typing (Level (..), LogicalHasType, LogicalRuntimeType (..), logicalToHasType)
import DHCore.Dep.Prim (PrimLit, PrimTy, litType (..))
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Retained (lowerFresh)
import DHCore.Dep.Sig
import DHCore.Dep.StrictFields (FieldsReady (..))
import DHCore.Dep.Subst (Hit (..))
import DHCore.Dep.Syntax hiding (RCoApp, shiftEN)
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..), starSingle, starTrans)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

--------------------------------------------------------------------------------
-- Matchability case
--------------------------------------------------------------------------------

{- | 'LTyCaseMatch' at Level 0: both sides take the same branch. The
runtime case has the two branches as 0-ary alternatives.
-}
fundCaseMatchE ::
    foreach (sig :: Sig) (rt :: RoleTable) (sl :: SubList) (rl :: List RTerm) (e :: Expr) (r :: Ty) (m :: Expr) (u :: Expr) (re :: RTerm) (rm :: RTerm) (ru :: RTerm) ->
    RelRes sig rt sl rl e TMatchability re ->
    RelRes sig rt sl rl m r rm ->
    RelRes sig rt sl rl u r ru ->
    RelRes sig rt sl rl (ECaseMatch e r m u) r (RCase re [rm, ru])
fundCaseMatchE sig rt sl _ e r m u _ _ _ relE relM relU =
    case actEAtCaseMatch Zero Zero sl e r m u of
        Refl -> case actTyAtMatch Zero Zero sl of
            Refl -> case relE of
                RelMatch (Is flag) sv rst -> case flag of
                    Matchable ->
                        relExpandR
                            sig
                            rt
                            (skel0 sig rt (actTyAt Zero Zero sl r))
                            (starTrans (rStepsCaseScrut rst) (starSingle (RSCase ReadyEnd LHere)))
                            ( case sv of
                                SVBare st -> relExpandS sig rt (skel0 sig rt (actTyAt Zero Zero sl r)) (ncsTrans (stepsCaseMatchScrut st) (ncsSingle Refl SCaseMatchM)) relM
                                SVCast _ st -> relExpandS sig rt (skel0 sig rt (actTyAt Zero Zero sl r)) (ncsTrans (stepsCaseMatchScrut st) (ncsSingle Refl SCaseMatchCastM)) relM
                            )
                    Unmatchable ->
                        relExpandR
                            sig
                            rt
                            (skel0 sig rt (actTyAt Zero Zero sl r))
                            (starTrans (rStepsCaseScrut rst) (starSingle (RSCase ReadyEnd (LThere LHere))))
                            ( case sv of
                                SVBare st -> relExpandS sig rt (skel0 sig rt (actTyAt Zero Zero sl r)) (ncsTrans (stepsCaseMatchScrut st) (ncsSingle Refl SCaseMatchU)) relU
                                SVCast _ st -> relExpandS sig rt (skel0 sig rt (actTyAt Zero Zero sl r)) (ncsTrans (stepsCaseMatchScrut st) (ncsSingle Refl SCaseMatchCastU)) relU
                            )

--------------------------------------------------------------------------------
-- Literal case
--------------------------------------------------------------------------------

-- | The arms of a literal case with their results, before any substitution.
type LitE :: Sig -> RoleTable -> List Entry -> List PrimLit -> List Expr -> Ty -> List RTerm -> Type
data LitE sig rt g ks arms t rarms where
    LENil :: LitE sig rt g [] [] t []
    LECons :: FundE sig rt g arm t rarm -> LitE sig rt g ks arms t rarms -> LitE sig rt g (l : ks) (arm : arms) t (rarm : rarms)

-- | Select the result of the branch at an index of a literal case, on both sides.
litBranchE ::
    foreach (idx :: Maybe Nat) (ks :: List PrimLit) (arms :: List Expr) (def :: Expr) (rarms :: List RTerm) (rdef :: RTerm) ->
    LitE sig rt g ks arms t rarms ->
    FundE sig rt g def t rdef ->
    FundE sig rt g (branchAt idx arms def) t (branchAt idx rarms rdef)
litBranchE Nothing _ _ _ _ _ _ fdef = fdef
litBranchE (Just _) [] [] _ [] _ LENil fdef = fdef
litBranchE (Just Zero) (_ : _) (_ : _) _ (_ : _) _ (LECons fa _) _ = fa
litBranchE (Just (Succ n)) (_ : ks) (_ : arms) def (_ : rarms) rdef (LECons _ rest) fdef = litBranchE (Just n) ks arms def rarms rdef rest fdef

-- | Multi-step congruence in the scrutinee of a runtime literal case.
rStepsCaseLitScrut :: RStepsTo e e' -> RStepsTo (RCaseLit e keys arms def) (RCaseLit e' keys arms def)
rStepsCaseLitScrut StarRefl = StarRefl
rStepsCaseLitScrut (StarStep st rest) = StarStep (RSCaseLitScrut st) (rStepsCaseLitScrut rest)

{- | The branch of a literal case at the literal @l@ on both sides: the
selected result at the substitutions extended by the literal.
-}
litCaseBranchE ::
    foreach (sig :: Sig) (rt :: RoleTable) (sl :: SubList) (rl :: List RTerm) (l :: PrimLit) (r :: Ty) (ks :: List PrimLit) (arms :: List Expr) (def :: Expr) (rarms :: List RTerm) (rdef :: RTerm) ->
    RelSub sig rt g sl rl ->
    LitE sig rt (ETerm (TPrim (litType l)) : g) ks arms (shiftTy Zero r) rarms ->
    FundE sig rt (ETerm (TPrim (litType l)) : g) def (shiftTy Zero r) rdef ->
    RelE0
        sig
        rt
        (skel0 sig rt (actTyAt Zero Zero sl r))
        (substE Zero (termRepl (ELit l)) (branchAt (findLit l ks) (actEsAt Zero (Succ Zero) sl arms) (actEAt Zero (Succ Zero) sl def)))
        (substRTerm Zero (RLit l) (branchAt (findLit l ks) (psubstRs (Succ Zero) rl rarms) (psubstR (Succ Zero) rl rdef)))
litCaseBranchE sig rt sl rl l r ks arms def rarms rdef rs lits fdef =
    case actTyAtShift Zero Zero sl r of
        Refl -> case substShiftTy Zero (termRepl (ELit l)) (actTyAt Zero Zero sl r) of
            Refl -> case actEAtBranchAt Zero (Succ Zero) sl (findLit l ks) arms def of
                Refl -> case psubstRBranchAt (Succ Zero) rl (findLit l ks) rarms rdef of
                    Refl -> case psubstRCons Zero (RLit l) rl (branchAt (findLit l ks) rarms rdef) of
                        Refl -> case actTyAtPrim Zero Zero sl (litType l) of
                            Refl -> case primFromTagTag (litType l) of
                                Refl -> case litBranchE (findLit l ks) ks arms def rarms rdef lits fdef of
                                    FundE fb ->
                                        fb
                                            (SLCons (RANom (CoRefl unitBody)) (ELit l) sl)
                                            (RLit l : rl)
                                            (RSubCons rs (HitTerm (Is (ELit l)) TyLit) LTHTerm (RPTerm (RE1Base LPrimitiveResult (RelPrim (Is l) Refl (SVBare StarRefl) StarRefl))))

-- | 'LTyCaseLit' at Level 0: both sides take the same branch, with the literal bound.
fundCaseLitE ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (g :: List Entry) (sl :: SubList) (rl :: List RTerm) (p :: PrimTy) (e :: Expr) (r :: Ty) (ks :: List PrimLit) (arms :: List Expr) (def :: Expr) (re :: RTerm) (rarms :: List RTerm) (rdef :: RTerm) ->
    RelSub sig rt g sl rl ->
    LogicalHasType sig g L0 e (TPrim p) ->
    RelRes sig rt sl rl e (TPrim p) re ->
    LitE sig rt (ETerm (TPrim p) : g) ks arms (shiftTy Zero r) rarms ->
    FundE sig rt (ETerm (TPrim p) : g) def (shiftTy Zero r) rdef ->
    RelRes sig rt sl rl (ECaseLit e r ks arms def) r (RCaseLit re ks rarms rdef)
fundCaseLitE sig rt ws g sl rl p e r ks arms def _ rarms rdef rs de relE lits fdef =
    case actEAtCaseLit Zero Zero sl e r ks arms def of
        Refl -> case actTyAtPrim Zero Zero sl p of
            Refl -> case primFromTagTag p of
                Refl -> case relE of
                    RelPrim (Is l) eqL sv rst -> case eqL of
                        Refl ->
                            relExpandR
                                sig
                                rt
                                (skel0 sig rt (actTyAt Zero Zero sl r))
                                (starTrans (rStepsCaseLitScrut rst) (starSingle RSLitCase))
                                ( case sv of
                                    SVBare st ->
                                        relExpandS
                                            sig
                                            rt
                                            (skel0 sig rt (actTyAt Zero Zero sl r))
                                            (ncsTrans (stepsCaseLitScrut st) (ncsSingle Refl SLitCase))
                                            (litCaseBranchE sig rt sl rl l r ks arms def rarms rdef rs lits fdef)
                                    SVCast (Is r0) st ->
                                        relExpandS
                                            sig
                                            rt
                                            (skel0 sig rt (actTyAt Zero Zero sl r))
                                            ( ncsTrans
                                                (stepsCaseLitScrut st)
                                                ( ncsSingle
                                                    Refl
                                                    ( SLitCaseCast
                                                        ( case preserveSteps sig [] ws (actEAt Zero Zero sl e) (ECastR (ELit l) r0) (hasTypeSubstList sig [] g sl [] e (relSubToSubOk rs) (logicalToHasType sig de)) st of
                                                            TyCastR TyLit h _ -> h
                                                            TyCastRPrim TyLit h -> h
                                                        )
                                                    )
                                                )
                                            )
                                            (litCaseBranchE sig rt sl rl l r ks arms def rarms rdef rs lits fdef)
                                )

--------------------------------------------------------------------------------
-- Let
--------------------------------------------------------------------------------

{- | 'LTyLet' with a Level 0 body: the body at the substitutions extended
by the bound term, expanded by one let step on each side. The bound term
can be at either level: its result is 'RelRes1', as 'RPTerm' holds it.
-}
fundLetE ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (sl :: SubList) (rl :: List RTerm) (mp :: Ty) (a :: Ty) (e :: Expr) (body :: Expr) (r :: Ty) (re :: RTerm) (rb :: RTerm) ->
    RelSub sig rt g sl rl ->
    LogicalHasType sig g lvl e a ->
    FreshTy Zero r ->
    RelRes1 sig rt sl rl e a re ->
    FundE sig rt (ETerm a : g) body r rb ->
    RelRes sig rt sl rl (ELet mp a e body) (lowerTy r) (RLet re rb)
fundLetE sig rt g sl rl mp a e body r re rb rs de fr relE (FundE fb) =
    case actEAtLet Zero Zero sl mp a e body of
        Refl -> case actTyAtLower Zero Zero sl r of
            Refl -> case lowerFresh (actTyAt Zero (Succ Zero) sl r) (actTyAtFreshZero Zero Zero sl r fr) of
                Refl -> case substShiftTy Zero (termRepl (actEAt Zero Zero sl e)) (lowerTy (actTyAt Zero (Succ Zero) sl r)) of
                    Refl -> case psubstRCons Zero (psubstR Zero rl re) rl rb of
                        Refl ->
                            relExpandR
                                sig
                                rt
                                (skel0 sig rt (lowerTy (actTyAt Zero (Succ Zero) sl r)))
                                (starSingle RSLet)
                                ( relExpandS
                                    sig
                                    rt
                                    (skel0 sig rt (lowerTy (actTyAt Zero (Succ Zero) sl r)))
                                    (ncsSingle Refl SLet)
                                    ( fb
                                        (SLCons (RANom (CoRefl unitBody)) (actEAt Zero Zero sl e) sl)
                                        (psubstR Zero rl re : rl)
                                        ( RSubCons
                                            rs
                                            (HitTerm (Is (actEAt Zero Zero sl e)) (hasTypeSubstList sig [] g sl [] e (relSubToSubOk rs) (logicalToHasType sig de)))
                                            LTHTerm
                                            (RPTerm relE)
                                        )
                                    )
                                )

--------------------------------------------------------------------------------
-- Level 1
--------------------------------------------------------------------------------

-- | 'LTyCaseMatch' at Level 1: both sides take the same branch.
fundCaseMatchE1 ::
    foreach (sig :: Sig) (rt :: RoleTable) (sl :: SubList) (rl :: List RTerm) (e :: Expr) (r :: Ty) (m :: Expr) (u :: Expr) (re :: RTerm) (rm :: RTerm) (ru :: RTerm) ->
    RelRes sig rt sl rl e TMatchability re ->
    RelRes1 sig rt sl rl m r rm ->
    RelRes1 sig rt sl rl u r ru ->
    RelRes1 sig rt sl rl (ECaseMatch e r m u) r (RCase re [rm, ru])
fundCaseMatchE1 sig rt sl _ e r m u _ _ _ relE relM relU =
    case actEAtCaseMatch Zero Zero sl e r m u of
        Refl -> case actTyAtMatch Zero Zero sl of
            Refl -> case relE of
                RelMatch (Is flag) sv rst -> case flag of
                    Matchable ->
                        relE1ExpandR
                            sig
                            rt
                            (actTyAt Zero Zero sl r)
                            (starTrans (rStepsCaseScrut rst) (starSingle (RSCase ReadyEnd LHere)))
                            ( case sv of
                                SVBare st -> relE1ExpandS sig rt (actTyAt Zero Zero sl r) (ncsTrans (stepsCaseMatchScrut st) (ncsSingle Refl SCaseMatchM)) relM
                                SVCast _ st -> relE1ExpandS sig rt (actTyAt Zero Zero sl r) (ncsTrans (stepsCaseMatchScrut st) (ncsSingle Refl SCaseMatchCastM)) relM
                            )
                    Unmatchable ->
                        relE1ExpandR
                            sig
                            rt
                            (actTyAt Zero Zero sl r)
                            (starTrans (rStepsCaseScrut rst) (starSingle (RSCase ReadyEnd (LThere LHere))))
                            ( case sv of
                                SVBare st -> relE1ExpandS sig rt (actTyAt Zero Zero sl r) (ncsTrans (stepsCaseMatchScrut st) (ncsSingle Refl SCaseMatchU)) relU
                                SVCast _ st -> relE1ExpandS sig rt (actTyAt Zero Zero sl r) (ncsTrans (stepsCaseMatchScrut st) (ncsSingle Refl SCaseMatchCastU)) relU
                            )

-- | The arms of a literal case at Level 1 with their results, before any substitution.
type LitE1 :: Sig -> RoleTable -> List Entry -> List PrimLit -> List Expr -> Ty -> List RTerm -> Type
data LitE1 sig rt g ks arms t rarms where
    LE1Nil :: LitE1 sig rt g [] [] t []
    LE1Cons :: FundE1 sig rt g arm t rarm -> LitE1 sig rt g ks arms t rarms -> LitE1 sig rt g (l : ks) (arm : arms) t (rarm : rarms)

-- | 'litBranchE' at Level 1.
litBranchE1 ::
    foreach (idx :: Maybe Nat) (ks :: List PrimLit) (arms :: List Expr) (def :: Expr) (rarms :: List RTerm) (rdef :: RTerm) ->
    LitE1 sig rt g ks arms t rarms ->
    FundE1 sig rt g def t rdef ->
    FundE1 sig rt g (branchAt idx arms def) t (branchAt idx rarms rdef)
litBranchE1 Nothing _ _ _ _ _ _ fdef = fdef
litBranchE1 (Just _) [] [] _ [] _ LE1Nil fdef = fdef
litBranchE1 (Just Zero) (_ : _) (_ : _) _ (_ : _) _ (LE1Cons fa _) _ = fa
litBranchE1 (Just (Succ n)) (_ : ks) (_ : arms) def (_ : rarms) rdef (LE1Cons _ rest) fdef = litBranchE1 (Just n) ks arms def rarms rdef rest fdef

-- | 'litCaseBranchE' at Level 1.
litCaseBranchE1 ::
    foreach (sig :: Sig) (rt :: RoleTable) (sl :: SubList) (rl :: List RTerm) (l :: PrimLit) (r :: Ty) (ks :: List PrimLit) (arms :: List Expr) (def :: Expr) (rarms :: List RTerm) (rdef :: RTerm) ->
    RelSub sig rt g sl rl ->
    LitE1 sig rt (ETerm (TPrim (litType l)) : g) ks arms (shiftTy Zero r) rarms ->
    FundE1 sig rt (ETerm (TPrim (litType l)) : g) def (shiftTy Zero r) rdef ->
    RelE1
        sig
        rt
        (actTyAt Zero Zero sl r)
        (substE Zero (termRepl (ELit l)) (branchAt (findLit l ks) (actEsAt Zero (Succ Zero) sl arms) (actEAt Zero (Succ Zero) sl def)))
        (substRTerm Zero (RLit l) (branchAt (findLit l ks) (psubstRs (Succ Zero) rl rarms) (psubstR (Succ Zero) rl rdef)))
litCaseBranchE1 sig rt sl rl l r ks arms def rarms rdef rs lits fdef =
    case actTyAtShift Zero Zero sl r of
        Refl -> case substShiftTy Zero (termRepl (ELit l)) (actTyAt Zero Zero sl r) of
            Refl -> case actEAtBranchAt Zero (Succ Zero) sl (findLit l ks) arms def of
                Refl -> case psubstRBranchAt (Succ Zero) rl (findLit l ks) rarms rdef of
                    Refl -> case psubstRCons Zero (RLit l) rl (branchAt (findLit l ks) rarms rdef) of
                        Refl -> case actTyAtPrim Zero Zero sl (litType l) of
                            Refl -> case primFromTagTag (litType l) of
                                Refl -> case litBranchE1 (findLit l ks) ks arms def rarms rdef lits fdef of
                                    FundE1 fb ->
                                        fb
                                            (SLCons (RANom (CoRefl unitBody)) (ELit l) sl)
                                            (RLit l : rl)
                                            (RSubCons rs (HitTerm (Is (ELit l)) TyLit) LTHTerm (RPTerm (RE1Base LPrimitiveResult (RelPrim (Is l) Refl (SVBare StarRefl) StarRefl))))

-- | 'LTyCaseLit' at Level 1: both sides take the same branch, with the literal bound.
fundCaseLitE1 ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (g :: List Entry) (sl :: SubList) (rl :: List RTerm) (p :: PrimTy) (e :: Expr) (r :: Ty) (ks :: List PrimLit) (arms :: List Expr) (def :: Expr) (re :: RTerm) (rarms :: List RTerm) (rdef :: RTerm) ->
    RelSub sig rt g sl rl ->
    LogicalHasType sig g L0 e (TPrim p) ->
    RelRes sig rt sl rl e (TPrim p) re ->
    LitE1 sig rt (ETerm (TPrim p) : g) ks arms (shiftTy Zero r) rarms ->
    FundE1 sig rt (ETerm (TPrim p) : g) def (shiftTy Zero r) rdef ->
    RelRes1 sig rt sl rl (ECaseLit e r ks arms def) r (RCaseLit re ks rarms rdef)
fundCaseLitE1 sig rt ws g sl rl p e r ks arms def _ rarms rdef rs de relE lits fdef =
    case actEAtCaseLit Zero Zero sl e r ks arms def of
        Refl -> case actTyAtPrim Zero Zero sl p of
            Refl -> case primFromTagTag p of
                Refl -> case relE of
                    RelPrim (Is l) eqL sv rst -> case eqL of
                        Refl ->
                            relE1ExpandR
                                sig
                                rt
                                (actTyAt Zero Zero sl r)
                                (starTrans (rStepsCaseLitScrut rst) (starSingle RSLitCase))
                                ( case sv of
                                    SVBare st ->
                                        relE1ExpandS
                                            sig
                                            rt
                                            (actTyAt Zero Zero sl r)
                                            (ncsTrans (stepsCaseLitScrut st) (ncsSingle Refl SLitCase))
                                            (litCaseBranchE1 sig rt sl rl l r ks arms def rarms rdef rs lits fdef)
                                    SVCast (Is r0) st ->
                                        relE1ExpandS
                                            sig
                                            rt
                                            (actTyAt Zero Zero sl r)
                                            ( ncsTrans
                                                (stepsCaseLitScrut st)
                                                ( ncsSingle
                                                    Refl
                                                    ( SLitCaseCast
                                                        ( case preserveSteps sig [] ws (actEAt Zero Zero sl e) (ECastR (ELit l) r0) (hasTypeSubstList sig [] g sl [] e (relSubToSubOk rs) (logicalToHasType sig de)) st of
                                                            TyCastR TyLit h _ -> h
                                                            TyCastRPrim TyLit h -> h
                                                        )
                                                    )
                                                )
                                            )
                                            (litCaseBranchE1 sig rt sl rl l r ks arms def rarms rdef rs lits fdef)
                                )

-- | 'LTyLet' with a Level 1 body. The bound term can be at either level, as in 'fundLetE'.
fundLetE1 ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (sl :: SubList) (rl :: List RTerm) (mp :: Ty) (a :: Ty) (e :: Expr) (body :: Expr) (r :: Ty) (re :: RTerm) (rb :: RTerm) ->
    RelSub sig rt g sl rl ->
    LogicalHasType sig g lvl e a ->
    FreshTy Zero r ->
    RelRes1 sig rt sl rl e a re ->
    FundE1 sig rt (ETerm a : g) body r rb ->
    RelRes1 sig rt sl rl (ELet mp a e body) (lowerTy r) (RLet re rb)
fundLetE1 sig rt g sl rl mp a e body r re rb rs de fr relE (FundE1 fb) =
    case actEAtLet Zero Zero sl mp a e body of
        Refl -> case actTyAtLower Zero Zero sl r of
            Refl -> case lowerFresh (actTyAt Zero (Succ Zero) sl r) (actTyAtFreshZero Zero Zero sl r fr) of
                Refl -> case substShiftTy Zero (termRepl (actEAt Zero Zero sl e)) (lowerTy (actTyAt Zero (Succ Zero) sl r)) of
                    Refl -> case psubstRCons Zero (psubstR Zero rl re) rl rb of
                        Refl ->
                            relE1ExpandR
                                sig
                                rt
                                (lowerTy (actTyAt Zero (Succ Zero) sl r))
                                (starSingle RSLet)
                                ( relE1ExpandS
                                    sig
                                    rt
                                    (lowerTy (actTyAt Zero (Succ Zero) sl r))
                                    (ncsSingle Refl SLet)
                                    ( fb
                                        (SLCons (RANom (CoRefl unitBody)) (actEAt Zero Zero sl e) sl)
                                        (psubstR Zero rl re : rl)
                                        ( RSubCons
                                            rs
                                            (HitTerm (Is (actEAt Zero Zero sl e)) (hasTypeSubstList sig [] g sl [] e (relSubToSubOk rs) (logicalToHasType sig de)))
                                            LTHTerm
                                            (RPTerm relE)
                                        )
                                    )
                                )
