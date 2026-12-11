{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Takahashi triangle property and confluence for parallel runtime reduction
('ParR') on erased terms ('RTerm').

See Note [Takahashi complete development for ParR].
-}
module DHCore.Dep.EraseThm.CallByNeed.Confluence (
    fieldsReadyB (..),
    nthMaybe (..),
    devR (..),
    devRs (..),
    fieldsReadyBComplete,
    fieldsReadyBSound,
    nthMaybeComplete,
    nthMaybeSound,
    parRsFieldsReady,
    parRApplyOrd,
    parRBranchAt,
    parRValue,
    sameHeadParR,
    sameHeadParRBack,
    LookupParR (..),
    lookupParRs,
    LookupParRBack (..),
    lookupParRsBack,
    parRTriangle,
    parRsTriangle,
    ParRStar,
    ParRJoin,
    parRConfluent,
    parRJoinTrans,
) where

import DHCore.Dep.EraseThm.CallByNeed (
    ParR (..),
    ParRs (..),
    SameHead (..),
    lookupAlt,
    parRShift,
    parRSubst,
    parRTarget,
    parRsTarget,
 )
import DHCore.Dep.EraseThm.CallByNeed.Dev (
    devR (..),
    devRCase (..),
    devRCaseHit (..),
    devRCaseR (..),
    devRCaseRHit (..),
    devRs (..),
    fieldsReadyB (..),
    nthMaybe (..),
 )
import DHCore.Dep.EraseThm.Runtime (RIntSource (..), RTerm (..), intSourceR, shiftRTerm (..))
import DHCore.Dep.EraseThm.Step (RValue (..), rApplyOrd (..))
import DHCore.Dep.Prim (PrimLit (..))
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Sig (Is (..), Lookup (..))
import DHCore.Dep.StrictFields (ErasedSlot (..), FieldsReady (..), LazySlot (..))
import DHCore.Dep.Syntax (SlotTag (..))
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Join, Star, joinTransR, triangleToConfluentR)
import Data.Type.Equality.Dependent (Inspect (..), (:~:) (Refl))
import GHC.List (List)

{- Note [Takahashi complete development for ParR]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Following Takahashi (1995, Information and Computation 118:120-127) and the
pattern of "DHCore.Dep.Par", 'devR' (defined in
"DHCore.Dep.EraseThm.CallByNeed.Dev") contracts every redex already present
in an 'RTerm' in one pass while keeping the original head test separate from
the developed children.

Because 'PRCaseRed' and 'PRCaseRRed' require both 'FieldsReady RLit ord es'
and 'Lookup alts i alt', 'devRCase' and 'devRCaseR' test 'fieldsReadyB ord es'
on the source constructor fields and look up the branch in @devRs alts@ via
'nthMaybe'. This keeps 'devR' and 'devRs' structurally recursive on 'RTerm'
and 'List RTerm', and keeps 'parRTriangle' and 'parRsTriangle' structurally
recursive on 'ParR' and 'ParRs' without calling 'parRTriangle' on an extracted
list element.
-}

-- | Every 'FieldsReady' proof validates 'fieldsReadyB'.
fieldsReadyBComplete ::
    foreach (ord :: List SlotTag) (es :: List RTerm) ->
    FieldsReady RLit ord es ->
    fieldsReadyB ord es :~: True
fieldsReadyBComplete [] _ ReadyEnd = Refl
fieldsReadyBComplete (_ : ord) es (ReadyErased EraseTy rest) = fieldsReadyBComplete ord es rest
fieldsReadyBComplete (_ : ord) es (ReadyErased EraseTyK rest) = fieldsReadyBComplete ord es rest
fieldsReadyBComplete (_ : ord) es (ReadyErased EraseTyArr rest) = fieldsReadyBComplete ord es rest
fieldsReadyBComplete (_ : ord) es (ReadyErased EraseCo rest) = fieldsReadyBComplete ord es rest
fieldsReadyBComplete (_ : ord) (_ : es) (ReadyLazy LazyTm rest) = fieldsReadyBComplete ord es rest
fieldsReadyBComplete (_ : ord) (RLit _ : es) (ReadyPrim rest) = fieldsReadyBComplete ord es rest

-- | A @True@ result from 'fieldsReadyB' yields a 'FieldsReady' proof.
fieldsReadyBSound ::
    foreach (ord :: List SlotTag) (es :: List RTerm) ->
    fieldsReadyB ord es :~: True ->
    FieldsReady RLit ord es
fieldsReadyBSound [] _ Refl = ReadyEnd
fieldsReadyBSound (TagTy : ord) es eq = ReadyErased EraseTy (fieldsReadyBSound ord es eq)
fieldsReadyBSound (TagTyK : ord) es eq = ReadyErased EraseTyK (fieldsReadyBSound ord es eq)
fieldsReadyBSound (TagTyArr : ord) es eq = ReadyErased EraseTyArr (fieldsReadyBSound ord es eq)
fieldsReadyBSound (TagCo : ord) es eq = ReadyErased EraseCo (fieldsReadyBSound ord es eq)
fieldsReadyBSound (TagTm : _) [] eq = case eq of {}
fieldsReadyBSound (TagTm : ord) (_ : es) eq = ReadyLazy LazyTm (fieldsReadyBSound ord es eq)
fieldsReadyBSound (TagPrim : _) [] eq = case eq of {}
fieldsReadyBSound (TagPrim : ord) (x : es) eq = case x of
    RLit _ -> ReadyPrim (fieldsReadyBSound ord es eq)
    RVar _ -> case eq of {}
    RLam _ -> case eq of {}
    RApp _ _ -> case eq of {}
    RBox _ -> case eq of {}
    RUnbox _ -> case eq of {}
    RCoLam _ -> case eq of {}
    RCoApp _ -> case eq of {}
    RCon _ _ _ _ -> case eq of {}
    RCase _ _ -> case eq of {}
    RCaseR _ _ -> case eq of {}
    RLet _ _ -> case eq of {}
    RFix _ -> case eq of {}
    RIntAdd _ _ _ -> case eq of {}
    RCaseLit _ _ _ _ -> case eq of {}
    RAbsurd -> case eq of {}

-- | A 'Lookup' proof validates 'nthMaybe'.
nthMaybeComplete ::
    foreach (xs :: List RTerm) (i :: Nat) ->
    Lookup xs i x ->
    nthMaybe xs i :~: Just x
nthMaybeComplete (_ : _) Zero LHere = Refl
nthMaybeComplete (_ : xs) (Succ i) (LThere hit) = nthMaybeComplete xs i hit

-- | A @Just@ result from 'nthMaybe' yields a 'Lookup' proof.
nthMaybeSound ::
    foreach (xs :: List RTerm) (i :: Nat) ->
    nthMaybe xs i :~: Just x ->
    Lookup xs i x
nthMaybeSound [] _ eq = case eq of {}
nthMaybeSound (_ : _) Zero Refl = LHere
nthMaybeSound (_ : xs) (Succ i) eq = LThere (nthMaybeSound xs i eq)

-- | Developing a list preserves 'Lookup'.
lookupDevRs :: foreach (xs :: List RTerm) -> Lookup xs i x -> Lookup (devRs xs) i (devR x)
lookupDevRs (_ : _) LHere = LHere
lookupDevRs (_ : xs) (LThere hit) = LThere (lookupDevRs xs hit)

-- | Developing a list commutes with 'branchAt'.
devRBranchAt ::
    foreach (m :: Maybe Nat) (arms :: List RTerm) (def :: RTerm) ->
    branchAt m (devRs arms) (devR def) :~: devR (branchAt m arms def)
devRBranchAt Nothing _ _ = Refl
devRBranchAt (Just _) [] _ = Refl
devRBranchAt (Just Zero) (_ : _) _ = Refl
devRBranchAt (Just (Succ k)) (_ : arms) def = devRBranchAt (Just k) arms def

-- | Parallel reduction preserves ready strict constructor fields.
parRsFieldsReady ::
    foreach (ord :: List SlotTag) (es :: List RTerm) (es' :: List RTerm) ->
    FieldsReady RLit ord es ->
    ParRs es es' ->
    FieldsReady RLit ord es'
parRsFieldsReady [] _ _ ReadyEnd _ = ReadyEnd
parRsFieldsReady (_ : ord) es es' (ReadyErased t rest) pes =
    ReadyErased t (parRsFieldsReady ord es es' rest pes)
parRsFieldsReady (_ : ord) (_ : es) (_ : es') (ReadyLazy t rest) (PRsCons _ pes) =
    ReadyLazy t (parRsFieldsReady ord es es' rest pes)
parRsFieldsReady (_ : ord) (RLit _ : es) (_ : es') (ReadyPrim rest) (PRsCons PRLit pes) =
    ReadyPrim (parRsFieldsReady ord es es' rest pes)

-- | Parallel reduction preserves 'rApplyOrd'.
parRApplyOrd ::
    foreach (ord :: List SlotTag) (alt1 :: RTerm) (alt2 :: RTerm) (es1 :: List RTerm) (es2 :: List RTerm) ->
    ParR alt1 alt2 ->
    ParRs es1 es2 ->
    ParR (rApplyOrd ord alt1 es1) (rApplyOrd ord alt2 es2)
parRApplyOrd [] _ _ _ _ palt _ = palt
parRApplyOrd (TagTy : ord) alt1 alt2 es1 es2 palt pes =
    parRApplyOrd ord (RUnbox alt1) (RUnbox alt2) es1 es2 (PRUnbox palt) pes
parRApplyOrd (TagTyK : ord) alt1 alt2 es1 es2 palt pes =
    parRApplyOrd ord (RUnbox alt1) (RUnbox alt2) es1 es2 (PRUnbox palt) pes
parRApplyOrd (TagTyArr : ord) alt1 alt2 es1 es2 palt pes =
    parRApplyOrd ord (RUnbox alt1) (RUnbox alt2) es1 es2 (PRUnbox palt) pes
parRApplyOrd (TagCo : ord) alt1 alt2 es1 es2 palt pes =
    parRApplyOrd ord (RCoApp alt1) (RCoApp alt2) es1 es2 (PRCoApp palt) pes
parRApplyOrd (TagPrim : _) _ _ [] [] palt PRsNil = palt
parRApplyOrd (TagPrim : ord) alt1 alt2 (x1 : xs1) (x2 : xs2) palt (PRsCons px pxs) =
    parRApplyOrd
        ord
        (RApp alt1 (RLam (shiftRTerm Zero x1)))
        (RApp alt2 (RLam (shiftRTerm Zero x2)))
        xs1
        xs2
        (PRApp palt (PRLam (parRShift Zero x1 x2 px)))
        pxs
parRApplyOrd (TagTm : _) _ _ [] [] palt PRsNil = palt
parRApplyOrd (TagTm : ord) alt1 alt2 (x1 : xs1) (x2 : xs2) palt (PRsCons px pxs) =
    parRApplyOrd ord (RApp alt1 x1) (RApp alt2 x2) xs1 xs2 (PRApp palt px) pxs

-- | Parallel reduction commutes with 'branchAt'.
parRBranchAt ::
    foreach (m :: Maybe Nat) (arms1 :: List RTerm) (arms2 :: List RTerm) (def1 :: RTerm) (def2 :: RTerm) ->
    ParRs arms1 arms2 ->
    ParR def1 def2 ->
    ParR (branchAt m arms1 def1) (branchAt m arms2 def2)
parRBranchAt Nothing _ _ _ _ _ pdef = pdef
parRBranchAt (Just _) [] [] _ _ PRsNil pdef = pdef
parRBranchAt (Just Zero) (_ : _) (_ : _) _ _ (PRsCons pa _) _ = pa
parRBranchAt (Just (Succ k)) (_ : arms1) (_ : arms2) def1 def2 (PRsCons _ pas) pdef =
    parRBranchAt (Just k) arms1 arms2 def1 def2 pas pdef

-- | Parallel reduction preserves runtime values.
parRValue :: foreach (v :: RTerm) (v' :: RTerm) -> RValue v -> ParR v v' -> RValue v'
parRValue (RLam _) (RLam _) RVLam (PRLam _) = RVLam
parRValue (RBox _) (RBox _) RVBox (PRBox _) = RVBox
parRValue (RCoLam _) (RCoLam _) RVCoLam (PRCoLam _) = RVCoLam
parRValue (RLit _) (RLit _) RVLit PRLit = RVLit
parRValue (RCon _ _ ord es) (RCon _ _ _ es') (RVCon ready) (PRCon pes) =
    RVCon (parRsFieldsReady ord es es' ready pes)

-- | Forward transport of 'SameHead' along 'ParR'.
sameHeadParR :: SameHead a v1 -> ParR v1 v2 -> SameHead a v2
sameHeadParR SHLam (PRLam _) = SHLam
sameHeadParR SHBox (PRBox _) = SHBox
sameHeadParR SHCoLam (PRCoLam _) = SHCoLam
sameHeadParR SHLit PRLit = SHLit
sameHeadParR SHCon (PRCon _) = SHCon
sameHeadParR (SHLet sh) p = SHLet (sameHeadParR sh p)

-- | Backward transport of 'SameHead' along 'ParR' from a runtime value.
sameHeadParRBack :: RValue v1 -> ParR v1 v2 -> SameHead a v2 -> SameHead a v1
sameHeadParRBack RVLam (PRLam _) SHLam = SHLam
sameHeadParRBack RVBox (PRBox _) SHBox = SHBox
sameHeadParRBack RVCoLam (PRCoLam _) SHCoLam = SHCoLam
sameHeadParRBack RVLit PRLit SHLit = SHLit
sameHeadParRBack (RVCon _) (PRCon _) SHCon = SHCon
sameHeadParRBack rv p (SHLet sh) = SHLet (sameHeadParRBack rv p sh)

-- | Forward lookup witness across 'ParRs'.
data LookupParR (ys :: List RTerm) (i :: Nat) (x :: RTerm) where
    LookupParR :: Is y -> Lookup ys i y -> ParR x y -> LookupParR ys i x

-- | Transport a 'Lookup' forward through 'ParRs'.
lookupParRs ::
    foreach (xs :: List RTerm) (ys :: List RTerm) ->
    ParRs xs ys ->
    Lookup xs i x ->
    LookupParR ys i x
lookupParRs (_ : _) (y : _) (PRsCons p _) LHere = LookupParR (Is y) LHere p
lookupParRs (_ : xs) (_ : ys) (PRsCons _ ps) (LThere hit) = case lookupParRs xs ys ps hit of
    LookupParR y hit' p -> LookupParR y (LThere hit') p

-- | Backward lookup witness across 'ParRs'.
data LookupParRBack (xs :: List RTerm) (i :: Nat) (y :: RTerm) where
    LookupParRBack :: Is x -> Lookup xs i x -> ParR x y -> LookupParRBack xs i y

-- | Transport a 'Lookup' backward through 'ParRs'.
lookupParRsBack ::
    foreach (xs :: List RTerm) (ys :: List RTerm) ->
    ParRs xs ys ->
    Lookup ys i y ->
    LookupParRBack xs i y
lookupParRsBack (x : _) (_ : _) (PRsCons p _) LHere = LookupParRBack (Is x) LHere p
lookupParRsBack (_ : xs) (_ : ys) (PRsCons _ ps) (LThere hit) = case lookupParRsBack xs ys ps hit of
    LookupParRBack x hit' p -> LookupParRBack x (LThere hit') p

-- | Takahashi triangle property for 'ParR'.
parRTriangle :: foreach (a :: RTerm) -> ParR a b -> ParR b (devR a)
parRTriangle (RVar _) PRVar = PRVar
parRTriangle (RLam b) (PRLam p) = PRLam (parRTriangle b p)
parRTriangle (RApp f a) p = triangleApp f a p
parRTriangle (RBox b) (PRBox p) = PRBox (parRTriangle b p)
parRTriangle (RUnbox e) p = triangleUnbox e p
parRTriangle (RCoLam b) (PRCoLam p) = PRCoLam (parRTriangle b p)
parRTriangle (RCoApp e) p = triangleCoApp e p
parRTriangle (RCon _ _ _ es) (PRCon pes) = PRCon (parRsTriangle es pes)
parRTriangle (RCase e alts) p = triangleCase e alts p
parRTriangle (RCaseR e alts) p = triangleCaseR e alts p
parRTriangle (RLet e b) (PRLet pe pb) = PRLetRed (parRTriangle e pe) (parRTriangle b pb)
parRTriangle (RLet e b) (PRLetRed pe pb) = case parRTarget e pe of
    Is e' -> case parRTarget b pb of
        Is b' -> parRSubst Zero e' (devR e) b' (devR b) (parRTriangle e pe) (parRTriangle b pb)
parRTriangle (RFix e) (PRFix pe) = PRFixRed (parRTriangle e pe)
parRTriangle (RFix e) (PRFixRed pe) = case parRTarget e pe of
    Is e' -> parRSubst Zero (RFix e') (RFix (devR e)) e' (devR e) (PRFix (parRTriangle e pe)) (parRTriangle e pe)
parRTriangle (RIntAdd _ a b) (PRIntAdd pa pb) = case intSourceR a of
    RSourceOther Refl -> PRIntAdd (parRTriangle a pa) (parRTriangle b pb)
    RSourceInt -> case intSourceR b of
        RSourceOther Refl -> PRIntAdd (parRTriangle a pa) (parRTriangle b pb)
        RSourceInt -> case pa of PRLit -> case pb of PRLit -> PRIntAddValues
parRTriangle (RIntAdd _ (RLit (LInt _)) (RLit (LInt _))) PRIntAddValues = PRLit
parRTriangle (RCaseLit e keys arms def) p = triangleCaseLit e keys arms def p
parRTriangle (RLit _) PRLit = PRLit
parRTriangle RAbsurd PRAbsurd = PRAbsurd

-- | Triangle property for 'ParR' at an application (one equation per head; see repros/DepMatchApp.hs).
triangleApp :: foreach (f :: RTerm) (a :: RTerm) -> ParR (RApp f a) b -> ParR b (devR (RApp f a))
triangleApp (RLam b) a (PRApp (PRLam pb) pa) = PRBeta (parRTriangle b pb) (parRTriangle a pa)
triangleApp (RLam b) a (PRBeta pb pa) = case parRTarget b pb of
    Is b' -> case parRTarget a pa of
        Is a' -> parRSubst Zero a' (devR a) b' (devR b) (parRTriangle a pa) (parRTriangle b pb)
triangleApp (RVar x) a (PRApp pf pa) = PRApp (parRTriangle (RVar x) pf) (parRTriangle a pa)
triangleApp (RApp g h) a (PRApp pf pa) = PRApp (parRTriangle (RApp g h) pf) (parRTriangle a pa)
triangleApp (RBox b) a (PRApp pf pa) = PRApp (parRTriangle (RBox b) pf) (parRTriangle a pa)
triangleApp (RUnbox e) a (PRApp pf pa) = PRApp (parRTriangle (RUnbox e) pf) (parRTriangle a pa)
triangleApp (RCoLam b) a (PRApp pf pa) = PRApp (parRTriangle (RCoLam b) pf) (parRTriangle a pa)
triangleApp (RCoApp e) a (PRApp pf pa) = PRApp (parRTriangle (RCoApp e) pf) (parRTriangle a pa)
triangleApp (RCon d i ord es) a (PRApp pf pa) = PRApp (parRTriangle (RCon d i ord es) pf) (parRTriangle a pa)
triangleApp (RCase s as) a (PRApp pf pa) = PRApp (parRTriangle (RCase s as) pf) (parRTriangle a pa)
triangleApp (RCaseR s as) a (PRApp pf pa) = PRApp (parRTriangle (RCaseR s as) pf) (parRTriangle a pa)
triangleApp (RLet e b) a (PRApp pf pa) = PRApp (parRTriangle (RLet e b) pf) (parRTriangle a pa)
triangleApp (RFix e) a (PRApp pf pa) = PRApp (parRTriangle (RFix e) pf) (parRTriangle a pa)
triangleApp (RIntAdd w l r) a (PRApp pf pa) = PRApp (parRTriangle (RIntAdd w l r) pf) (parRTriangle a pa)
triangleApp (RCaseLit s ks as df) a (PRApp pf pa) = PRApp (parRTriangle (RCaseLit s ks as df) pf) (parRTriangle a pa)
triangleApp (RLit l) a (PRApp pf pa) = PRApp (parRTriangle (RLit l) pf) (parRTriangle a pa)
triangleApp RAbsurd a (PRApp pf pa) = PRApp (parRTriangle RAbsurd pf) (parRTriangle a pa)

-- | Triangle property for 'ParR' at an unbox.
triangleUnbox :: foreach (e :: RTerm) -> ParR (RUnbox e) b -> ParR b (devR (RUnbox e))
triangleUnbox (RBox b) (PRUnbox (PRBox pb)) = PRUnboxRed (parRTriangle b pb)
triangleUnbox (RBox b) (PRUnboxRed pb) = case parRTarget b pb of
    Is b' -> parRSubst Zero RAbsurd RAbsurd b' (devR b) PRAbsurd (parRTriangle b pb)
triangleUnbox (RVar x) (PRUnbox pe) = PRUnbox (parRTriangle (RVar x) pe)
triangleUnbox (RLam b) (PRUnbox pe) = PRUnbox (parRTriangle (RLam b) pe)
triangleUnbox (RApp f a) (PRUnbox pe) = PRUnbox (parRTriangle (RApp f a) pe)
triangleUnbox (RUnbox e) (PRUnbox pe) = PRUnbox (parRTriangle (RUnbox e) pe)
triangleUnbox (RCoLam b) (PRUnbox pe) = PRUnbox (parRTriangle (RCoLam b) pe)
triangleUnbox (RCoApp e) (PRUnbox pe) = PRUnbox (parRTriangle (RCoApp e) pe)
triangleUnbox (RCon d i ord es) (PRUnbox pe) = PRUnbox (parRTriangle (RCon d i ord es) pe)
triangleUnbox (RCase s as) (PRUnbox pe) = PRUnbox (parRTriangle (RCase s as) pe)
triangleUnbox (RCaseR s as) (PRUnbox pe) = PRUnbox (parRTriangle (RCaseR s as) pe)
triangleUnbox (RLet e b) (PRUnbox pe) = PRUnbox (parRTriangle (RLet e b) pe)
triangleUnbox (RFix e) (PRUnbox pe) = PRUnbox (parRTriangle (RFix e) pe)
triangleUnbox (RIntAdd w l r) (PRUnbox pe) = PRUnbox (parRTriangle (RIntAdd w l r) pe)
triangleUnbox (RCaseLit s ks as df) (PRUnbox pe) = PRUnbox (parRTriangle (RCaseLit s ks as df) pe)
triangleUnbox (RLit l) (PRUnbox pe) = PRUnbox (parRTriangle (RLit l) pe)
triangleUnbox RAbsurd (PRUnbox pe) = PRUnbox (parRTriangle RAbsurd pe)

-- | Triangle property for 'ParR' at a coercion application.
triangleCoApp :: foreach (e :: RTerm) -> ParR (RCoApp e) b -> ParR b (devR (RCoApp e))
triangleCoApp (RCoLam b) (PRCoApp (PRCoLam pb)) = PRCoBeta (parRTriangle b pb)
triangleCoApp (RCoLam b) (PRCoBeta pb) = case parRTarget b pb of
    Is b' -> parRSubst Zero RAbsurd RAbsurd b' (devR b) PRAbsurd (parRTriangle b pb)
triangleCoApp (RVar x) (PRCoApp pe) = PRCoApp (parRTriangle (RVar x) pe)
triangleCoApp (RLam b) (PRCoApp pe) = PRCoApp (parRTriangle (RLam b) pe)
triangleCoApp (RApp f a) (PRCoApp pe) = PRCoApp (parRTriangle (RApp f a) pe)
triangleCoApp (RBox b) (PRCoApp pe) = PRCoApp (parRTriangle (RBox b) pe)
triangleCoApp (RUnbox e) (PRCoApp pe) = PRCoApp (parRTriangle (RUnbox e) pe)
triangleCoApp (RCoApp e) (PRCoApp pe) = PRCoApp (parRTriangle (RCoApp e) pe)
triangleCoApp (RCon d i ord es) (PRCoApp pe) = PRCoApp (parRTriangle (RCon d i ord es) pe)
triangleCoApp (RCase s as) (PRCoApp pe) = PRCoApp (parRTriangle (RCase s as) pe)
triangleCoApp (RCaseR s as) (PRCoApp pe) = PRCoApp (parRTriangle (RCaseR s as) pe)
triangleCoApp (RLet e b) (PRCoApp pe) = PRCoApp (parRTriangle (RLet e b) pe)
triangleCoApp (RFix e) (PRCoApp pe) = PRCoApp (parRTriangle (RFix e) pe)
triangleCoApp (RIntAdd w l r) (PRCoApp pe) = PRCoApp (parRTriangle (RIntAdd w l r) pe)
triangleCoApp (RCaseLit s ks as df) (PRCoApp pe) = PRCoApp (parRTriangle (RCaseLit s ks as df) pe)
triangleCoApp (RLit l) (PRCoApp pe) = PRCoApp (parRTriangle (RLit l) pe)
triangleCoApp RAbsurd (PRCoApp pe) = PRCoApp (parRTriangle RAbsurd pe)

-- | Triangle property for 'ParR' at an ordinary case.
triangleCase :: foreach (e :: RTerm) (alts :: List RTerm) -> ParR (RCase e alts) b -> ParR b (devR (RCase e alts))
triangleCase (RCon d i ord es) alts (PRCaseRed ready pes hit palt) =
    case fieldsReadyBComplete ord es ready of
        Refl -> case lookupAlt alts hit of
            Is alt -> case nthMaybeComplete (devRs alts) i (lookupDevRs alts hit) of
                Refl -> case parRsTarget es pes of
                    Is es' -> case parRTarget alt palt of
                        Is alt' ->
                            parRApplyOrd
                                ord
                                alt'
                                (devR alt)
                                es'
                                (devRs es)
                                (parRTriangle alt palt)
                                (parRsTriangle es pes)
triangleCase (RCon d i ord es) alts (PRCase (PRCon pes) palts) =
    case parRsTarget es pes of
        Is es' -> case parRsTarget alts palts of
            Is alts' ->
                let pesTri = parRsTriangle es pes
                    paltsTri = parRsTriangle alts palts
                 in goReady d i ord es es' alts alts' pes pesTri paltsTri (fieldsReadyB ord es) Refl
  where
    goReady ::
        foreach (d0 :: Nat) (i0 :: Nat) (ord0 :: List SlotTag) (es0 :: List RTerm) (es1 :: List RTerm) (alts0 :: List RTerm) (alts1 :: List RTerm) ->
        ParRs es0 es1 ->
        ParRs es1 (devRs es0) ->
        ParRs alts1 (devRs alts0) ->
        foreach (rb :: Bool) ->
        fieldsReadyB ord0 es0 :~: rb ->
        ParR (RCase (RCon d0 i0 ord0 es1) alts1) (devRCase rb (RCon d0 i0 ord0 (devRs es0)) (devRs alts0))
    goReady _ _ _ _ _ _ _ _ pesTri paltsTri False _ = PRCase (PRCon pesTri) paltsTri
    goReady d0 i0 ord0 es0 es1 alts0 alts1 pes pesTri paltsTri True eqReady =
        let ready1 = parRsFieldsReady ord0 es0 es1 (fieldsReadyBSound ord0 es0 eqReady) pes
         in goNth d0 i0 ord0 es0 es1 alts0 alts1 ready1 pesTri paltsTri (nthMaybe (devRs alts0) i0) Refl

    goNth ::
        foreach (d0 :: Nat) (i0 :: Nat) (ord0 :: List SlotTag) (es0 :: List RTerm) (es1 :: List RTerm) (alts0 :: List RTerm) (alts1 :: List RTerm) ->
        FieldsReady RLit ord0 es1 ->
        ParRs es1 (devRs es0) ->
        ParRs alts1 (devRs alts0) ->
        foreach (m :: Maybe RTerm) ->
        nthMaybe (devRs alts0) i0 :~: m ->
        ParR (RCase (RCon d0 i0 ord0 es1) alts1) (devRCaseHit m d0 i0 ord0 (devRs es0) (devRs alts0))
    goNth _ _ _ _ _ _ _ _ pesTri paltsTri Nothing _ = PRCase (PRCon pesTri) paltsTri
    goNth _ i0 _ _ _ alts0 alts1 ready1 pesTri paltsTri (Just _) eqNth =
        case lookupParRsBack alts1 (devRs alts0) paltsTri (nthMaybeSound (devRs alts0) i0 eqNth) of
            LookupParRBack _ hit1 paltTri -> PRCaseRed ready1 pesTri hit1 paltTri
triangleCase (RVar x) alts (PRCase pe palts) = PRCase (parRTriangle (RVar x) pe) (parRsTriangle alts palts)
triangleCase (RLam b) alts (PRCase pe palts) = PRCase (parRTriangle (RLam b) pe) (parRsTriangle alts palts)
triangleCase (RApp f a) alts (PRCase pe palts) = PRCase (parRTriangle (RApp f a) pe) (parRsTriangle alts palts)
triangleCase (RBox b) alts (PRCase pe palts) = PRCase (parRTriangle (RBox b) pe) (parRsTriangle alts palts)
triangleCase (RUnbox e) alts (PRCase pe palts) = PRCase (parRTriangle (RUnbox e) pe) (parRsTriangle alts palts)
triangleCase (RCoLam b) alts (PRCase pe palts) = PRCase (parRTriangle (RCoLam b) pe) (parRsTriangle alts palts)
triangleCase (RCoApp e) alts (PRCase pe palts) = PRCase (parRTriangle (RCoApp e) pe) (parRsTriangle alts palts)
triangleCase (RCase s as) alts (PRCase pe palts) = PRCase (parRTriangle (RCase s as) pe) (parRsTriangle alts palts)
triangleCase (RCaseR s as) alts (PRCase pe palts) = PRCase (parRTriangle (RCaseR s as) pe) (parRsTriangle alts palts)
triangleCase (RLet e b) alts (PRCase pe palts) = PRCase (parRTriangle (RLet e b) pe) (parRsTriangle alts palts)
triangleCase (RFix e) alts (PRCase pe palts) = PRCase (parRTriangle (RFix e) pe) (parRsTriangle alts palts)
triangleCase (RIntAdd w l r) alts (PRCase pe palts) = PRCase (parRTriangle (RIntAdd w l r) pe) (parRsTriangle alts palts)
triangleCase (RCaseLit s ks as df) alts (PRCase pe palts) = PRCase (parRTriangle (RCaseLit s ks as df) pe) (parRsTriangle alts palts)
triangleCase (RLit l) alts (PRCase pe palts) = PRCase (parRTriangle (RLit l) pe) (parRsTriangle alts palts)
triangleCase RAbsurd alts (PRCase pe palts) = PRCase (parRTriangle RAbsurd pe) (parRsTriangle alts palts)

-- | Triangle property for 'ParR' at a retained case.
triangleCaseR :: foreach (e :: RTerm) (alts :: List RTerm) -> ParR (RCaseR e alts) b -> ParR b (devR (RCaseR e alts))
triangleCaseR (RCon d i ord es) alts (PRCaseRRed ready pes hit palt) =
    case fieldsReadyBComplete ord es ready of
        Refl -> case lookupAlt alts hit of
            Is alt -> case nthMaybeComplete (devRs alts) i (lookupDevRs alts hit) of
                Refl -> case parRsTarget es pes of
                    Is es' -> case parRTarget alt palt of
                        Is alt' ->
                            PRCoApp
                                ( parRApplyOrd
                                    ord
                                    alt'
                                    (devR alt)
                                    es'
                                    (devRs es)
                                    (parRTriangle alt palt)
                                    (parRsTriangle es pes)
                                )
triangleCaseR (RCon d i ord es) alts (PRCaseR (PRCon pes) palts) =
    case parRsTarget es pes of
        Is es' -> case parRsTarget alts palts of
            Is alts' ->
                let pesTri = parRsTriangle es pes
                    paltsTri = parRsTriangle alts palts
                 in goReady d i ord es es' alts alts' pes pesTri paltsTri (fieldsReadyB ord es) Refl
  where
    goReady ::
        foreach (d0 :: Nat) (i0 :: Nat) (ord0 :: List SlotTag) (es0 :: List RTerm) (es1 :: List RTerm) (alts0 :: List RTerm) (alts1 :: List RTerm) ->
        ParRs es0 es1 ->
        ParRs es1 (devRs es0) ->
        ParRs alts1 (devRs alts0) ->
        foreach (rb :: Bool) ->
        fieldsReadyB ord0 es0 :~: rb ->
        ParR (RCaseR (RCon d0 i0 ord0 es1) alts1) (devRCaseR rb (RCon d0 i0 ord0 (devRs es0)) (devRs alts0))
    goReady _ _ _ _ _ _ _ _ pesTri paltsTri False _ = PRCaseR (PRCon pesTri) paltsTri
    goReady d0 i0 ord0 es0 es1 alts0 alts1 pes pesTri paltsTri True eqReady =
        let ready1 = parRsFieldsReady ord0 es0 es1 (fieldsReadyBSound ord0 es0 eqReady) pes
         in goNth d0 i0 ord0 es0 es1 alts0 alts1 ready1 pesTri paltsTri (nthMaybe (devRs alts0) i0) Refl

    goNth ::
        foreach (d0 :: Nat) (i0 :: Nat) (ord0 :: List SlotTag) (es0 :: List RTerm) (es1 :: List RTerm) (alts0 :: List RTerm) (alts1 :: List RTerm) ->
        FieldsReady RLit ord0 es1 ->
        ParRs es1 (devRs es0) ->
        ParRs alts1 (devRs alts0) ->
        foreach (m :: Maybe RTerm) ->
        nthMaybe (devRs alts0) i0 :~: m ->
        ParR (RCaseR (RCon d0 i0 ord0 es1) alts1) (devRCaseRHit m d0 i0 ord0 (devRs es0) (devRs alts0))
    goNth _ _ _ _ _ _ _ _ pesTri paltsTri Nothing _ = PRCaseR (PRCon pesTri) paltsTri
    goNth _ i0 _ _ _ alts0 alts1 ready1 pesTri paltsTri (Just _) eqNth =
        case lookupParRsBack alts1 (devRs alts0) paltsTri (nthMaybeSound (devRs alts0) i0 eqNth) of
            LookupParRBack _ hit1 paltTri -> PRCaseRRed ready1 pesTri hit1 paltTri
triangleCaseR (RVar x) alts (PRCaseR pe palts) = PRCaseR (parRTriangle (RVar x) pe) (parRsTriangle alts palts)
triangleCaseR (RLam b) alts (PRCaseR pe palts) = PRCaseR (parRTriangle (RLam b) pe) (parRsTriangle alts palts)
triangleCaseR (RApp f a) alts (PRCaseR pe palts) = PRCaseR (parRTriangle (RApp f a) pe) (parRsTriangle alts palts)
triangleCaseR (RBox b) alts (PRCaseR pe palts) = PRCaseR (parRTriangle (RBox b) pe) (parRsTriangle alts palts)
triangleCaseR (RUnbox e) alts (PRCaseR pe palts) = PRCaseR (parRTriangle (RUnbox e) pe) (parRsTriangle alts palts)
triangleCaseR (RCoLam b) alts (PRCaseR pe palts) = PRCaseR (parRTriangle (RCoLam b) pe) (parRsTriangle alts palts)
triangleCaseR (RCoApp e) alts (PRCaseR pe palts) = PRCaseR (parRTriangle (RCoApp e) pe) (parRsTriangle alts palts)
triangleCaseR (RCase s as) alts (PRCaseR pe palts) = PRCaseR (parRTriangle (RCase s as) pe) (parRsTriangle alts palts)
triangleCaseR (RCaseR s as) alts (PRCaseR pe palts) = PRCaseR (parRTriangle (RCaseR s as) pe) (parRsTriangle alts palts)
triangleCaseR (RLet e b) alts (PRCaseR pe palts) = PRCaseR (parRTriangle (RLet e b) pe) (parRsTriangle alts palts)
triangleCaseR (RFix e) alts (PRCaseR pe palts) = PRCaseR (parRTriangle (RFix e) pe) (parRsTriangle alts palts)
triangleCaseR (RIntAdd w l r) alts (PRCaseR pe palts) = PRCaseR (parRTriangle (RIntAdd w l r) pe) (parRsTriangle alts palts)
triangleCaseR (RCaseLit s ks as df) alts (PRCaseR pe palts) = PRCaseR (parRTriangle (RCaseLit s ks as df) pe) (parRsTriangle alts palts)
triangleCaseR (RLit l) alts (PRCaseR pe palts) = PRCaseR (parRTriangle (RLit l) pe) (parRsTriangle alts palts)
triangleCaseR RAbsurd alts (PRCaseR pe palts) = PRCaseR (parRTriangle RAbsurd pe) (parRsTriangle alts palts)

-- | Triangle property for 'ParR' at a literal case.
triangleCaseLit ::
    foreach (e :: RTerm) (keys :: List PrimLit) (arms :: List RTerm) (def :: RTerm) ->
    ParR (RCaseLit e keys arms def) b ->
    ParR b (devR (RCaseLit e keys arms def))
triangleCaseLit (RLit l) keys arms def (PRCaseLit PRLit parms pdef) =
    case parRsTarget arms parms of
        Is arms' -> case parRTarget def pdef of
            Is def' ->
                PRCaseLitRed
                    ( parRBranchAt
                        (findLit l keys)
                        arms'
                        (devRs arms)
                        def'
                        (devR def)
                        (parRsTriangle arms parms)
                        (parRTriangle def pdef)
                    )
triangleCaseLit (RLit l) keys arms def (PRCaseLitRed parm) =
    case parRTarget (branchAt (findLit l keys) arms def) parm of
        Is arm' -> case devRBranchAt (findLit l keys) arms def of
            Refl ->
                parRSubst
                    Zero
                    (RLit l)
                    (RLit l)
                    arm'
                    (devR (branchAt (findLit l keys) arms def))
                    PRLit
                    (parRTriangle (branchAt (findLit l keys) arms def) parm)
triangleCaseLit (RVar x) _ arms def (PRCaseLit pe parms pdef) =
    PRCaseLit (parRTriangle (RVar x) pe) (parRsTriangle arms parms) (parRTriangle def pdef)
triangleCaseLit (RLam b) _ arms def (PRCaseLit pe parms pdef) =
    PRCaseLit (parRTriangle (RLam b) pe) (parRsTriangle arms parms) (parRTriangle def pdef)
triangleCaseLit (RApp f a) _ arms def (PRCaseLit pe parms pdef) =
    PRCaseLit (parRTriangle (RApp f a) pe) (parRsTriangle arms parms) (parRTriangle def pdef)
triangleCaseLit (RBox b) _ arms def (PRCaseLit pe parms pdef) =
    PRCaseLit (parRTriangle (RBox b) pe) (parRsTriangle arms parms) (parRTriangle def pdef)
triangleCaseLit (RUnbox e) _ arms def (PRCaseLit pe parms pdef) =
    PRCaseLit (parRTriangle (RUnbox e) pe) (parRsTriangle arms parms) (parRTriangle def pdef)
triangleCaseLit (RCoLam b) _ arms def (PRCaseLit pe parms pdef) =
    PRCaseLit (parRTriangle (RCoLam b) pe) (parRsTriangle arms parms) (parRTriangle def pdef)
triangleCaseLit (RCoApp e) _ arms def (PRCaseLit pe parms pdef) =
    PRCaseLit (parRTriangle (RCoApp e) pe) (parRsTriangle arms parms) (parRTriangle def pdef)
triangleCaseLit (RCon d i ord es) _ arms def (PRCaseLit pe parms pdef) =
    PRCaseLit (parRTriangle (RCon d i ord es) pe) (parRsTriangle arms parms) (parRTriangle def pdef)
triangleCaseLit (RCase s as) _ arms def (PRCaseLit pe parms pdef) =
    PRCaseLit (parRTriangle (RCase s as) pe) (parRsTriangle arms parms) (parRTriangle def pdef)
triangleCaseLit (RCaseR s as) _ arms def (PRCaseLit pe parms pdef) =
    PRCaseLit (parRTriangle (RCaseR s as) pe) (parRsTriangle arms parms) (parRTriangle def pdef)
triangleCaseLit (RLet e b) _ arms def (PRCaseLit pe parms pdef) =
    PRCaseLit (parRTriangle (RLet e b) pe) (parRsTriangle arms parms) (parRTriangle def pdef)
triangleCaseLit (RFix e) _ arms def (PRCaseLit pe parms pdef) =
    PRCaseLit (parRTriangle (RFix e) pe) (parRsTriangle arms parms) (parRTriangle def pdef)
triangleCaseLit (RIntAdd w a b) _ arms def (PRCaseLit pe parms pdef) =
    PRCaseLit (parRTriangle (RIntAdd w a b) pe) (parRsTriangle arms parms) (parRTriangle def pdef)
triangleCaseLit (RCaseLit s ks as df) _ arms def (PRCaseLit pe parms pdef) =
    PRCaseLit (parRTriangle (RCaseLit s ks as df) pe) (parRsTriangle arms parms) (parRTriangle def pdef)
triangleCaseLit RAbsurd _ arms def (PRCaseLit pe parms pdef) =
    PRCaseLit (parRTriangle RAbsurd pe) (parRsTriangle arms parms) (parRTriangle def pdef)

-- | Takahashi triangle property on lists of runtime terms.
parRsTriangle :: foreach (as :: List RTerm) -> ParRs as bs -> ParRs bs (devRs as)
parRsTriangle [] PRsNil = PRsNil
parRsTriangle (a : as) (PRsCons p ps) = PRsCons (parRTriangle a p) (parRsTriangle as ps)

-- | Reflexive-transitive closure of 'ParR'.
type ParRStar = Star ParR

-- | Joinability witness under 'ParR'.
type ParRJoin = Join ParR

-- | Target recovery in 'Inspect' form for 'triangleToConfluentR'.
parRTargetInspect :: foreach (a :: RTerm) -> ParR a b -> Inspect b
parRTargetInspect a p = case parRTarget a p of
    Is b -> Reveal b Refl

-- | Confluence of parallel runtime reduction 'ParR'.
parRConfluent :: foreach (a :: RTerm) -> ParRStar a b -> ParRStar a c -> ParRJoin b c
parRConfluent = triangleToConfluentR @devR parRTargetInspect parRTriangle

-- | Transitivity of joinability under 'ParR'.
parRJoinTrans :: foreach (b :: RTerm) -> ParRJoin a b -> ParRJoin b c -> ParRJoin a c
parRJoinTrans = joinTransR parRConfluent
