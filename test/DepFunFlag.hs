{-# LANGUAGE DependentTypes #-}

-- | Closed controls for a constant-body heterogeneous forall.
module DepFunFlag (funFlagTests) where

import DHCore.Dep.Check
import DHCore.Dep.EraseThm.Step (eraseTerm)
import DHCore.Dep.Force
import DHCore.Dep.Preserve.Package (PackageView (..), transportApplied, transportFunFlag, transportPackageValue)
import DHCore.Dep.Run (EvalResult (..), eval)
import DHCore.Dep.Step (Value (VMatch))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Maybe (isJust)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import DepFunDomain (domainTests)

-- H :: Type -> Type. The field of D m hides a witness of kind KFun m Type Type.
sig :: Sig
sig = [MkDecl [KType] [], MkDecl [KTy TMatchability] [MkCon [SField TMultMany (schema (TVar Zero))]]]

schema :: Ty -> Ty
schema m = TExists ExplicitExists (KFun m KType KType) TMatchability

redex :: Expr
redex = EApp (ELam ModeP TMultMany TMatchability (EMatch Matchable)) (EMatch Unmatchable)

flagCo :: Co
flagCo = CoSym (CoStep redex (EMatch Matchable))

forward :: Co
forward = CoAllD ModeP (CoRefl unmatchableTy) (KCoFunK flagCo (KCoRefl KType) (KCoRefl KType)) (CoRefl TMatchability)

sourcePackage :: Expr
sourcePackage = EPack (schema matchableTy) (TCon Zero) (EMatch Unmatchable)

fieldCo :: RCo
fieldCo = RCoField Zero Zero [] [] [sourcePackage] (RCoCon (Succ Zero) [RANom flagCo])

-- | Use the original D field. Its signature has no field at a universal type.
recovered :: foreach (s :: Sig) (fc :: Co) -> Bool
recovered s fc = case wfSig s of
    Just ws ->
        let cr = checkRolesOf s ws
         in case coSynth s cr [] fc of
                Just (CoSynth m1 m2 df) ->
                    case (checkKind s cr [] (TAll ModeP unmatchableTy (KFun m1 KType KType) TMatchability) KType, checkKind s cr [] (TAll ModeP unmatchableTy (KFun m2 KType KType) TMatchability) KType, checkKind s cr [] (TCon Zero) (KFun m1 KType KType)) of
                        (Just kl, Just kh, Just kw) -> case transportFunFlag s m1 m2 fc KType KType TMatchability (TCon Zero) (EMatch Unmatchable) ws df KMatchability kl kh kw TyMatch of
                            PackageView (Is w2) (Is e2) kw2 de2 Refl -> kindSize kw2 > 0 && derivSize de2 > 0 && eraseTerm e2 == eraseTerm (ECastR sourcePackage fieldCo) && isJust (checkKind s cr [] w2 (KFun m2 KType KType))
                        _ -> False
                Nothing -> False
    Nothing -> False

-- | Transport through the projected field without recovering its construction path.
generalField :: foreach (s :: Sig) (co :: RCo) -> Bool
generalField s co = case checkRCoClosed s co of
    Just (RCoChecked ws _ _ l@(TExists f k1 b1) r@(TExists _ k2 b2) gamma) ->
        let cr = checkRolesOf s ws
            w = TCon Zero
            e = EMatch Unmatchable
         in case (check s cr [] (EPack l w e) l, checkKind s cr [] r KType) of
                (Just dp, Just target) -> case transportPackageValue s f k1 b1 k2 b2 w e co ws VMatch dp target gamma of
                    PackageView (Is (TCast (TCon Zero) (KCoAllDom (RCoPackPush _ _ _ _)))) (Is e2) kw de Refl ->
                        kindSize kw > 0 && derivSize de > 0 && eraseTerm e2 == eraseTerm e
                    _ -> False
                _ -> False
    _ -> False

checksAt :: Ty -> Bool
checksAt target = case wfSig sig of
    Just ws -> isJust (check sig (checkRolesOf sig ws) [] (ECastR (ETLam ModeP (KFun matchableTy KType KType) (EMatch Unmatchable)) (RCoSub forward)) target)
    Nothing -> False

-- | Recheck the target witness and suspended field after applying both coercions.
appliedTransport :: foreach (s :: Sig) (m :: Ty) (fco :: RCo) (aco :: Co) -> Bool
appliedTransport s m fco aco = case wfSig s of
    Just ws ->
        let cr = checkRolesOf s ws
         in case (rcoSynth s cr [] fco, coSynth s cr [] aco) of
                (Just (RCoSynth w1 w2 df), Just (CoSynth a1 a2 da)) ->
                    let source = TApp w1 a1
                        target = TApp w2 a2
                        original = ECon Zero Zero [a1] [] [] [] []
                     in case (checkKind s cr [] w2 (KFun m KType KType), checkKind s cr [] source KType, checkKind s cr [] target KType, check s cr [] original source) of
                            (Just kw2, Just kl, Just kh, Just de) ->
                                case transportApplied w2 a2 original fco aco kw2 df da kl kh de of
                                    PackageView (Is w) (Is e) kw' de' Refl ->
                                        w == w2 && kindSize kw' > 0 && derivSize de' > 0 && eraseTerm e == eraseTerm original && isJust (check s cr [] e target)
                            _ -> False
                _ -> False
    Nothing -> False

-- H has a constructor at every lifted argument. The field of D m hides H.
appliedSig :: Sig
appliedSig = [MkDecl [KType] [MkCon []], MkDecl [KTy TMatchability] [MkCon [SField TMultMany (appliedSchema (TVar Zero))]]]

appliedSchema :: Ty -> Ty
appliedSchema m = TExists ExplicitExists (KFun m KType KType) (TApp (TVar Zero) TMatchability)

appliedPackage :: Expr
appliedPackage = EPack (appliedSchema matchableTy) (TCon Zero) (ECon Zero Zero [TMatchability] [] [] [] [])

appliedField :: RCo
appliedField = RCoField Zero Zero [] [] [appliedPackage] (RCoCon (Succ Zero) [RANom flagCo])

witnessPath :: KCo
witnessPath = KCoAllDom (RCoSub forward)

headPath :: RCo
headPath = RCoSub (CoGReflFun (TCon Zero) witnessPath)

-- | Repacking the projected field checks both replay endpoints after a changed witness kind.
privateApplied :: Bool
privateApplied =
    let target = appliedSchema (TTm redex)
        original = ECastR appliedPackage appliedField
        body = EPack (shiftTy Zero (shiftTy Zero target)) (TVar (Succ Zero)) (EVar Zero)
        source = EUnpack TMultMany target original target body
     in case checkClosed appliedSig source of
            Just (Checked ws _ d) -> case eval appliedSig ws 2 source d of
                OutOfFuel result _ d2 -> derivSize d2 > 0 && isReplay original result
                _ -> False
            Nothing -> False
  where
    isReplay :: Expr -> Expr -> Bool
    isReplay original (EPack _ token (ECastR (ECastR _ (RCoPackPush _ pushed _ _)) (RCoReplay l r p q))) =
        case l of
            TApp (TCast (TCon Zero) (KCoAllDom (RCoPackPush _ _ _ _))) TMatchability ->
                l == pushed && token == THidden original && r == TApp token TMatchability && p == original && q == original
            _ -> False
    isReplay _ _ = False

-- | Compare both reconstructed endpoints and force the checked coercion derivation.
endpointsAt :: RCo -> Ty -> Ty -> Bool
endpointsAt c l r = case checkRCoClosed appliedSig c of
    Just (RCoChecked _ _ _ a b dc) -> l == a && r == b && rcoSize dc > 0
    Nothing -> False

-- The body of the nested forall uses the binder whose function kind changes.
nestedPoly :: Ty -> Ty
nestedPoly m = TAll ModeP unmatchableTy (KFun m KType KType) (TApp (TVar Zero) TMatchability)

nestedSchema :: Ty -> Ty
nestedSchema m = TExists ExplicitExists KType (nestedPoly (shiftTy Zero m))

nestedSig :: Sig
nestedSig = [MkDecl [KTy TMatchability] [MkCon [SField TMultMany (nestedSchema (TVar Zero))]]]

nestedProof :: Co
nestedProof =
    let kco = KCoFunK flagCo (KCoRefl KType) (KCoRefl KType)
        rhsHead = CoGReflFun (TVar Zero) (KCoSym (shiftKCo Zero kco))
        adjusted = CoAllD ModeP (CoRefl unmatchableTy) kco (CoRefl (TApp (TVar Zero) TMatchability))
        bridge = CoAll ModeP unmatchableTy (KFun (TTm redex) KType KType) (CoApp (CoSym rhsHead) (CoRefl TMatchability))
     in CoTrans adjusted bridge

nestedPackage :: Bool
nestedPackage =
    let original = EFix (nestedPoly matchableTy) (EVar Zero)
        source = EPack (nestedSchema matchableTy) TMatchability original
        algebraic = RCoField Zero Zero [] [] [source] (RCoCon Zero [RANom flagCo])
        target = nestedSchema (TTm redex)
        suspended = ECastR original (RCoSub nestedProof)
     in case (checkClosed nestedSig (ECastR source algebraic), checkClosed nestedSig (EPack target TMatchability suspended)) of
            (Just (Checked _ l dl), Just (Checked _ r dr)) -> l == target && r == target && derivSize dl > 0 && derivSize dr > 0 && eraseTerm suspended == eraseTerm original
            _ -> False

-- | Check the two endpoints, covariance boundary and original package path.
funFlagTests :: [(String, Bool)]
funFlagTests =
    domainTests
        ++ [
               ( "algebraic field and forward existential congruence have the same endpoints"
               , case (checkRCoClosed sig fieldCo, checkRCoClosed sig (RCoExists ExplicitExists (RCoSub forward))) of
                    (Just (RCoChecked ws _ _ l r d), Just (RCoChecked _ _ _ l' r' d')) ->
                        wfSigSize ws > 0 && rcoSize d > 0 && rcoSize d' > 0 && l == l' && r == r' && l == schema matchableTy && r == schema (TTm redex)
                    _ -> False
               )
           ,
               ( "original opaque cast has the target schema"
               , case checkClosed sig (ECastR sourcePackage fieldCo) of
                    Just (Checked _ t d) -> derivSize d > 0 && t == schema (TTm redex)
                    _ -> False
               )
           , ("forward kind conversion recovers the target witness and payload", recovered sig flagCo)
           ,
               ( "applied package transport changes a nominal datatype argument"
               , appliedTransport [MkDecl [KType] [MkCon []], MkDecl [KTy TMatchability] []] matchableTy (RCoRefl (TCon Zero)) (CoCon (Succ Zero) [flagCo])
               )
           , ("higher-kinded GRefl recovers both witness endpoints", endpointsAt headPath (TCon Zero) (TCast (TCon Zero) witnessPath))
           , ("application coherence recovers both field types", endpointsAt (RCoApp headPath (CoRefl TMatchability)) (TApp (TCon Zero) TMatchability) (TApp (TCast (TCon Zero) witnessPath) TMatchability))
           , ("an algebraic field changes the dependent existential schema", endpointsAt appliedField (appliedSchema matchableTy) (appliedSchema (TTm redex)))
           , ("the hidden witness application rechecks with the original payload erasure", appliedTransport appliedSig (TTm redex) headPath (CoRefl TMatchability))
           ,
               ( "the direct cast of the source package has the target schema"
               , case checkClosed appliedSig (ECastR appliedPackage appliedField) of
                    Just (Checked _ target de) -> derivSize de > 0 && target == appliedSchema (TTm redex)
                    _ -> False
               )
           , ("function-kind coherence rejects the reversed witness conversion", not (isJust (checkRCoClosed appliedSig (RCoSub (CoGReflFun (TCon Zero) (KCoSym witnessPath))))))
           , ("function-kind coherence rejects a lifted witness", not (isJust (checkRCoClosed appliedSig (RCoSub (CoGReflFun TMatchability witnessPath)))))
           , ("function-kind coherence rejects evidence without forall endpoints", not (isJust (checkRCoClosed appliedSig (RCoSub (CoGReflFun (TCon Zero) (KCoAllDom (RCoRefl TMatchability)))))))
           ,
               ( "forward quantified dependent body has its two original endpoints"
               , case checkRCoClosed nestedSig (RCoSub nestedProof) of
                    Just (RCoChecked _ _ _ l r dc) -> l == nestedPoly matchableTy && r == nestedPoly (TTm redex) && rcoSize dc > 0
                    _ -> False
               )
           , ("an algebraic package with a divergent quantified payload transports without forcing", nestedPackage)
           , ("dependent reflexive forall rejects an unlifted body", not (isJust (checkRCoClosed nestedSig (RCoSub (CoAllD ModeP (CoRefl unmatchableTy) (KCoFunK flagCo (KCoRefl KType) (KCoRefl KType)) (CoRefl (TPrim PInt)))))))
           , ("dependent reflexive forall rejects a witness applied at the wrong kind", not (isJust (checkRCoClosed nestedSig (RCoSub (CoAllD ModeP (CoRefl unmatchableTy) (KCoFunK flagCo (KCoRefl KType) (KCoRefl KType)) (CoRefl (TApp (TVar Zero) (TTm (EMatch Matchable)))))))))
           , ("private field replay uses the target package witness at a changed function kind", privateApplied)
           , ("arbitrary projected package field adapts the original witness", generalField sig fieldCo)
           , ("constant-body forall accepts the changed flag", checksAt (TAll ModeP unmatchableTy (KFun (TTm redex) KType KType) TMatchability))
           , ("constant-body forall rejects a changed kind domain", not (checksAt (TAll ModeP unmatchableTy (KFun (TTm redex) (KTy TMatchability) KType) TMatchability)))
           , ("constant-body forall rejects a changed kind codomain", not (checksAt (TAll ModeP unmatchableTy (KFun (TTm redex) KType (KTy TMatchability)) TMatchability)))
           , ("constant-body forall rejects a binder-dependent body", not (checksAt (TAll ModeP unmatchableTy (KFun (TTm redex) KType KType) (TApp (TVar Zero) TMatchability))))
           , ("constant-body forall rejects a non-lifted body", not (isJust (checkRCoClosed sig (RCoSub (CoAllD ModeP (CoRefl unmatchableTy) (KCoFunK flagCo (KCoRefl KType) (KCoRefl KType)) (CoRefl (TPrim PInt)))))))
           , ("constant-body forall rejects metadata at Type", not (isJust (checkRCoClosed sig (RCoSub (CoAllD ModeP (CoRefl unmatchableTy) (KCoFunK (CoRefl TMatchability) (KCoRefl KType) (KCoRefl KType)) (CoRefl TMatchability))))))
           ]
