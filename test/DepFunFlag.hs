{-# LANGUAGE DependentTypes #-}

-- | Closed controls for a constant-body heterogeneous forall.
module DepFunFlag (funFlagTests) where

import DHCore.Dep.Check
import DHCore.Dep.EraseThm.Step (eraseTerm)
import DHCore.Dep.Force
import DHCore.Dep.Preserve.Package (PackageView (..), transportFunFlag)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Maybe (isJust)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

-- H :: Type -> Type. The field of D m hides a witness of kind KFun m Type Type.
sig :: Sig
sig = [MkDecl [KType] [], MkDecl [KTy TMatchability] [MkCon [SField (schema (TVar Zero))]]]

schema :: Ty -> Ty
schema m = TExists ExplicitExists (KFun m KType KType) TMatchability

redex :: Expr
redex = EApp (ELam TMatchability (EMatch Matchable)) (EMatch Unmatchable)

flagCo :: Co
flagCo = CoSym (CoStep redex (EMatch Matchable))

forward :: Co
forward = CoAllFunFlag unmatchableTy flagCo KType KType TMatchability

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
                    case (checkKind s cr [] (TAll unmatchableTy (KFun m1 KType KType) TMatchability) KType, checkKind s cr [] (TAll unmatchableTy (KFun m2 KType KType) TMatchability) KType, checkKind s cr [] (TCon Zero) (KFun m1 KType KType)) of
                        (Just kl, Just kh, Just kw) -> case transportFunFlag s m1 m2 fc KType KType TMatchability (TCon Zero) (EMatch Unmatchable) ws df KMatchability kl kh kw TyMatch of
                            PackageView (Is w2) (Is e2) kw2 de2 Refl -> kindSize kw2 > 0 && derivSize de2 > 0 && eraseTerm e2 == eraseTerm (ECastR sourcePackage fieldCo) && isJust (checkKind s cr [] w2 (KFun m2 KType KType))
                        _ -> False
                Nothing -> False
    Nothing -> False

checksAt :: Ty -> Bool
checksAt target = case wfSig sig of
    Just ws -> isJust (check sig (checkRolesOf sig ws) [] (ECastR (ETLam (KFun matchableTy KType KType) (EMatch Unmatchable)) (RCoSub forward)) target)
    Nothing -> False

-- | Check the two endpoints, covariance boundary and original package path.
funFlagTests :: [(String, Bool)]
funFlagTests =
    [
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
    , ("constant-body forall accepts the changed flag", checksAt (TAll unmatchableTy (KFun (TTm redex) KType KType) TMatchability))
    , ("constant-body forall rejects a changed kind domain", not (checksAt (TAll unmatchableTy (KFun (TTm redex) (KTy TMatchability) KType) TMatchability)))
    , ("constant-body forall rejects a changed kind codomain", not (checksAt (TAll unmatchableTy (KFun (TTm redex) KType (KTy TMatchability)) TMatchability)))
    , ("constant-body forall rejects a binder-dependent body", not (checksAt (TAll unmatchableTy (KFun (TTm redex) KType KType) (TApp (TVar Zero) TMatchability))))
    , ("constant-body forall rejects a non-lifted body", not (isJust (checkRCoClosed sig (RCoSub (CoAllFunFlag unmatchableTy flagCo KType KType (TPrim PInt))))))
    , ("constant-body forall rejects metadata at Type", not (isJust (checkRCoClosed sig (RCoSub (CoAllFunFlag unmatchableTy (CoRefl TMatchability) KType KType TMatchability)))))
    ]
