{-# LANGUAGE DependentTypes #-}

module DepFunDomain (domainTests) where

import DHCore.Dep.Check
import DHCore.Dep.EraseThm.Step (eraseTerm)
import DHCore.Dep.Force (derivSize, kindSize, rcoSize)
import DHCore.Dep.Preserve.Package (PackageView (..), transportScoped)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Maybe (isJust)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

redex :: Expr
redex = EApp (ELam ModeP TMultMany TMatchability (EMatch Matchable)) (EMatch Unmatchable)

flagCo :: Co
flagCo = CoSym (CoStep redex (EMatch Matchable))

domain :: Ty -> Ty
domain m = TApp (TCon Zero) m

witnessKind :: Ty -> Kind
witnessKind m = KFun matchableTy (KTy (TApp (TCon Zero) m)) KType

schema :: Ty -> Ty
schema m = TExists ExplicitExists (KFun matchableTy (KTy (TApp (TCon Zero) m)) KType) TMatchability

sig :: Sig
sig = [MkDecl [KTy TMatchability] [MkCon []], MkDecl [KTy (TApp (TCon Zero) matchableTy)] [], MkDecl [KTy TMatchability] [MkCon [SField TMultMany (schema (TVar Zero))]]]

witness :: Ty
witness = TCon (Succ Zero)

package :: Expr
package = EPack (schema matchableTy) witness (EMatch Unmatchable)

field :: RCo
field = RCoField Zero Zero [] [] [package] (RCoCon (Succ (Succ Zero)) [RANom flagCo])

-- | Reconstruct the changed witness from the forward domain conversion.
recover :: foreach (s :: Sig) (co :: RCo) (w :: Ty) (e :: Expr) -> Bool
recover s co w e = case wfSig s of
    Just ws ->
        let cr = checkRolesOf s ws
         in case rcoSynth s cr [] co of
                Just (RCoSynth (TAll ModeP (TTm (EMatch Unmatchable)) k1 b1) (TAll ModeP (TTm (EMatch Unmatchable)) k2 b2) dg) ->
                    case (checkKind s cr [] (TAll ModeP unmatchableTy k2 b2) KType, checkKind s cr [] w k1, check s cr [] e (instTy b1 w)) of
                        (Just target, Just kw, Just de) -> case transportScoped s k1 k2 b2 co w e ws dg target kw de of
                            PackageView (Is w2) (Is e2) kw2 de2 Refl -> kindSize kw2 > 0 && derivSize de2 > 0 && w2 == TCast w (KCoSym (KCoAllDom (RCoSym co))) && eraseTerm e2 == eraseTerm e && isJust (check s cr [] e2 (instTy b2 w2))
                        _ -> False
                _ -> False
    Nothing -> False

-- | Tests for the scoped evidence, separate from the enclosing algebraic field projection.
domainTests :: [(String, Bool)]
domainTests =
    [
        ( "a nominal index-domain proof types the two quantified endpoints"
        , case checkRCoClosed sig scoped of
            Just (RCoChecked _ _ _ l r dg) -> l == forallAt matchableTy && r == forallAt (TTm redex) && rcoSize dg > 0
            _ -> False
        )
    ,
        ( "the domain-field package cast checks at its target schema"
        , case checkClosed sig (ECastR package field) of
            Just (Checked _ t de) -> t == schema (TTm redex) && derivSize de > 0
            _ -> False
        )
    , ("index-domain transport recovers the actual witness and suspended value", recover sig scoped witness (EMatch Unmatchable))
    , ("non-index domain evidence is rejected", not (isJust (checkRCoClosed sig (RCoSub (CoAllD ModeP (CoRefl unmatchableTy) (KCoFunK (CoRefl matchableTy) (KCoTy (CoRefl (TTm (EMatch Matchable)))) (KCoRefl KType)) (CoRefl TMatchability))))))
    , ("a nonlifted constant payload is rejected", not (isJust (checkRCoClosed sig (RCoSub (CoAllD ModeP (CoRefl unmatchableTy) (KCoFunK (CoRefl matchableTy) (KCoTy domCo) (KCoRefl KType)) (CoRefl (TPrim PInt)))))))
    ]
  where
    domCo = CoCon Zero [flagCo]
    scoped = RCoSub (CoAllD ModeP (CoRefl unmatchableTy) (KCoFunK (CoRefl matchableTy) (KCoTy domCo) (KCoRefl KType)) (CoRefl TMatchability))
    forallAt m = TAll ModeP unmatchableTy (witnessKind m) TMatchability
