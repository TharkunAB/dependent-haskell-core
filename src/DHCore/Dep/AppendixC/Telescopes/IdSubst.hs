{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Identity parameter-substitution lemmas on finitely scoped syntax, backing
"DHCore.Dep.AppendixC.Telescopes" (Eisenberg's thesis, Appendix C, Lemma C.39).
-}
module DHCore.Dep.AppendixC.Telescopes.IdSubst (
    idEnv (..),
    shiftIdEnv (..),
    idVarsPrefixEq (..),
    substParamsIdZeroK (..),
    substParamsIdShiftK (..),
) where

import DHCore.Dep.AppendixC.SubcontextLookup (shiftKindN (..))
import DHCore.Dep.Context (Is (..))
import qualified DHCore.Dep.Indexed as I
import DHCore.Dep.Params (shiftArgTyAt, shiftParamsKindU, shiftTyArgs)
import DHCore.Dep.Syntax (
    Arg (..),
    Kind,
    Ty (..),
    addNat (..),
    argAt (..),
    argTy (..),
    idVarsPrefix (..),
    ltNat (..),
    shiftKind (..),
    shiftTys (..),
    substParamsCoD (..),
    substParamsCosD (..),
    substParamsD (..),
    substParamsED (..),
    substParamsEsD (..),
    substParamsKCoD (..),
    substParamsKind (..),
    substParamsKindD (..),
    substParamsListD (..),
    substParamsRArgD (..),
    substParamsRArgsD (..),
    substParamsRCoD (..),
    substParamsSizeOrdD (..),
    substParamsSizeSubD (..),
    substParamsSubMultCoD (..),
    tyArgs (..),
 )
import Data.Fin.Dependent (Fin (..), finToNat (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Identity type-variable environment starting at index @m@ of length @p@.
idEnv :: Nat -> Nat -> List Ty
idEnv _ Zero = []
idEnv m (Succ p) = TVar m : idEnv (Succ m) p

-- | Shifting 'idEnv' at @Zero@ increments its starting index.
shiftIdEnv :: foreach (m :: Nat) (p :: Nat) -> shiftTys Zero (idEnv m p) :~: idEnv (Succ m) p
shiftIdEnv _ Zero = Refl
shiftIdEnv m (Succ p) = case shiftIdEnv (Succ m) p of
    Refl -> Refl

-- | @idVarsPrefix p []@ equals @tyArgs (idEnv Zero p)@.
idVarsPrefixEq :: foreach (p :: Nat) -> idVarsPrefix p [] :~: tyArgs (idEnv Zero p)
idVarsPrefixEq Zero = Refl
idVarsPrefixEq (Succ p) = case idVarsPrefixEq p of
    Refl -> case shiftTyArgs Zero (idEnv Zero p) of
        Refl -> case shiftIdEnv Zero p of
            Refl -> Refl

-- | Looking up any finite variable in @idVarsPrefix n []@ returns that variable.
argTyIdPrefix :: foreach (n :: Nat) (i :: Fin n) -> argTy (argAt (idVarsPrefix n []) (finToNat i)) :~: TVar (finToNat i)
argTyIdPrefix Zero i = case i of {}
argTyIdPrefix (Succ n) i = case i of
    FZ -> Refl
    FS j -> case shiftArgTyAt Zero (idVarsPrefix n []) (finToNat j) of
        Refl -> case argTyIdPrefix n j of
            Refl -> Refl

-- | Every @Fin d@ index satisfies @ltNat (finToNat i) d = True@.
ltNatFin :: foreach (d :: Nat) (i :: Fin d) -> ltNat (finToNat i) d :~: True
ltNatFin Zero i = case i of {}
ltNatFin (Succ d) i = case i of
    FZ -> Refl
    FS j -> ltNatFin d j

-- | Identity parameter substitution on a scoped kind.
substParamsIdK ::
    foreach (d :: Nat) (p :: Nat) (k :: I.Kind (I.Bounds d (addNat d p))) ->
    substParamsKindD d (idVarsPrefix (addNat d p) []) (I.forgetK k) :~: I.forgetK k
substParamsIdK _ _ I.KType = Refl
substParamsIdK _ _ (I.KUnboxed _) = Refl
substParamsIdK d p (I.KTy x0) = case substParamsIdTy d p x0 of
    Refl -> Refl
substParamsIdK d p (I.KFun x0 x1 x2) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdK d p x1 of
        Refl -> case substParamsIdK (Succ d) p x2 of
            Refl -> Refl
substParamsIdK d p (I.KCoFun x0 x1 x2) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdTy d p x1 of
        Refl -> case substParamsIdK (Succ d) p x2 of
            Refl -> Refl

-- | Identity parameter substitution on a scoped type.
substParamsIdTy ::
    foreach (d :: Nat) (p :: Nat) (t :: I.Ty (I.Bounds d (addNat d p))) ->
    substParamsD d (idVarsPrefix (addNat d p) []) (I.forgetTy t) :~: I.forgetTy t
substParamsIdTy d p (I.TVar i) = argTyIdPrefix (addNat d p) i
substParamsIdTy _ _ I.TMatchability = Refl
substParamsIdTy _ _ I.TMultiplicity = Refl
substParamsIdTy _ _ I.TMultOne = Refl
substParamsIdTy _ _ I.TMultMany = Refl
substParamsIdTy d p (I.TMultMul x0 x1) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdTy d p x1 of
        Refl -> Refl
substParamsIdTy _ _ I.TSize = Refl
substParamsIdTy _ _ I.TExtSize = Refl
substParamsIdTy _ _ I.TSize0 = Refl
substParamsIdTy d p (I.TSizeUp x0) = case substParamsIdTy d p x0 of
    Refl -> Refl
substParamsIdTy d p (I.TSizeMax x0 x1) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdTy d p x1 of
        Refl -> Refl
substParamsIdTy d p (I.TSizeFin x0) = case substParamsIdTy d p x0 of
    Refl -> Refl
substParamsIdTy _ _ I.TSizeInfty = Refl
substParamsIdTy d p (I.TSizeLt _ x0 x1) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdTy d p x1 of
        Refl -> Refl
substParamsIdTy d p (I.TSizeLe _ x0 x1) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdTy d p x1 of
        Refl -> Refl
substParamsIdTy d p (I.TSizeSub x0 x1) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdTy d p x1 of
        Refl -> Refl
substParamsIdTy d p (I.TDelayed _ x0 x1) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdTy d p x1 of
        Refl -> Refl
substParamsIdTy d p (I.TSizeArr x0 x1) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdTy d p x1 of
        Refl -> Refl
substParamsIdTy d p (I.THidden x0) = case substParamsIdE d p x0 of
    Refl -> Refl
substParamsIdTy d p (I.TArr _ x0 x1 x2 x3) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdTy d p x1 of
        Refl -> case substParamsIdTy d p x2 of
            Refl -> case substParamsIdTy d p x3 of
                Refl -> Refl
substParamsIdTy d p (I.TSolo a) = case substParamsIdTy d p a of
    Refl -> Refl
substParamsIdTy d p (I.TAll _ x0 x1 x2) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdK d p x1 of
        Refl -> case substParamsIdTy (Succ d) p x2 of
            Refl -> Refl
substParamsIdTy d p (I.TExists _ x1 x2) = case substParamsIdK d p x1 of
    Refl -> case substParamsIdTy (Succ d) p x2 of
        Refl -> Refl
substParamsIdTy d p (I.TPi _ _ x1 x2 x3) = case substParamsIdTy d p x1 of
    Refl -> case substParamsIdTy d p x2 of
        Refl -> case substParamsIdTy (Succ d) p x3 of
            Refl -> Refl
substParamsIdTy d p (I.TCoArr x0 x1 x2) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdTy d p x1 of
        Refl -> case substParamsIdTy (Succ d) p x2 of
            Refl -> Refl
substParamsIdTy d p (I.TCoArrR x0 x1 x2) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdTy d p x1 of
        Refl -> case substParamsIdTy (Succ d) p x2 of
            Refl -> Refl
substParamsIdTy _ _ (I.TCon _) = Refl
substParamsIdTy d p (I.TFam _ x1) = case substParamsIdTys d p x1 of
    Refl -> Refl
substParamsIdTy _ _ (I.TPrim _) = Refl
substParamsIdTy d p (I.TApp x0 x1) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdTy d p x1 of
        Refl -> Refl
substParamsIdTy d p (I.TCast x0 x1) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdKCo d p x1 of
        Refl -> Refl
substParamsIdTy d p (I.TCApp x0 x1) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdCo d p x1 of
        Refl -> Refl
substParamsIdTy d p (I.TPro _ _ x2 x3) = case substParamsIdTys d p x2 of
    Refl -> case substParamsIdTys d p x3 of
        Refl -> Refl
substParamsIdTy d p (I.TTm x0) = case substParamsIdE d p x0 of
    Refl -> Refl

-- | Identity parameter substitution on a list of scoped types.
substParamsIdTys ::
    foreach (d :: Nat) (p :: Nat) (ts :: List (I.Ty (I.Bounds d (addNat d p)))) ->
    substParamsListD d (idVarsPrefix (addNat d p) []) (I.forgetTys ts) :~: I.forgetTys ts
substParamsIdTys _ _ [] = Refl
substParamsIdTys d p (x : xs) = case substParamsIdTy d p x of
    Refl -> case substParamsIdTys d p xs of
        Refl -> Refl

-- | Identity parameter substitution on a scoped nominal coercion.
substParamsIdCo ::
    foreach (d :: Nat) (p :: Nat) (co :: I.Co (I.Bounds d (addNat d p))) ->
    substParamsCoD d (idVarsPrefix (addNat d p) []) (I.forgetCo co) :~: I.forgetCo co
substParamsIdCo d _ (I.CoVar i) = case ltNatFin d i of
    Refl -> Refl
substParamsIdCo d p (I.CoRefl x0) = case substParamsIdTy d p x0 of
    Refl -> Refl
substParamsIdCo d p (I.CoSym x0) = case substParamsIdCo d p x0 of
    Refl -> Refl
substParamsIdCo d p (I.CoTrans x0 x1) = case substParamsIdCo d p x0 of
    Refl -> case substParamsIdCo d p x1 of
        Refl -> Refl
substParamsIdCo d p (I.CoCon _ x1) = case substParamsIdCos d p x1 of
    Refl -> Refl
substParamsIdCo d p (I.CoFamily _ _ x2 x3) = case substParamsIdTys d p x2 of
    Refl -> case substParamsIdTys d p x3 of
        Refl -> Refl
substParamsIdCo d p (I.CoFamilyCong _ x1) = case substParamsIdCos d p x1 of
    Refl -> Refl
substParamsIdCo d p (I.CoApp x0 x1) = case substParamsIdCo d p x0 of
    Refl -> case substParamsIdCo d p x1 of
        Refl -> Refl
substParamsIdCo d p (I.CoCApp x0 x1 x2) = case substParamsIdCo d p x0 of
    Refl -> case substParamsIdCo d p x1 of
        Refl -> case substParamsIdCo d p x2 of
            Refl -> Refl
substParamsIdCo d p (I.CoAppL x0) = case substParamsIdCo d p x0 of
    Refl -> Refl
substParamsIdCo d p (I.CoAppR x0) = case substParamsIdCo d p x0 of
    Refl -> Refl
substParamsIdCo d p (I.CoPro _ _ x2 x3) = case substParamsIdTys d p x2 of
    Refl -> case substParamsIdCos d p x3 of
        Refl -> Refl
substParamsIdCo d p (I.CoStep x0 x1) = case substParamsIdE d p x0 of
    Refl -> case substParamsIdE d p x1 of
        Refl -> Refl
substParamsIdCo d p (I.CoNth _ x1) = case substParamsIdCo d p x1 of
    Refl -> Refl
substParamsIdCo d p (I.CoCall x0 x1) = case substParamsIdE d p x0 of
    Refl -> case substParamsIdCos d p x1 of
        Refl -> Refl
substParamsIdCo d p (I.CoFunExt _ f g proof) = case substParamsIdTy d p f of
    Refl -> case substParamsIdTy d p g of
        Refl -> case substParamsIdE d p proof of
            Refl -> Refl
substParamsIdCo d p (I.CoCase x0 x1 x2 x3) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdCo d p x1 of
        Refl -> case substParamsIdCo d p x2 of
            Refl -> case substParamsIdCos d p x3 of
                Refl -> Refl
substParamsIdCo d p (I.CoCaseR x0 x1 x2 x3 x4 x5 x6) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdCo d p x1 of
        Refl -> case substParamsIdCo d p x2 of
            Refl -> case substParamsIdCo d p x3 of
                Refl -> case substParamsIdCo d p x4 of
                    Refl -> case substParamsIdCo d p x5 of
                        Refl -> case substParamsIdCos d p x6 of
                            Refl -> Refl
substParamsIdCo d p (I.CoFieldR _ _ x2 x3 x4 x5) = case substParamsIdTys d p x2 of
    Refl -> case substParamsIdRArgs d p x3 of
        Refl -> case substParamsIdEs d p x4 of
            Refl -> case substParamsIdRCo d p x5 of
                Refl -> Refl
substParamsIdCo d p (I.CoCoArrL x0) = case substParamsIdRCo d p x0 of
    Refl -> Refl
substParamsIdCo d p (I.CoCoArrR x0) = case substParamsIdRCo d p x0 of
    Refl -> Refl
substParamsIdCo d p (I.CoKindDom x0) = case substParamsIdKCo d p x0 of
    Refl -> Refl
substParamsIdCo d p (I.CoMultMul x0 x1) = case substParamsIdCo d p x0 of
    Refl -> case substParamsIdCo d p x1 of
        Refl -> Refl
substParamsIdCo d p (I.CoSelMult x0) = case substParamsIdCo d p x0 of
    Refl -> Refl
substParamsIdCo d p (I.CoSelMultR x0) = case substParamsIdRCo d p x0 of
    Refl -> Refl
substParamsIdCo d p (I.CoSizeUp x0) = case substParamsIdCo d p x0 of
    Refl -> Refl
substParamsIdCo d p (I.CoSizeUpDom x0) = case substParamsIdCo d p x0 of
    Refl -> Refl
substParamsIdCo d p (I.CoSizeMax x0 x1) = case substParamsIdCo d p x0 of
    Refl -> case substParamsIdCo d p x1 of
        Refl -> Refl
substParamsIdCo d p (I.CoSizeFin x0) = case substParamsIdCo d p x0 of
    Refl -> Refl
substParamsIdCo d p (I.CoSizeFinDom x0) = case substParamsIdCo d p x0 of
    Refl -> Refl
substParamsIdCo d p (I.CoSizeLt _ x0 x1) = case substParamsIdCo d p x0 of
    Refl -> case substParamsIdCo d p x1 of
        Refl -> Refl
substParamsIdCo d p (I.CoSizeLe _ x0 x1) = case substParamsIdCo d p x0 of
    Refl -> case substParamsIdCo d p x1 of
        Refl -> Refl
substParamsIdCo d p (I.CoSizeOrdL x0) = case substParamsIdCo d p x0 of
    Refl -> Refl
substParamsIdCo d p (I.CoSizeOrdR x0) = case substParamsIdCo d p x0 of
    Refl -> Refl
substParamsIdCo d p (I.CoSizeSub x0 x1) = case substParamsIdCo d p x0 of
    Refl -> case substParamsIdCo d p x1 of
        Refl -> Refl
substParamsIdCo d p (I.CoSizeSubL x0) = case substParamsIdCo d p x0 of
    Refl -> Refl
substParamsIdCo d p (I.CoSizeSubR x0) = case substParamsIdCo d p x0 of
    Refl -> Refl
substParamsIdCo d p (I.CoDelayed _ x0 x1) = case substParamsIdCo d p x0 of
    Refl -> case substParamsIdCo d p x1 of
        Refl -> Refl
substParamsIdCo d p (I.CoDelayedSize x0) = case substParamsIdRCo d p x0 of
    Refl -> Refl
substParamsIdCo d p (I.CoDelayedFn x0) = case substParamsIdRCo d p x0 of
    Refl -> Refl
substParamsIdCo d p (I.CoSizeArr x0 x1) = case substParamsIdCo d p x0 of
    Refl -> case substParamsIdCo d p x1 of
        Refl -> Refl
substParamsIdCo d p (I.CoSizeArrDom x0) = case substParamsIdRCo d p x0 of
    Refl -> Refl
substParamsIdCo d p (I.CoSizeArrCod x0) = case substParamsIdCo d p x0 of
    Refl -> Refl
substParamsIdCo d p (I.CoArr _ x0 x1 x2 x3) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdCo d p x1 of
        Refl -> case substParamsIdCo d p x2 of
            Refl -> case substParamsIdCo d p x3 of
                Refl -> Refl
substParamsIdCo d p (I.CoAllD _ x0 x1 x2) = case substParamsIdCo d p x0 of
    Refl -> case substParamsIdKCo d p x1 of
        Refl -> case substParamsIdCo (Succ d) p x2 of
            Refl -> Refl
substParamsIdCo d p (I.CoAll _ x0 x1 x2) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdK d p x1 of
        Refl -> case substParamsIdCo (Succ d) p x2 of
            Refl -> Refl
substParamsIdCo d p (I.CoExists _ x1) = case substParamsIdCo d p x1 of
    Refl -> Refl
substParamsIdCo d p (I.CoPi _ _ _ x2 x3 x4) = case substParamsIdTy d p x2 of
    Refl -> case substParamsIdTy d p x3 of
        Refl -> case substParamsIdCo (Succ d) p x4 of
            Refl -> Refl
substParamsIdCo d p (I.CoPiD _ _ _ x2 x3 x4) = case substParamsIdCo d p x2 of
    Refl -> case substParamsIdCo d p x3 of
        Refl -> case substParamsIdCo (Succ d) p x4 of
            Refl -> Refl
substParamsIdCo d p (I.CoCoArr x0 x1 x2) = case substParamsIdCo d p x0 of
    Refl -> case substParamsIdCo d p x1 of
        Refl -> case substParamsIdCo (Succ d) p x2 of
            Refl -> Refl
substParamsIdCo d p (I.CoPiDom x0) = case substParamsIdCo d p x0 of
    Refl -> Refl
substParamsIdCo d p (I.CoDom x0) = case substParamsIdCo d p x0 of
    Refl -> Refl
substParamsIdCo d p (I.CoCod x0) = case substParamsIdCo d p x0 of
    Refl -> Refl
substParamsIdCo d p (I.CoInst x0 x1) = case substParamsIdCo d p x0 of
    Refl -> case substParamsIdCo d p x1 of
        Refl -> Refl
substParamsIdCo d p (I.CoInstR x0 x1) = case substParamsIdCo d p x0 of
    Refl -> case substParamsIdCo d p x1 of
        Refl -> Refl
substParamsIdCo d p (I.CoCoInst x0 x1 x2) = case substParamsIdCo d p x0 of
    Refl -> case substParamsIdCo d p x1 of
        Refl -> case substParamsIdCo d p x2 of
            Refl -> Refl
substParamsIdCo d p (I.CoGRefl x0 x1) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdCo d p x1 of
        Refl -> Refl
substParamsIdCo d p (I.CoGReflFun x0 x1) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdKCo d p x1 of
        Refl -> Refl
substParamsIdCo d p (I.CoLam _ x0 x1 x2) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdCo d p x1 of
        Refl -> case substParamsIdCo (Succ d) p x2 of
            Refl -> Refl
substParamsIdCo d p (I.CoLamR _ _ _ x2 x3 x4) = case substParamsIdTy d p x2 of
    Refl -> case substParamsIdCo d p x3 of
        Refl -> case substParamsIdCo (Succ d) p x4 of
            Refl -> Refl
substParamsIdCo d p (I.CoTLam _ x0 x1) = case substParamsIdKCo d p x0 of
    Refl -> case substParamsIdCo (Succ d) p x1 of
        Refl -> Refl
substParamsIdCo d p (I.CoCoLam x0 x1 x2) = case substParamsIdCo d p x0 of
    Refl -> case substParamsIdCo d p x1 of
        Refl -> case substParamsIdCo (Succ d) p x2 of
            Refl -> Refl
substParamsIdCo d p (I.CoFix x0 x1) = case substParamsIdCo d p x0 of
    Refl -> case substParamsIdCo (Succ d) p x1 of
        Refl -> Refl
substParamsIdCo d p (I.CoLet x0 x1 x2 x3) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdCo d p x1 of
        Refl -> case substParamsIdCo d p x2 of
            Refl -> case substParamsIdCo (Succ d) p x3 of
                Refl -> Refl
substParamsIdCo d p (I.CoAbsurd x0 x1 x2) = case substParamsIdCo d p x0 of
    Refl -> case substParamsIdCo d p x1 of
        Refl -> case substParamsIdCo d p x2 of
            Refl -> Refl

-- | Identity parameter substitution on a scoped kind coercion.
substParamsIdKCo ::
    foreach (d :: Nat) (p :: Nat) (kco :: I.KCo (I.Bounds d (addNat d p))) ->
    substParamsKCoD d (idVarsPrefix (addNat d p) []) (I.forgetKCo kco) :~: I.forgetKCo kco
substParamsIdKCo d p (I.KCoRefl x0) = case substParamsIdK d p x0 of
    Refl -> Refl
substParamsIdKCo d p (I.KCoSym x0) = case substParamsIdKCo d p x0 of
    Refl -> Refl
substParamsIdKCo d p (I.KCoTrans x0 x1) = case substParamsIdKCo d p x0 of
    Refl -> case substParamsIdKCo d p x1 of
        Refl -> Refl
substParamsIdKCo d p (I.KCoTy x0) = case substParamsIdCo d p x0 of
    Refl -> Refl
substParamsIdKCo d p (I.KCoFunK x0 x1 x2) = case substParamsIdCo d p x0 of
    Refl -> case substParamsIdKCo d p x1 of
        Refl -> case substParamsIdKCo (Succ d) p x2 of
            Refl -> Refl
substParamsIdKCo d p (I.KCoCoFun x0 x1 x2) = case substParamsIdCo d p x0 of
    Refl -> case substParamsIdCo d p x1 of
        Refl -> case substParamsIdKCo (Succ d) p x2 of
            Refl -> Refl
substParamsIdKCo d p (I.KCoAllDom x0) = case substParamsIdRCo d p x0 of
    Refl -> Refl

-- | Identity parameter substitution on a list of scoped nominal coercions.
substParamsIdCos ::
    foreach (d :: Nat) (p :: Nat) (cs :: List (I.Co (I.Bounds d (addNat d p)))) ->
    substParamsCosD d (idVarsPrefix (addNat d p) []) (I.forgetCos cs) :~: I.forgetCos cs
substParamsIdCos _ _ [] = Refl
substParamsIdCos d p (x : xs) = case substParamsIdCo d p x of
    Refl -> case substParamsIdCos d p xs of
        Refl -> Refl

-- | Identity parameter substitution on a scoped representational coercion.
substParamsIdRCo ::
    foreach (d :: Nat) (p :: Nat) (rco :: I.RCo (I.Bounds d (addNat d p))) ->
    substParamsRCoD d (idVarsPrefix (addNat d p) []) (I.forgetRCo rco) :~: I.forgetRCo rco
substParamsIdRCo d _ (I.RCoVar i) = case ltNatFin d i of
    Refl -> Refl
substParamsIdRCo d p (I.RCoRefl x0) = case substParamsIdTy d p x0 of
    Refl -> Refl
substParamsIdRCo d p (I.RCoReplay x0 x1 x2 x3) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdTy d p x1 of
        Refl -> case substParamsIdE d p x2 of
            Refl -> case substParamsIdE d p x3 of
                Refl -> Refl
substParamsIdRCo d p (I.RCoPackPush x0 x1 x2 x3) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdTy d p x1 of
        Refl -> case substParamsIdE d p x2 of
            Refl -> case substParamsIdRCo d p x3 of
                Refl -> Refl
substParamsIdRCo d p (I.RCoSym x0) = case substParamsIdRCo d p x0 of
    Refl -> Refl
substParamsIdRCo d p (I.RCoTrans x0 x1) = case substParamsIdRCo d p x0 of
    Refl -> case substParamsIdRCo d p x1 of
        Refl -> Refl
substParamsIdRCo d p (I.RCoSub x0) = case substParamsIdCo d p x0 of
    Refl -> Refl
substParamsIdRCo d p (I.RCoNew _ x1) = case substParamsIdTys d p x1 of
    Refl -> Refl
substParamsIdRCo d p (I.RCoArr _ x0 x1 x2 x3) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdCo d p x1 of
        Refl -> case substParamsIdRCo d p x2 of
            Refl -> case substParamsIdRCo d p x3 of
                Refl -> Refl
substParamsIdRCo d p (I.RCoAll _ x0 x1 x2) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdK d p x1 of
        Refl -> case substParamsIdRCo (Succ d) p x2 of
            Refl -> Refl
substParamsIdRCo d p (I.RCoAllD _ x0 x1 x2) = case substParamsIdCo d p x0 of
    Refl -> case substParamsIdKCo d p x1 of
        Refl -> case substParamsIdRCo (Succ d) p x2 of
            Refl -> Refl
substParamsIdRCo d p (I.RCoExists _ x1) = case substParamsIdRCo d p x1 of
    Refl -> Refl
substParamsIdRCo d p (I.RCoPi _ _ _ x2 x3 x4) = case substParamsIdTy d p x2 of
    Refl -> case substParamsIdTy d p x3 of
        Refl -> case substParamsIdRCo (Succ d) p x4 of
            Refl -> Refl
substParamsIdRCo d p (I.RCoPiD _ _ _ x2 x3 x4) = case substParamsIdCo d p x2 of
    Refl -> case substParamsIdCo d p x3 of
        Refl -> case substParamsIdRCo (Succ d) p x4 of
            Refl -> Refl
substParamsIdRCo d p (I.RCoCon _ x1) = case substParamsIdRArgs d p x1 of
    Refl -> Refl
substParamsIdRCo d p (I.RCoApp x0 x1) = case substParamsIdRCo d p x0 of
    Refl -> case substParamsIdCo d p x1 of
        Refl -> Refl
substParamsIdRCo d p (I.RCoDom x0) = case substParamsIdRCo d p x0 of
    Refl -> Refl
substParamsIdRCo d p (I.RCoCod x0) = case substParamsIdRCo d p x0 of
    Refl -> Refl
substParamsIdRCo d p (I.RCoInst x0 x1) = case substParamsIdRCo d p x0 of
    Refl -> case substParamsIdTy d p x1 of
        Refl -> Refl
substParamsIdRCo d p (I.RCoInstK x0 x1) = case substParamsIdRCo d p x0 of
    Refl -> case substParamsIdTy d p x1 of
        Refl -> Refl
substParamsIdRCo d p (I.RCoInstArr x0 x1) = case substParamsIdRCo d p x0 of
    Refl -> case substParamsIdTy d p x1 of
        Refl -> Refl
substParamsIdRCo d p (I.RCoFunDom x0) = case substParamsIdRCo d p x0 of
    Refl -> Refl
substParamsIdRCo d p (I.RCoFunInst x0 x1) = case substParamsIdRCo d p x0 of
    Refl -> case substParamsIdE d p x1 of
        Refl -> Refl
substParamsIdRCo d p (I.RCoPiDom x0) = case substParamsIdRCo d p x0 of
    Refl -> Refl
substParamsIdRCo d p (I.RCoInstR x0 x1) = case substParamsIdRCo d p x0 of
    Refl -> case substParamsIdE d p x1 of
        Refl -> Refl
substParamsIdRCo d p (I.RCoCoInst x0 x1) = case substParamsIdRCo d p x0 of
    Refl -> case substParamsIdCo d p x1 of
        Refl -> Refl
substParamsIdRCo d p (I.RCoRCoArrL x0) = case substParamsIdRCo d p x0 of
    Refl -> Refl
substParamsIdRCo d p (I.RCoRCoArrR x0) = case substParamsIdRCo d p x0 of
    Refl -> Refl
substParamsIdRCo d p (I.RCoRCoInst x0 x1) = case substParamsIdRCo d p x0 of
    Refl -> case substParamsIdRCo d p x1 of
        Refl -> Refl
substParamsIdRCo d p (I.RCoField _ _ x2 x3 x4 x5) = case substParamsIdTys d p x2 of
    Refl -> case substParamsIdRArgs d p x3 of
        Refl -> case substParamsIdEs d p x4 of
            Refl -> case substParamsIdRCo d p x5 of
                Refl -> Refl
substParamsIdRCo d p (I.RCoSoloField r) = case substParamsIdRCo d p r of
    Refl -> Refl
substParamsIdRCo d p (I.RCoSizeArr x0 x1) = case substParamsIdCo d p x0 of
    Refl -> case substParamsIdRCo d p x1 of
        Refl -> Refl
substParamsIdRCo d p (I.RCoSizeArrCod x0) = case substParamsIdRCo d p x0 of
    Refl -> Refl

-- | Identity parameter substitution on a scoped role argument.
substParamsIdRArg ::
    foreach (d :: Nat) (p :: Nat) (a :: I.RArg (I.Bounds d (addNat d p))) ->
    substParamsRArgD d (idVarsPrefix (addNat d p) []) (I.forgetRArg a) :~: I.forgetRArg a
substParamsIdRArg d p (I.RANom x0) = case substParamsIdCo d p x0 of
    Refl -> Refl
substParamsIdRArg d p (I.RARep x0) = case substParamsIdRCo d p x0 of
    Refl -> Refl
substParamsIdRArg d p (I.RAPhant x0 x1) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdTy d p x1 of
        Refl -> Refl
substParamsIdRArg d p (I.RASizeOrd x0) = case substParamsIdSizeOrd d p x0 of
    Refl -> Refl
substParamsIdRArg d p (I.RASizeSub x0) = case substParamsIdSizeSub d p x0 of
    Refl -> Refl

-- | Identity parameter substitution on scoped size ordering evidence.
substParamsIdSizeOrd ::
    foreach (d :: Nat) (p :: Nat) (ev :: I.SizeOrdEv (I.Bounds d (addNat d p))) ->
    substParamsSizeOrdD d (idVarsPrefix (addNat d p) []) (I.forgetSizeOrd ev) :~: I.forgetSizeOrd ev
substParamsIdSizeOrd d _ (I.SOrdVar i) = case ltNatFin d i of
    Refl -> Refl
substParamsIdSizeOrd d p (I.SOrdCast ev c1 c2) = case substParamsIdSizeOrd d p ev of
    Refl -> case substParamsIdCo d p c1 of
        Refl -> case substParamsIdCo d p c2 of
            Refl -> Refl
substParamsIdSizeOrd d p (I.SOrdReflLe _ i) = case substParamsIdTy d p i of
    Refl -> Refl
substParamsIdSizeOrd d p (I.SOrdZeroLe i) = case substParamsIdTy d p i of
    Refl -> Refl
substParamsIdSizeOrd d p (I.SOrdUpLt i) = case substParamsIdTy d p i of
    Refl -> Refl
substParamsIdSizeOrd d p (I.SOrdTransLe _ e1 e2) = case substParamsIdSizeOrd d p e1 of
    Refl -> case substParamsIdSizeOrd d p e2 of
        Refl -> Refl
substParamsIdSizeOrd d p (I.SOrdTransLt _ e1 e2) = case substParamsIdSizeOrd d p e1 of
    Refl -> case substParamsIdSizeOrd d p e2 of
        Refl -> Refl
substParamsIdSizeOrd d p (I.SOrdTransLtLe _ e1 e2) = case substParamsIdSizeOrd d p e1 of
    Refl -> case substParamsIdSizeOrd d p e2 of
        Refl -> Refl
substParamsIdSizeOrd d p (I.SOrdTransLeLt _ e1 e2) = case substParamsIdSizeOrd d p e1 of
    Refl -> case substParamsIdSizeOrd d p e2 of
        Refl -> Refl
substParamsIdSizeOrd d p (I.SOrdLtToLe e) = case substParamsIdSizeOrd d p e of
    Refl -> Refl
substParamsIdSizeOrd d p (I.SOrdUpMonoLe e) = case substParamsIdSizeOrd d p e of
    Refl -> Refl
substParamsIdSizeOrd d p (I.SOrdUpMonoLt e) = case substParamsIdSizeOrd d p e of
    Refl -> Refl
substParamsIdSizeOrd d p (I.SOrdLtUp e) = case substParamsIdSizeOrd d p e of
    Refl -> Refl
substParamsIdSizeOrd d p (I.SOrdUpLe e) = case substParamsIdSizeOrd d p e of
    Refl -> Refl
substParamsIdSizeOrd d p (I.SOrdMaxL i j) = case substParamsIdTy d p i of
    Refl -> case substParamsIdTy d p j of
        Refl -> Refl
substParamsIdSizeOrd d p (I.SOrdMaxR i j) = case substParamsIdTy d p i of
    Refl -> case substParamsIdTy d p j of
        Refl -> Refl
substParamsIdSizeOrd d p (I.SOrdMaxLubLe e1 e2) = case substParamsIdSizeOrd d p e1 of
    Refl -> case substParamsIdSizeOrd d p e2 of
        Refl -> Refl
substParamsIdSizeOrd d p (I.SOrdMaxLubLt _ e1 e2) = case substParamsIdSizeOrd d p e1 of
    Refl -> case substParamsIdSizeOrd d p e2 of
        Refl -> Refl
substParamsIdSizeOrd d p (I.SOrdFinInf i) = case substParamsIdTy d p i of
    Refl -> Refl
substParamsIdSizeOrd d p (I.SOrdLeInf i) = case substParamsIdTy d p i of
    Refl -> Refl
substParamsIdSizeOrd d p (I.SOrdExtZeroLe i) = case substParamsIdTy d p i of
    Refl -> Refl
substParamsIdSizeOrd d p (I.SOrdFinMonoLe e) = case substParamsIdSizeOrd d p e of
    Refl -> Refl
substParamsIdSizeOrd d p (I.SOrdFinUnpackLe e) = case substParamsIdSizeOrd d p e of
    Refl -> Refl
substParamsIdSizeOrd d p (I.SOrdFinLt e) = case substParamsIdSizeOrd d p e of
    Refl -> Refl
substParamsIdSizeOrd d p (I.SOrdFinUnpackLt e) = case substParamsIdSizeOrd d p e of
    Refl -> Refl
substParamsIdSizeOrd d p (I.SOrdExtLtToLe e) = case substParamsIdSizeOrd d p e of
    Refl -> Refl
substParamsIdSizeOrd d p (I.SOrdExtUpLe e) = case substParamsIdSizeOrd d p e of
    Refl -> Refl
substParamsIdSizeOrd d p (I.SOrdExtLtToUpLe e) = case substParamsIdSizeOrd d p e of
    Refl -> Refl
substParamsIdSizeOrd d p (I.SOrdExtMaxLubLe e1 e2) = case substParamsIdSizeOrd d p e1 of
    Refl -> case substParamsIdSizeOrd d p e2 of
        Refl -> Refl

-- | Identity parameter substitution on scoped size subtyping evidence.
substParamsIdSizeSub ::
    foreach (d :: Nat) (p :: Nat) (sc :: I.SizeSubEv (I.Bounds d (addNat d p))) ->
    substParamsSizeSubD d (idVarsPrefix (addNat d p) []) (I.forgetSizeSub sc) :~: I.forgetSizeSub sc
substParamsIdSizeSub d _ (I.SSubVar i) = case ltNatFin d i of
    Refl -> Refl
substParamsIdSizeSub d p (I.SubCast ev co) = case substParamsIdSizeSub d p ev of
    Refl -> case substParamsIdCo d p co of
        Refl -> Refl
substParamsIdSizeSub d p (I.SubRefl t) = case substParamsIdTy d p t of
    Refl -> Refl
substParamsIdSizeSub d p (I.SubTrans s1 s2) = case substParamsIdSizeSub d p s1 of
    Refl -> case substParamsIdSizeSub d p s2 of
        Refl -> Refl
substParamsIdSizeSub d p (I.SubFun _ mf mp s1 s2) = case substParamsIdTy d p mf of
    Refl -> case substParamsIdTy d p mp of
        Refl -> case substParamsIdSizeSub d p s1 of
            Refl -> case substParamsIdSizeSub d p s2 of
                Refl -> Refl
substParamsIdSizeSub d p (I.SubDelay _ i j f g le pw) = case substParamsIdTy d p i of
    Refl -> case substParamsIdTy d p j of
        Refl -> case substParamsIdTy d p f of
            Refl -> case substParamsIdTy d p g of
                Refl -> case substParamsIdSizeOrd d p le of
                    Refl -> case substParamsIdSizeSub (Succ (Succ d)) p pw of
                        Refl -> Refl

-- | Identity parameter substitution on a list of scoped role arguments.
substParamsIdRArgs ::
    foreach (d :: Nat) (p :: Nat) (as :: List (I.RArg (I.Bounds d (addNat d p)))) ->
    substParamsRArgsD d (idVarsPrefix (addNat d p) []) (I.forgetRArgs as) :~: I.forgetRArgs as
substParamsIdRArgs _ _ [] = Refl
substParamsIdRArgs d p (x : xs) = case substParamsIdRArg d p x of
    Refl -> case substParamsIdRArgs d p xs of
        Refl -> Refl

-- | Identity parameter substitution on a scoped sub-multiplicity coercion.
substParamsIdSubMultCo ::
    foreach (d :: Nat) (p :: Nat) (sc :: I.SubMultCo (I.Bounds d (addNat d p))) ->
    substParamsSubMultCoD d (idVarsPrefix (addNat d p) []) (I.forgetSubMultCo sc) :~: I.forgetSubMultCo sc
substParamsIdSubMultCo d p (I.SMCoRefl x0) = case substParamsIdTy d p x0 of
    Refl -> Refl
substParamsIdSubMultCo d p (I.SMCoOne _ x0 x1 x2 x3) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdTy d p x1 of
        Refl -> case substParamsIdTy d p x2 of
            Refl -> case substParamsIdTy d p x3 of
                Refl -> Refl
substParamsIdSubMultCo d p (I.SMCoArr _ x0 x1 x2 x3) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdTy d p x1 of
        Refl -> case substParamsIdSubMultCo d p x2 of
            Refl -> case substParamsIdSubMultCo d p x3 of
                Refl -> Refl
substParamsIdSubMultCo d p (I.SMCoAll _ x0 x1 x2) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdK d p x1 of
        Refl -> case substParamsIdSubMultCo (Succ d) p x2 of
            Refl -> Refl
substParamsIdSubMultCo d p (I.SMCoPi _ _ x1 x2 x3) = case substParamsIdTy d p x1 of
    Refl -> case substParamsIdTy d p x2 of
        Refl -> case substParamsIdSubMultCo (Succ d) p x3 of
            Refl -> Refl
substParamsIdSubMultCo d p (I.SMCoTrans x0 x1) = case substParamsIdSubMultCo d p x0 of
    Refl -> case substParamsIdSubMultCo d p x1 of
        Refl -> Refl

-- | Identity parameter substitution on a scoped expression.
substParamsIdE ::
    foreach (d :: Nat) (p :: Nat) (e :: I.Expr (I.Bounds d (addNat d p))) ->
    substParamsED d (idVarsPrefix (addNat d p) []) (I.forgetE e) :~: I.forgetE e
substParamsIdE d p (I.EVar i) = case argTyIdPrefix (addNat d p) i of
    Refl -> Refl
substParamsIdE _ _ (I.EMatch _) = Refl
substParamsIdE _ _ I.EMultOne = Refl
substParamsIdE _ _ I.EMultMany = Refl
substParamsIdE d p (I.EMultMul x0 x1) = case substParamsIdE d p x0 of
    Refl -> case substParamsIdE d p x1 of
        Refl -> Refl
substParamsIdE _ _ I.ESize0 = Refl
substParamsIdE d p (I.ESizeUp x0) = case substParamsIdE d p x0 of
    Refl -> Refl
substParamsIdE d p (I.ESizeMax x0 x1) = case substParamsIdE d p x0 of
    Refl -> case substParamsIdE d p x1 of
        Refl -> Refl
substParamsIdE d p (I.ESizeFin x0) = case substParamsIdE d p x0 of
    Refl -> Refl
substParamsIdE _ _ I.ESizeInfty = Refl
substParamsIdE d p (I.ELam _ x0 x1 x2) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdTy d p x1 of
        Refl -> case substParamsIdE (Succ d) p x2 of
            Refl -> Refl
substParamsIdE d p (I.ELamR _ _ x1 x2 x3) = case substParamsIdTy d p x1 of
    Refl -> case substParamsIdTy d p x2 of
        Refl -> case substParamsIdE (Succ d) p x3 of
            Refl -> Refl
substParamsIdE d p (I.EIntAdd _ x0 x1) = case substParamsIdE d p x0 of
    Refl -> case substParamsIdE d p x1 of
        Refl -> Refl
substParamsIdE d p (I.EApp x0 x1) = case substParamsIdE d p x0 of
    Refl -> case substParamsIdE d p x1 of
        Refl -> Refl
substParamsIdE d p (I.ETLam _ x0 x1) = case substParamsIdK d p x0 of
    Refl -> case substParamsIdE (Succ d) p x1 of
        Refl -> Refl
substParamsIdE d p (I.ETApp x0 x1) = case substParamsIdE d p x0 of
    Refl -> case substParamsIdTy d p x1 of
        Refl -> Refl
substParamsIdE d p (I.ECoLam x0 x1 x2) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdTy d p x1 of
        Refl -> case substParamsIdE (Succ d) p x2 of
            Refl -> Refl
substParamsIdE d p (I.ECoLamR x0 x1 x2) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdTy d p x1 of
        Refl -> case substParamsIdE (Succ d) p x2 of
            Refl -> Refl
substParamsIdE d p (I.EPack x0 x1 x2) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdTy d p x1 of
        Refl -> case substParamsIdE d p x2 of
            Refl -> Refl
substParamsIdE d p (I.EUnpack x0 x1 x2 x3 x4) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdTy d p x1 of
        Refl -> case substParamsIdE d p x2 of
            Refl -> case substParamsIdTy d p x3 of
                Refl -> case substParamsIdE (Succ (Succ d)) p x4 of
                    Refl -> Refl
substParamsIdE d p (I.EObservedCase x0 x1 x2 x3 x4) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdE d p x1 of
        Refl -> case substParamsIdE d p x2 of
            Refl -> case substParamsIdTy d p x3 of
                Refl -> case substParamsIdEs (Succ (Succ d)) p x4 of
                    Refl -> Refl
substParamsIdE d p (I.EObservedField x0 x1 x2) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdE d p x1 of
        Refl -> case substParamsIdE d p x2 of
            Refl -> Refl
substParamsIdE d p (I.EPrivateField x0 x1 x2) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdE d p x1 of
        Refl -> case substParamsIdE d p x2 of
            Refl -> Refl
substParamsIdE d p (I.EUnpackNested x0 x1 x2 x3) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdE d p x1 of
        Refl -> case substParamsIdTy d p x2 of
            Refl -> case substParamsIdEs (Succ (Succ d)) p x3 of
                Refl -> Refl
substParamsIdE d p (I.EUnpackCase x0 x1 x2 x3) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdE d p x1 of
        Refl -> case substParamsIdTy d p x2 of
            Refl -> case substParamsIdEs (Succ d) p x3 of
                Refl -> Refl
substParamsIdE d p (I.EUnpackPack x0 x1 x2 x3 x4) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdTy d p x1 of
        Refl -> case substParamsIdTy d p x2 of
            Refl -> case substParamsIdE d p x3 of
                Refl -> case substParamsIdE (Succ (Succ d)) p x4 of
                    Refl -> Refl
substParamsIdE d p (I.ECoApp x0 x1) = case substParamsIdE d p x0 of
    Refl -> case substParamsIdCo d p x1 of
        Refl -> Refl
substParamsIdE d p (I.ECoAppR x0 x1) = case substParamsIdE d p x0 of
    Refl -> case substParamsIdRCo d p x1 of
        Refl -> Refl
substParamsIdE d p (I.ECast x0 x1) = case substParamsIdE d p x0 of
    Refl -> case substParamsIdCo d p x1 of
        Refl -> Refl
substParamsIdE d p (I.ECastR x0 x1) = case substParamsIdE d p x0 of
    Refl -> case substParamsIdRCo d p x1 of
        Refl -> Refl
substParamsIdE d p (I.ESubMult x0 x1) = case substParamsIdE d p x0 of
    Refl -> case substParamsIdSubMultCo d p x1 of
        Refl -> Refl
substParamsIdE d p (I.ESizeOrdLam x0 x1) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdE (Succ d) p x1 of
        Refl -> Refl
substParamsIdE d p (I.ESizeSubLam x0 x1 x2) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdTy d p x1 of
        Refl -> case substParamsIdE (Succ d) p x2 of
            Refl -> Refl
substParamsIdE d p (I.ESizeOrdApp x0 x1) = case substParamsIdE d p x0 of
    Refl -> case substParamsIdSizeOrd d p x1 of
        Refl -> Refl
substParamsIdE d p (I.ESizeSubApp x0 x1) = case substParamsIdE d p x0 of
    Refl -> case substParamsIdSizeSub d p x1 of
        Refl -> Refl
substParamsIdE d p (I.EDelay _ x0 x1 x2) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdTy d p x1 of
        Refl -> case substParamsIdE d p x2 of
            Refl -> Refl
substParamsIdE d p (I.EForce x0 x1 x2) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdSizeOrd d p x1 of
        Refl -> case substParamsIdE d p x2 of
            Refl -> Refl
substParamsIdE d p (I.ECoerceSize x0 x1) = case substParamsIdE d p x0 of
    Refl -> case substParamsIdSizeSub d p x1 of
        Refl -> Refl
substParamsIdE d p (I.ECon _ _ x2 _ x4 x5 x6) = case substParamsIdTys d p x2 of
    Refl -> case substParamsIdTys d p x4 of
        Refl -> case substParamsIdRArgs d p x5 of
            Refl -> case substParamsIdEs d p x6 of
                Refl -> Refl
substParamsIdE d p (I.ESolo e) = case substParamsIdE d p e of
    Refl -> Refl
substParamsIdE d p (I.ECaseSolo e arm) = case substParamsIdE d p e of
    Refl -> case substParamsIdE d p arm of
        Refl -> Refl
substParamsIdE d p (I.ECaseLit x0 x1 _ x3 x4) = case substParamsIdE d p x0 of
    Refl -> case substParamsIdTy d p x1 of
        Refl -> case substParamsIdEs (Succ d) p x3 of
            Refl -> case substParamsIdE (Succ d) p x4 of
                Refl -> Refl
substParamsIdE d p (I.ECase x0 x1 x2 x3) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdE d p x1 of
        Refl -> case substParamsIdTy d p x2 of
            Refl -> case substParamsIdEs d p x3 of
                Refl -> Refl
substParamsIdE d p (I.ECaseMatch x0 x1 x2 x3) = case substParamsIdE d p x0 of
    Refl -> case substParamsIdTy d p x1 of
        Refl -> case substParamsIdE d p x2 of
            Refl -> case substParamsIdE d p x3 of
                Refl -> Refl
substParamsIdE d p (I.ECaseR x0 x1 x2 x3 x4 x5) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdTy d p x1 of
        Refl -> case substParamsIdE d p x2 of
            Refl -> case substParamsIdCo d p x3 of
                Refl -> case substParamsIdTy d p x4 of
                    Refl -> case substParamsIdEs d p x5 of
                        Refl -> Refl
substParamsIdE d p (I.ELet x0 x1 x2 x3) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdTy d p x1 of
        Refl -> case substParamsIdE d p x2 of
            Refl -> case substParamsIdE (Succ d) p x3 of
                Refl -> Refl
substParamsIdE d p (I.EFix x0 x1) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdE (Succ d) p x1 of
        Refl -> Refl
substParamsIdE _ _ (I.ELit _) = Refl
substParamsIdE d p (I.ETy x0) = case substParamsIdTy d p x0 of
    Refl -> Refl
substParamsIdE d p (I.EAbsurd x0 x1) = case substParamsIdTy d p x0 of
    Refl -> case substParamsIdCo d p x1 of
        Refl -> Refl

-- | Identity parameter substitution on a list of scoped expressions.
substParamsIdEs ::
    foreach (d :: Nat) (p :: Nat) (es :: List (I.Expr (I.Bounds d (addNat d p)))) ->
    substParamsEsD d (idVarsPrefix (addNat d p) []) (I.forgetEs es) :~: I.forgetEs es
substParamsIdEs _ _ [] = Refl
substParamsIdEs d p (x : xs) = case substParamsIdE d p x of
    Refl -> case substParamsIdEs d p xs of
        Refl -> Refl

-- | Substituting @idEnv Zero p@ into a kind scoped in @Bounds Zero p@ is the identity.
substParamsIdZeroK ::
    foreach (p :: Nat) (k :: Kind) ->
    I.ImageK (I.Bounds Zero p) k ->
    substParamsKind (idEnv Zero p) k :~: k
substParamsIdZeroK p _ (I.ImageK (Is k0) Refl) = case idVarsPrefixEq p of
    Refl -> substParamsIdK Zero p k0

-- | Substituting @idEnv m p@ into a kind scoped in @Bounds Zero p@ shifts it @m@ times.
substParamsIdShiftK ::
    foreach (m :: Nat) (p :: Nat) (k :: Kind) ->
    I.ImageK (I.Bounds Zero p) k ->
    substParamsKind (idEnv m p) k :~: shiftKindN m k
substParamsIdShiftK Zero p k img = substParamsIdZeroK p k img
substParamsIdShiftK (Succ m) p k img = case substParamsIdShiftK m p k img of
    Refl -> case shiftParamsKindU Zero (idEnv m p) k of
        Refl -> case shiftIdEnv m p of
            Refl -> Refl
