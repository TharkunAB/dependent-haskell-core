{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | View connecting concrete scope-indexed syntax ("DHCore.Dep.Indexed.Syntax")
with the generic scope-indexed spine ("DHCore.Dep.Indexed.Desc").

See Note [Scope-indexed Desc transport] in "DHCore.Dep.Indexed.Desc".
-}
module DHCore.Dep.Indexed.View where

import DHCore.Dep.Desc (Arg4 (..), Tm4 (..), VarSort (..))
import DHCore.Dep.Indexed.Desc (
    SArg4 (..),
    SImage4 (..),
    SImages4 (..),
    STm4 (..),
    forgetArg4 (..),
    forgetArgs4 (..),
    forgetTm4 (..),
    forgetTms4 (..),
    sshiftTm4 (..),
    sshiftTms4 (..),
 )
import DHCore.Dep.Indexed.Syntax (
    Co (..),
    Expr (..),
    ImageCo (..),
    ImageCos (..),
    ImageE (..),
    ImageEs (..),
    ImageK (..),
    ImageKCo (..),
    ImageRArg (..),
    ImageRArgs (..),
    ImageRCo (..),
    ImageSizeOrd (..),
    ImageSizeSub (..),
    ImageSubMultCo (..),
    ImageTy (..),
    ImageTys (..),
    KCo (..),
    Kind (..),
    RArg (..),
    RCo (..),
    Scope (..),
    SizeOrdEv (..),
    SizeSubEv (..),
    SubMultCo (..),
    Ty (..),
    forgetCo (..),
    forgetCos (..),
    forgetE (..),
    forgetEs (..),
    forgetK (..),
    forgetKCo (..),
    forgetRArg (..),
    forgetRArgs (..),
    forgetRCo (..),
    forgetSizeOrd (..),
    forgetSizeSub (..),
    forgetSubMultCo (..),
    forgetTy (..),
    forgetTys (..),
 )
import DHCore.Dep.Prim
import DHCore.Dep.Sig (Is (..))
import qualified DHCore.Dep.Syntax as R
import DHCore.Dep.Syntax.Desc (
    SynTag (..),
    toDescCo (..),
    toDescCos (..),
    toDescE (..),
    toDescEs (..),
    toDescK (..),
    toDescKCo (..),
    toDescRArg (..),
    toDescRArgs (..),
    toDescRCo (..),
    toDescSizeOrd (..),
    toDescSizeSub (..),
    toDescSubMultCo (..),
    toDescTy (..),
    toDescTys (..),
 )
import Data.Fin.Dependent (Fin (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Embed scoped 'Kind' into 'STm4'.
toSDescK :: forall {s :: Scope}. Kind s -> STm4 SynTag s
toSDescK KType = SDCon SKType []
toSDescK (KUnboxed x0) = SDCon (SKUnboxed x0) []
toSDescK (KTy x0) = SDCon SKTy (SAOne (toSDescTy x0) : [])
toSDescK (KFun x0 x1 x2) = SDCon SKFun (SAOne (toSDescTy x0) : SAOne (toSDescK x1) : SAUnder (SAOne (toSDescK x2)) : [])
toSDescK (KCoFun x0 x1 x2) = SDCon SKCoFun (SAOne (toSDescTy x0) : SAOne (toSDescTy x1) : SAUnder (SAOne (toSDescK x2)) : [])

-- | Embed scoped 'Ty' into 'STm4'.
toSDescTy :: forall {s :: Scope}. Ty s -> STm4 SynTag s
toSDescTy (TVar i) = SDVarTy i
toSDescTy TMatchability = SDCon STMatchability []
toSDescTy TMultiplicity = SDCon STMultiplicity []
toSDescTy TMultOne = SDCon STMultOne []
toSDescTy TMultMany = SDCon STMultMany []
toSDescTy (TMultMul x0 x1) = SDCon STMultMul (SAOne (toSDescTy x0) : SAOne (toSDescTy x1) : [])
toSDescTy TSize = SDCon STSize []
toSDescTy TExtSize = SDCon STExtSize []
toSDescTy TSize0 = SDCon STSize0 []
toSDescTy (TSizeUp x0) = SDCon STSizeUp (SAOne (toSDescTy x0) : [])
toSDescTy (TSolo x0) = SDCon STSolo (SAOne (toSDescTy x0) : [])
toSDescTy (TSizeMax x0 x1) = SDCon STSizeMax (SAOne (toSDescTy x0) : SAOne (toSDescTy x1) : [])
toSDescTy (TSizeFin x0) = SDCon STSizeFin (SAOne (toSDescTy x0) : [])
toSDescTy TSizeInfty = SDCon STSizeInfty []
toSDescTy (TSizeLt s x0 x1) = SDCon (STSizeLt s) (SAOne (toSDescTy x0) : SAOne (toSDescTy x1) : [])
toSDescTy (TSizeLe s x0 x1) = SDCon (STSizeLe s) (SAOne (toSDescTy x0) : SAOne (toSDescTy x1) : [])
toSDescTy (TSizeSub x0 x1) = SDCon STSizeSub (SAOne (toSDescTy x0) : SAOne (toSDescTy x1) : [])
toSDescTy (TDelayed s x0 x1) = SDCon (STDelayed s) (SAOne (toSDescTy x0) : SAOne (toSDescTy x1) : [])
toSDescTy (TSizeArr x0 x1) = SDCon STSizeArr (SAOne (toSDescTy x0) : SAOne (toSDescTy x1) : [])
toSDescTy (THidden x0) = SDCon STHidden (SAOne (toSDescE x0) : [])
toSDescTy (TArr tm x0 x1 x2 x3) = SDCon (STArr tm) (SAOne (toSDescTy x0) : SAOne (toSDescTy x1) : SAOne (toSDescTy x2) : SAOne (toSDescTy x3) : [])
toSDescTy (TAll tm x0 x1 x2) = SDCon (STAll tm) (SAOne (toSDescTy x0) : SAOne (toSDescK x1) : SAUnder (SAOne (toSDescTy x2)) : [])
toSDescTy (TExists x0 x1 x2) = SDCon (STExists x0) (SAOne (toSDescK x1) : SAUnder (SAOne (toSDescTy x2)) : [])
toSDescTy (TPi tm x0 x1 x2 x3) = SDCon (STPi tm x0) (SAOne (toSDescTy x1) : SAOne (toSDescTy x2) : SAUnder (SAOne (toSDescTy x3)) : [])
toSDescTy (TCoArr x0 x1 x2) = SDCon STCoArr (SAOne (toSDescTy x0) : SAOne (toSDescTy x1) : SAUnder (SAOne (toSDescTy x2)) : [])
toSDescTy (TCoArrR x0 x1 x2) = SDCon STCoArrR (SAOne (toSDescTy x0) : SAOne (toSDescTy x1) : SAUnder (SAOne (toSDescTy x2)) : [])
toSDescTy (TCon x0) = SDCon (STCon x0) []
toSDescTy (TFam x0 x1) = SDCon (STFam x0) (SAMany (toSDescTys x1) : [])
toSDescTy (TPrim x0) = SDCon (STPrim x0) []
toSDescTy (TApp x0 x1) = SDCon STApp (SAOne (toSDescTy x0) : SAOne (toSDescTy x1) : [])
toSDescTy (TCast x0 x1) = SDCon STCast (SAOne (toSDescTy x0) : SAOne (toSDescKCo x1) : [])
toSDescTy (TCApp x0 x1) = SDCon STCApp (SAOne (toSDescTy x0) : SAOne (toSDescCo x1) : [])
toSDescTy (TPro x0 x1 x2 x3) = SDCon (STPro x0 x1) (SAMany (toSDescTys x2) : SAMany (toSDescTys x3) : [])
toSDescTy (TTm x0) = SDCon STTm (SAOne (toSDescE x0) : [])

-- | Embed scoped 'Co' into 'STm4'.
toSDescCo :: forall {s :: Scope}. Co s -> STm4 SynTag s
toSDescCo (CoVar i) = SDVarCo i
toSDescCo (CoRefl x0) = SDCon SCoRefl (SAOne (toSDescTy x0) : [])
toSDescCo (CoSym x0) = SDCon SCoSym (SAOne (toSDescCo x0) : [])
toSDescCo (CoTrans x0 x1) = SDCon SCoTrans (SAOne (toSDescCo x0) : SAOne (toSDescCo x1) : [])
toSDescCo (CoCon x0 x1) = SDCon (SCoCon x0) (SAMany (toSDescCos x1) : [])
toSDescCo (CoFamily x0 x1 x2 x3) = SDCon (SCoFamily x0 x1) (SAMany (toSDescTys x2) : SAMany (toSDescTys x3) : [])
toSDescCo (CoFamilyCong x0 x1) = SDCon (SCoFamilyCong x0) (SAMany (toSDescCos x1) : [])
toSDescCo (CoApp x0 x1) = SDCon SCoApp (SAOne (toSDescCo x0) : SAOne (toSDescCo x1) : [])
toSDescCo (CoCApp x0 x1 x2) = SDCon SCoCApp (SAOne (toSDescCo x0) : SAOne (toSDescCo x1) : SAOne (toSDescCo x2) : [])
toSDescCo (CoAppL x0) = SDCon SCoAppL (SAOne (toSDescCo x0) : [])
toSDescCo (CoAppR x0) = SDCon SCoAppR (SAOne (toSDescCo x0) : [])
toSDescCo (CoPro x0 x1 x2 x3) = SDCon (SCoPro x0 x1) (SAMany (toSDescTys x2) : SAMany (toSDescCos x3) : [])
toSDescCo (CoStep x0 x1) = SDCon SCoStep (SAOne (toSDescE x0) : SAOne (toSDescE x1) : [])
toSDescCo (CoNth x0 x1) = SDCon (SCoNth x0) (SAOne (toSDescCo x1) : [])
toSDescCo (CoCall x0 x1) = SDCon SCoCall (SAOne (toSDescE x0) : SAMany (toSDescCos x1) : [])
toSDescCo (CoFunExt d f g p) = SDCon (SCoFunExt d) (SAOne (toSDescTy f) : SAOne (toSDescTy g) : SAOne (toSDescE p) : [])
toSDescCo (CoCase x0 x1 x2 x3) = SDCon SCoCase (SAOne (toSDescTy x0) : SAOne (toSDescCo x1) : SAOne (toSDescCo x2) : SAMany (toSDescCos x3) : [])
toSDescCo (CoCaseR x0 x1 x2 x3 x4 x5 x6) = SDCon SCoCaseR (SAOne (toSDescTy x0) : SAOne (toSDescCo x1) : SAOne (toSDescCo x2) : SAOne (toSDescCo x3) : SAOne (toSDescCo x4) : SAOne (toSDescCo x5) : SAMany (toSDescCos x6) : [])
toSDescCo (CoFieldR x0 x1 x2 x3 x4 x5) = SDCon (SCoFieldR x0 x1) (SAMany (toSDescTys x2) : SAMany (toSDescRArgs x3) : SAMany (toSDescEs x4) : SAOne (toSDescRCo x5) : [])
toSDescCo (CoCoArrL x0) = SDCon SCoCoArrL (SAOne (toSDescRCo x0) : [])
toSDescCo (CoCoArrR x0) = SDCon SCoCoArrR (SAOne (toSDescRCo x0) : [])
toSDescCo (CoKindDom x0) = SDCon SCoKindDom (SAOne (toSDescKCo x0) : [])
toSDescCo (CoMultMul x0 x1) = SDCon SCoMultMul (SAOne (toSDescCo x0) : SAOne (toSDescCo x1) : [])
toSDescCo (CoSelMult x0) = SDCon SCoSelMult (SAOne (toSDescCo x0) : [])
toSDescCo (CoSelMultR x0) = SDCon SCoSelMultR (SAOne (toSDescRCo x0) : [])
toSDescCo (CoSizeUp x0) = SDCon SCoSizeUp (SAOne (toSDescCo x0) : [])
toSDescCo (CoSizeUpDom x0) = SDCon SCoSizeUpDom (SAOne (toSDescCo x0) : [])
toSDescCo (CoSizeMax x0 x1) = SDCon SCoSizeMax (SAOne (toSDescCo x0) : SAOne (toSDescCo x1) : [])
toSDescCo (CoSizeFin x0) = SDCon SCoSizeFin (SAOne (toSDescCo x0) : [])
toSDescCo (CoSizeFinDom x0) = SDCon SCoSizeFinDom (SAOne (toSDescCo x0) : [])
toSDescCo (CoSizeLt s x0 x1) = SDCon (SCoSizeLt s) (SAOne (toSDescCo x0) : SAOne (toSDescCo x1) : [])
toSDescCo (CoSizeLe s x0 x1) = SDCon (SCoSizeLe s) (SAOne (toSDescCo x0) : SAOne (toSDescCo x1) : [])
toSDescCo (CoSizeOrdL x0) = SDCon SCoSizeOrdL (SAOne (toSDescCo x0) : [])
toSDescCo (CoSizeOrdR x0) = SDCon SCoSizeOrdR (SAOne (toSDescCo x0) : [])
toSDescCo (CoSizeSub x0 x1) = SDCon SCoSizeSub (SAOne (toSDescCo x0) : SAOne (toSDescCo x1) : [])
toSDescCo (CoSizeSubL x0) = SDCon SCoSizeSubL (SAOne (toSDescCo x0) : [])
toSDescCo (CoSizeSubR x0) = SDCon SCoSizeSubR (SAOne (toSDescCo x0) : [])
toSDescCo (CoDelayed s x0 x1) = SDCon (SCoDelayed s) (SAOne (toSDescCo x0) : SAOne (toSDescCo x1) : [])
toSDescCo (CoDelayedSize x0) = SDCon SCoDelayedSize (SAOne (toSDescRCo x0) : [])
toSDescCo (CoDelayedFn x0) = SDCon SCoDelayedFn (SAOne (toSDescRCo x0) : [])
toSDescCo (CoSizeArr x0 x1) = SDCon SCoSizeArr (SAOne (toSDescCo x0) : SAOne (toSDescCo x1) : [])
toSDescCo (CoSizeArrDom x0) = SDCon SCoSizeArrDom (SAOne (toSDescRCo x0) : [])
toSDescCo (CoSizeArrCod x0) = SDCon SCoSizeArrCod (SAOne (toSDescCo x0) : [])
toSDescCo (CoArr tm x0 x1 x2 x3) = SDCon (SCoArr tm) (SAOne (toSDescTy x0) : SAOne (toSDescCo x1) : SAOne (toSDescCo x2) : SAOne (toSDescCo x3) : [])
toSDescCo (CoAll tm x0 x1 x2) = SDCon (SCoAll tm) (SAOne (toSDescTy x0) : SAOne (toSDescK x1) : SAUnder (SAOne (toSDescCo x2)) : [])
toSDescCo (CoAllD tm x0 x1 x2) = SDCon (SCoAllD tm) (SAOne (toSDescCo x0) : SAOne (toSDescKCo x1) : SAUnder (SAOne (toSDescCo x2)) : [])
toSDescCo (CoExists x0 x1) = SDCon (SCoExists x0) (SAOne (toSDescCo x1) : [])
toSDescCo (CoPi tm x0 x1 x2 x3 x4) = SDCon (SCoPi tm x0 x1) (SAOne (toSDescTy x2) : SAOne (toSDescTy x3) : SAUnder (SAOne (toSDescCo x4)) : [])
toSDescCo (CoPiD tm x0 x1 x2 x3 x4) = SDCon (SCoPiD tm x0 x1) (SAOne (toSDescCo x2) : SAOne (toSDescCo x3) : SAUnder (SAOne (toSDescCo x4)) : [])
toSDescCo (CoCoArr x0 x1 x2) = SDCon SCoCoArr (SAOne (toSDescCo x0) : SAOne (toSDescCo x1) : SAUnder (SAOne (toSDescCo x2)) : [])
toSDescCo (CoPiDom x0) = SDCon SCoPiDom (SAOne (toSDescCo x0) : [])
toSDescCo (CoDom x0) = SDCon SCoDom (SAOne (toSDescCo x0) : [])
toSDescCo (CoCod x0) = SDCon SCoCod (SAOne (toSDescCo x0) : [])
toSDescCo (CoInst x0 x1) = SDCon SCoInst (SAOne (toSDescCo x0) : SAOne (toSDescCo x1) : [])
toSDescCo (CoInstR x0 x1) = SDCon SCoInstR (SAOne (toSDescCo x0) : SAOne (toSDescCo x1) : [])
toSDescCo (CoCoInst x0 x1 x2) = SDCon SCoCoInst (SAOne (toSDescCo x0) : SAOne (toSDescCo x1) : SAOne (toSDescCo x2) : [])
toSDescCo (CoGRefl x0 x1) = SDCon SCoGRefl (SAOne (toSDescTy x0) : SAOne (toSDescCo x1) : [])
toSDescCo (CoGReflFun x0 x1) = SDCon SCoGReflFun (SAOne (toSDescTy x0) : SAOne (toSDescKCo x1) : [])
toSDescCo (CoLam tm x0 x1 x2) = SDCon (SCoLam tm) (SAOne (toSDescTy x0) : SAOne (toSDescCo x1) : SAUnder (SAOne (toSDescCo x2)) : [])
toSDescCo (CoLamR tm x0 x1 x2 x3 x4) = SDCon (SCoLamR tm x0 x1) (SAOne (toSDescTy x2) : SAOne (toSDescCo x3) : SAUnder (SAOne (toSDescCo x4)) : [])
toSDescCo (CoTLam tm x0 x1) = SDCon (SCoTLam tm) (SAOne (toSDescKCo x0) : SAUnder (SAOne (toSDescCo x1)) : [])
toSDescCo (CoCoLam x0 x1 x2) = SDCon SCoCoLam (SAOne (toSDescCo x0) : SAOne (toSDescCo x1) : SAUnder (SAOne (toSDescCo x2)) : [])
toSDescCo (CoFix x0 x1) = SDCon SCoFix (SAOne (toSDescCo x0) : SAUnder (SAOne (toSDescCo x1)) : [])
toSDescCo (CoLet x0 x1 x2 x3) = SDCon SCoLet (SAOne (toSDescTy x0) : SAOne (toSDescCo x1) : SAOne (toSDescCo x2) : SAUnder (SAOne (toSDescCo x3)) : [])
toSDescCo (CoAbsurd x0 x1 x2) = SDCon SCoAbsurd (SAOne (toSDescCo x0) : SAOne (toSDescCo x1) : SAOne (toSDescCo x2) : [])

-- | Embed scoped 'KCo' into 'STm4'.
toSDescKCo :: forall {s :: Scope}. KCo s -> STm4 SynTag s
toSDescKCo (KCoRefl x0) = SDCon SKCoRefl (SAOne (toSDescK x0) : [])
toSDescKCo (KCoSym x0) = SDCon SKCoSym (SAOne (toSDescKCo x0) : [])
toSDescKCo (KCoTrans x0 x1) = SDCon SKCoTrans (SAOne (toSDescKCo x0) : SAOne (toSDescKCo x1) : [])
toSDescKCo (KCoTy x0) = SDCon SKCoTy (SAOne (toSDescCo x0) : [])
toSDescKCo (KCoFunK x0 x1 x2) = SDCon SKCoFunK (SAOne (toSDescCo x0) : SAOne (toSDescKCo x1) : SAUnder (SAOne (toSDescKCo x2)) : [])
toSDescKCo (KCoCoFun x0 x1 x2) = SDCon SKCoCoFun (SAOne (toSDescCo x0) : SAOne (toSDescCo x1) : SAUnder (SAOne (toSDescKCo x2)) : [])
toSDescKCo (KCoAllDom x0) = SDCon SKCoAllDom (SAOne (toSDescRCo x0) : [])

-- | Embed scoped 'RCo' into 'STm4'.
toSDescRCo :: forall {s :: Scope}. RCo s -> STm4 SynTag s
toSDescRCo (RCoVar i) = SDVarRCo i
toSDescRCo (RCoRefl x0) = SDCon SRCoRefl (SAOne (toSDescTy x0) : [])
toSDescRCo (RCoReplay x0 x1 x2 x3) = SDCon SRCoReplay (SAOne (toSDescTy x0) : SAOne (toSDescTy x1) : SAOne (toSDescE x2) : SAOne (toSDescE x3) : [])
toSDescRCo (RCoPackPush x0 x1 x2 x3) = SDCon SRCoPackPush (SAOne (toSDescTy x0) : SAOne (toSDescTy x1) : SAOne (toSDescE x2) : SAOne (toSDescRCo x3) : [])
toSDescRCo (RCoSym x0) = SDCon SRCoSym (SAOne (toSDescRCo x0) : [])
toSDescRCo (RCoTrans x0 x1) = SDCon SRCoTrans (SAOne (toSDescRCo x0) : SAOne (toSDescRCo x1) : [])
toSDescRCo (RCoSub x0) = SDCon SRCoSub (SAOne (toSDescCo x0) : [])
toSDescRCo (RCoNew x0 x1) = SDCon (SRCoNew x0) (SAMany (toSDescTys x1) : [])
toSDescRCo (RCoArr tm x0 x1 x2 x3) = SDCon (SRCoArr tm) (SAOne (toSDescTy x0) : SAOne (toSDescCo x1) : SAOne (toSDescRCo x2) : SAOne (toSDescRCo x3) : [])
toSDescRCo (RCoAll tm x0 x1 x2) = SDCon (SRCoAll tm) (SAOne (toSDescTy x0) : SAOne (toSDescK x1) : SAUnder (SAOne (toSDescRCo x2)) : [])
toSDescRCo (RCoAllD tm x0 x1 x2) = SDCon (SRCoAllD tm) (SAOne (toSDescCo x0) : SAOne (toSDescKCo x1) : SAUnder (SAOne (toSDescRCo x2)) : [])
toSDescRCo (RCoExists x0 x1) = SDCon (SRCoExists x0) (SAOne (toSDescRCo x1) : [])
toSDescRCo (RCoPi tm x0 x1 x2 x3 x4) = SDCon (SRCoPi tm x0 x1) (SAOne (toSDescTy x2) : SAOne (toSDescTy x3) : SAUnder (SAOne (toSDescRCo x4)) : [])
toSDescRCo (RCoPiD tm x0 x1 x2 x3 x4) = SDCon (SRCoPiD tm x0 x1) (SAOne (toSDescCo x2) : SAOne (toSDescCo x3) : SAUnder (SAOne (toSDescRCo x4)) : [])
toSDescRCo (RCoCon x0 x1) = SDCon (SRCoCon x0) (SAMany (toSDescRArgs x1) : [])
toSDescRCo (RCoApp x0 x1) = SDCon SRCoApp (SAOne (toSDescRCo x0) : SAOne (toSDescCo x1) : [])
toSDescRCo (RCoDom x0) = SDCon SRCoDom (SAOne (toSDescRCo x0) : [])
toSDescRCo (RCoSoloField x0) = SDCon SRCoSoloField (SAOne (toSDescRCo x0) : [])
toSDescRCo (RCoCod x0) = SDCon SRCoCod (SAOne (toSDescRCo x0) : [])
toSDescRCo (RCoInst x0 x1) = SDCon SRCoInst (SAOne (toSDescRCo x0) : SAOne (toSDescTy x1) : [])
toSDescRCo (RCoInstK x0 x1) = SDCon SRCoInstK (SAOne (toSDescRCo x0) : SAOne (toSDescTy x1) : [])
toSDescRCo (RCoInstArr x0 x1) = SDCon SRCoInstArr (SAOne (toSDescRCo x0) : SAOne (toSDescTy x1) : [])
toSDescRCo (RCoFunDom x0) = SDCon SRCoFunDom (SAOne (toSDescRCo x0) : [])
toSDescRCo (RCoFunInst x0 x1) = SDCon SRCoFunInst (SAOne (toSDescRCo x0) : SAOne (toSDescE x1) : [])
toSDescRCo (RCoPiDom x0) = SDCon SRCoPiDom (SAOne (toSDescRCo x0) : [])
toSDescRCo (RCoInstR x0 x1) = SDCon SRCoInstR (SAOne (toSDescRCo x0) : SAOne (toSDescE x1) : [])
toSDescRCo (RCoCoInst x0 x1) = SDCon SRCoCoInst (SAOne (toSDescRCo x0) : SAOne (toSDescCo x1) : [])
toSDescRCo (RCoRCoArrL x0) = SDCon SRCoRCoArrL (SAOne (toSDescRCo x0) : [])
toSDescRCo (RCoRCoArrR x0) = SDCon SRCoRCoArrR (SAOne (toSDescRCo x0) : [])
toSDescRCo (RCoRCoInst x0 x1) = SDCon SRCoRCoInst (SAOne (toSDescRCo x0) : SAOne (toSDescRCo x1) : [])
toSDescRCo (RCoField x0 x1 x2 x3 x4 x5) = SDCon (SRCoField x0 x1) (SAMany (toSDescTys x2) : SAMany (toSDescRArgs x3) : SAMany (toSDescEs x4) : SAOne (toSDescRCo x5) : [])
toSDescRCo (RCoSizeArr x0 x1) = SDCon SRCoSizeArr (SAOne (toSDescCo x0) : SAOne (toSDescRCo x1) : [])
toSDescRCo (RCoSizeArrCod x0) = SDCon SRCoSizeArrCod (SAOne (toSDescRCo x0) : [])

-- | Embed scoped 'RArg' into 'STm4'.
toSDescRArg :: forall {s :: Scope}. RArg s -> STm4 SynTag s
toSDescRArg (RANom x0) = SDCon SRANom (SAOne (toSDescCo x0) : [])
toSDescRArg (RARep x0) = SDCon SRARep (SAOne (toSDescRCo x0) : [])
toSDescRArg (RAPhant x0 x1) = SDCon SRAPhant (SAOne (toSDescTy x0) : SAOne (toSDescTy x1) : [])
toSDescRArg (RASizeOrd x0) = SDCon SRASizeOrd (SAOne (toSDescSizeOrd x0) : [])
toSDescRArg (RASizeSub x0) = SDCon SRASizeSub (SAOne (toSDescSizeSub x0) : [])

-- | Embed scoped 'SubMultCo' into 'STm4'.
toSDescSubMultCo :: forall {s :: Scope}. SubMultCo s -> STm4 SynTag s
toSDescSubMultCo (SMCoRefl x0) = SDCon SSMCoRefl (SAOne (toSDescTy x0) : [])
toSDescSubMultCo (SMCoOne tm x0 x1 x2 x3) = SDCon (SSMCoOne tm) (SAOne (toSDescTy x0) : SAOne (toSDescTy x1) : SAOne (toSDescTy x2) : SAOne (toSDescTy x3) : [])
toSDescSubMultCo (SMCoArr tm x0 x1 x2 x3) = SDCon (SSMCoArr tm) (SAOne (toSDescTy x0) : SAOne (toSDescTy x1) : SAOne (toSDescSubMultCo x2) : SAOne (toSDescSubMultCo x3) : [])
toSDescSubMultCo (SMCoAll tm x0 x1 x2) = SDCon (SSMCoAll tm) (SAOne (toSDescTy x0) : SAOne (toSDescK x1) : SAUnder (SAOne (toSDescSubMultCo x2)) : [])
toSDescSubMultCo (SMCoPi tm x0 x1 x2 x3) = SDCon (SSMCoPi tm x0) (SAOne (toSDescTy x1) : SAOne (toSDescTy x2) : SAUnder (SAOne (toSDescSubMultCo x3)) : [])
toSDescSubMultCo (SMCoTrans x0 x1) = SDCon SSMCoTrans (SAOne (toSDescSubMultCo x0) : SAOne (toSDescSubMultCo x1) : [])

-- | Embed scoped 'SizeOrdEv' into 'STm4'.
toSDescSizeOrd :: forall {s :: Scope}. SizeOrdEv s -> STm4 SynTag s
toSDescSizeOrd (SOrdVar i) = SDVarSizeOrd i
toSDescSizeOrd (SOrdCast x0 x1 x2) = SDCon SSOrdCast (SAOne (toSDescSizeOrd x0) : SAOne (toSDescCo x1) : SAOne (toSDescCo x2) : [])
toSDescSizeOrd (SOrdReflLe s x0) = SDCon (SSOrdReflLe s) (SAOne (toSDescTy x0) : [])
toSDescSizeOrd (SOrdZeroLe x0) = SDCon SSOrdZeroLe (SAOne (toSDescTy x0) : [])
toSDescSizeOrd (SOrdUpLt x0) = SDCon SSOrdUpLt (SAOne (toSDescTy x0) : [])
toSDescSizeOrd (SOrdTransLe s x0 x1) = SDCon (SSOrdTransLe s) (SAOne (toSDescSizeOrd x0) : SAOne (toSDescSizeOrd x1) : [])
toSDescSizeOrd (SOrdTransLt s x0 x1) = SDCon (SSOrdTransLt s) (SAOne (toSDescSizeOrd x0) : SAOne (toSDescSizeOrd x1) : [])
toSDescSizeOrd (SOrdTransLtLe s x0 x1) = SDCon (SSOrdTransLtLe s) (SAOne (toSDescSizeOrd x0) : SAOne (toSDescSizeOrd x1) : [])
toSDescSizeOrd (SOrdTransLeLt s x0 x1) = SDCon (SSOrdTransLeLt s) (SAOne (toSDescSizeOrd x0) : SAOne (toSDescSizeOrd x1) : [])
toSDescSizeOrd (SOrdLtToLe x0) = SDCon SSOrdLtToLe (SAOne (toSDescSizeOrd x0) : [])
toSDescSizeOrd (SOrdUpMonoLe x0) = SDCon SSOrdUpMonoLe (SAOne (toSDescSizeOrd x0) : [])
toSDescSizeOrd (SOrdUpMonoLt x0) = SDCon SSOrdUpMonoLt (SAOne (toSDescSizeOrd x0) : [])
toSDescSizeOrd (SOrdLtUp x0) = SDCon SSOrdLtUp (SAOne (toSDescSizeOrd x0) : [])
toSDescSizeOrd (SOrdUpLe x0) = SDCon SSOrdUpLe (SAOne (toSDescSizeOrd x0) : [])
toSDescSizeOrd (SOrdMaxL x0 x1) = SDCon SSOrdMaxL (SAOne (toSDescTy x0) : SAOne (toSDescTy x1) : [])
toSDescSizeOrd (SOrdMaxR x0 x1) = SDCon SSOrdMaxR (SAOne (toSDescTy x0) : SAOne (toSDescTy x1) : [])
toSDescSizeOrd (SOrdMaxLubLe x0 x1) = SDCon SSOrdMaxLubLe (SAOne (toSDescSizeOrd x0) : SAOne (toSDescSizeOrd x1) : [])
toSDescSizeOrd (SOrdMaxLubLt s x0 x1) = SDCon (SSOrdMaxLubLt s) (SAOne (toSDescSizeOrd x0) : SAOne (toSDescSizeOrd x1) : [])
toSDescSizeOrd (SOrdFinInf x0) = SDCon SSOrdFinInf (SAOne (toSDescTy x0) : [])
toSDescSizeOrd (SOrdLeInf x0) = SDCon SSOrdLeInf (SAOne (toSDescTy x0) : [])
toSDescSizeOrd (SOrdExtZeroLe x0) = SDCon SSOrdExtZeroLe (SAOne (toSDescTy x0) : [])
toSDescSizeOrd (SOrdFinMonoLe x0) = SDCon SSOrdFinMonoLe (SAOne (toSDescSizeOrd x0) : [])
toSDescSizeOrd (SOrdFinUnpackLe x0) = SDCon SSOrdFinUnpackLe (SAOne (toSDescSizeOrd x0) : [])
toSDescSizeOrd (SOrdFinLt x0) = SDCon SSOrdFinLt (SAOne (toSDescSizeOrd x0) : [])
toSDescSizeOrd (SOrdFinUnpackLt x0) = SDCon SSOrdFinUnpackLt (SAOne (toSDescSizeOrd x0) : [])
toSDescSizeOrd (SOrdExtLtToLe x0) = SDCon SSOrdExtLtToLe (SAOne (toSDescSizeOrd x0) : [])
toSDescSizeOrd (SOrdExtUpLe x0) = SDCon SSOrdExtUpLe (SAOne (toSDescSizeOrd x0) : [])
toSDescSizeOrd (SOrdExtLtToUpLe x0) = SDCon SSOrdExtLtToUpLe (SAOne (toSDescSizeOrd x0) : [])
toSDescSizeOrd (SOrdExtMaxLubLe x0 x1) = SDCon SSOrdExtMaxLubLe (SAOne (toSDescSizeOrd x0) : SAOne (toSDescSizeOrd x1) : [])

-- | Embed scoped 'SizeSubEv' into 'STm4'.
toSDescSizeSub :: forall {s :: Scope}. SizeSubEv s -> STm4 SynTag s
toSDescSizeSub (SSubVar i) = SDVarSizeSub i
toSDescSizeSub (SubCast x0 x1) = SDCon SSubCast (SAOne (toSDescSizeSub x0) : SAOne (toSDescCo x1) : [])
toSDescSizeSub (SubRefl x0) = SDCon SSubRefl (SAOne (toSDescTy x0) : [])
toSDescSizeSub (SubTrans x0 x1) = SDCon SSubTrans (SAOne (toSDescSizeSub x0) : SAOne (toSDescSizeSub x1) : [])
toSDescSizeSub (SubFun tm x0 x1 x2 x3) = SDCon (SSubFun tm) (SAOne (toSDescTy x0) : SAOne (toSDescTy x1) : SAOne (toSDescSizeSub x2) : SAOne (toSDescSizeSub x3) : [])
toSDescSizeSub (SubDelay s x0 x1 x2 x3 x4 x5) = SDCon (SSubDelay s) (SAOne (toSDescTy x0) : SAOne (toSDescTy x1) : SAOne (toSDescTy x2) : SAOne (toSDescTy x3) : SAOne (toSDescSizeOrd x4) : SAUnder (SAUnder (SAOne (toSDescSizeSub x5))) : [])

-- | Embed scoped 'Expr' into 'STm4'.
toSDescE :: forall {s :: Scope}. Expr s -> STm4 SynTag s
toSDescE (EVar i) = SDVarE i
toSDescE (EMatch x0) = SDCon (SEMatch x0) []
toSDescE EMultOne = SDCon SEMultOne []
toSDescE EMultMany = SDCon SEMultMany []
toSDescE (EMultMul x0 x1) = SDCon SEMultMul (SAOne (toSDescE x0) : SAOne (toSDescE x1) : [])
toSDescE ESize0 = SDCon SESize0 []
toSDescE (ESizeUp x0) = SDCon SESizeUp (SAOne (toSDescE x0) : [])
toSDescE (ESizeMax x0 x1) = SDCon SESizeMax (SAOne (toSDescE x0) : SAOne (toSDescE x1) : [])
toSDescE (ESizeFin x0) = SDCon SESizeFin (SAOne (toSDescE x0) : [])
toSDescE ESizeInfty = SDCon SESizeInfty []
toSDescE (ELam tm x0 x1 x2) = SDCon (SELam tm) (SAOne (toSDescTy x0) : SAOne (toSDescTy x1) : SAUnder (SAOne (toSDescE x2)) : [])
toSDescE (ELamR tm x0 x1 x2 x3) = SDCon (SELamR tm x0) (SAOne (toSDescTy x1) : SAOne (toSDescTy x2) : SAUnder (SAOne (toSDescE x3)) : [])
toSDescE (EIntAdd w a b) = SDCon (SEIntAdd w) (SAOne (toSDescE a) : SAOne (toSDescE b) : [])
toSDescE (ESolo e) = SDCon SESolo [SAOne (toSDescE e)]
toSDescE (ECaseSolo e arm) = SDCon SECaseSolo [SAOne (toSDescE e), SAOne (toSDescE arm)]
toSDescE (EApp x0 x1) = SDCon SEApp (SAOne (toSDescE x0) : SAOne (toSDescE x1) : [])
toSDescE (ETLam tm x0 x1) = SDCon (SETLam tm) (SAOne (toSDescK x0) : SAUnder (SAOne (toSDescE x1)) : [])
toSDescE (ETApp x0 x1) = SDCon SETApp (SAOne (toSDescE x0) : SAOne (toSDescTy x1) : [])
toSDescE (ECoLam x0 x1 x2) = SDCon SECoLam (SAOne (toSDescTy x0) : SAOne (toSDescTy x1) : SAUnder (SAOne (toSDescE x2)) : [])
toSDescE (ECoLamR x0 x1 x2) = SDCon SECoLamR (SAOne (toSDescTy x0) : SAOne (toSDescTy x1) : SAUnder (SAOne (toSDescE x2)) : [])
toSDescE (EPack x0 x1 x2) = SDCon SEPack (SAOne (toSDescTy x0) : SAOne (toSDescTy x1) : SAOne (toSDescE x2) : [])
toSDescE (EUnpack x0 x1 x2 x3 x4) = SDCon SEUnpack (SAOne (toSDescTy x0) : SAOne (toSDescTy x1) : SAOne (toSDescE x2) : SAOne (toSDescTy x3) : SAUnder (SAUnder (SAOne (toSDescE x4))) : [])
toSDescE (EObservedCase x0 x1 x2 x3 x4) = SDCon SEObservedCase (SAOne (toSDescTy x0) : SAOne (toSDescE x1) : SAOne (toSDescE x2) : SAOne (toSDescTy x3) : SAUnder (SAUnder (SAMany (toSDescEs x4))) : [])
toSDescE (EObservedField x0 x1 x2) = SDCon SEObservedField (SAOne (toSDescTy x0) : SAOne (toSDescE x1) : SAOne (toSDescE x2) : [])
toSDescE (EPrivateField x0 x1 x2) = SDCon SEPrivateField (SAOne (toSDescTy x0) : SAOne (toSDescE x1) : SAOne (toSDescE x2) : [])
toSDescE (EUnpackNested x0 x1 x2 x3) = SDCon SEUnpackNested (SAOne (toSDescTy x0) : SAOne (toSDescE x1) : SAOne (toSDescTy x2) : SAUnder (SAUnder (SAMany (toSDescEs x3))) : [])
toSDescE (EUnpackCase x0 x1 x2 x3) = SDCon SEUnpackCase (SAOne (toSDescTy x0) : SAOne (toSDescE x1) : SAOne (toSDescTy x2) : SAUnder (SAMany (toSDescEs x3)) : [])
toSDescE (EUnpackPack x0 x1 x2 x3 x4) = SDCon SEUnpackPack (SAOne (toSDescTy x0) : SAOne (toSDescTy x1) : SAOne (toSDescTy x2) : SAOne (toSDescE x3) : SAUnder (SAUnder (SAOne (toSDescE x4))) : [])
toSDescE (ECoApp x0 x1) = SDCon SECoApp (SAOne (toSDescE x0) : SAOne (toSDescCo x1) : [])
toSDescE (ECoAppR x0 x1) = SDCon SECoAppR (SAOne (toSDescE x0) : SAOne (toSDescRCo x1) : [])
toSDescE (ECast x0 x1) = SDCon SECast (SAOne (toSDescE x0) : SAOne (toSDescCo x1) : [])
toSDescE (ECastR x0 x1) = SDCon SECastR (SAOne (toSDescE x0) : SAOne (toSDescRCo x1) : [])
toSDescE (ESubMult x0 x1) = SDCon SESubMult (SAOne (toSDescE x0) : SAOne (toSDescSubMultCo x1) : [])
toSDescE (ESizeOrdLam x0 x1) = SDCon SESizeOrdLam (SAOne (toSDescTy x0) : SAUnder (SAOne (toSDescE x1)) : [])
toSDescE (ESizeSubLam x0 x1 x2) = SDCon SESizeSubLam (SAOne (toSDescTy x0) : SAOne (toSDescTy x1) : SAUnder (SAOne (toSDescE x2)) : [])
toSDescE (ESizeOrdApp x0 x1) = SDCon SESizeOrdApp (SAOne (toSDescE x0) : SAOne (toSDescSizeOrd x1) : [])
toSDescE (ESizeSubApp x0 x1) = SDCon SESizeSubApp (SAOne (toSDescE x0) : SAOne (toSDescSizeSub x1) : [])
toSDescE (EDelay s x0 x1 x2) = SDCon (SEDelay s) (SAOne (toSDescTy x0) : SAOne (toSDescTy x1) : SAOne (toSDescE x2) : [])
toSDescE (EForce x0 x1 x2) = SDCon SEForce (SAOne (toSDescTy x0) : SAOne (toSDescSizeOrd x1) : SAOne (toSDescE x2) : [])
toSDescE (ECoerceSize x0 x1) = SDCon SECoerceSize (SAOne (toSDescE x0) : SAOne (toSDescSizeSub x1) : [])
toSDescE (ECon x0 x1 x2 x3 x4 x5 x6) = SDCon (SECon x0 x1 x3) (SAMany (toSDescTys x2) : SAMany (toSDescTys x4) : SAMany (toSDescRArgs x5) : SAMany (toSDescEs x6) : [])
toSDescE (ECaseLit x0 x1 x2 x3 x4) = SDCon (SECaseLit x2) (SAOne (toSDescE x0) : SAOne (toSDescTy x1) : SAUnder (SAMany (toSDescEs x3)) : SAUnder (SAOne (toSDescE x4)) : [])
toSDescE (ECase x0 x1 x2 x3) = SDCon SECase (SAOne (toSDescTy x0) : SAOne (toSDescE x1) : SAOne (toSDescTy x2) : SAMany (toSDescEs x3) : [])
toSDescE (ECaseMatch x0 x1 x2 x3) = SDCon SECaseMatch (SAOne (toSDescE x0) : SAOne (toSDescTy x1) : SAOne (toSDescE x2) : SAOne (toSDescE x3) : [])
toSDescE (ECaseR x0 x1 x2 x3 x4 x5) = SDCon SECaseR (SAOne (toSDescTy x0) : SAOne (toSDescTy x1) : SAOne (toSDescE x2) : SAOne (toSDescCo x3) : SAOne (toSDescTy x4) : SAMany (toSDescEs x5) : [])
toSDescE (ELet x0 x1 x2 x3) = SDCon SELet (SAOne (toSDescTy x0) : SAOne (toSDescTy x1) : SAOne (toSDescE x2) : SAUnder (SAOne (toSDescE x3)) : [])
toSDescE (EFix x0 x1) = SDCon SEFix (SAOne (toSDescTy x0) : SAUnder (SAOne (toSDescE x1)) : [])
toSDescE (ELit x0) = SDCon (SELit x0) []
toSDescE (ETy x0) = SDCon SETy (SAOne (toSDescTy x0) : [])
toSDescE (EAbsurd x0 x1) = SDCon SEAbsurd (SAOne (toSDescTy x0) : SAOne (toSDescCo x1) : [])

-- | Embed a scoped list of 'Ty' values into 'STm4'.
toSDescTys :: forall {s :: Scope}. List (Ty s) -> List (STm4 SynTag s)
toSDescTys [] = []
toSDescTys (x : xs) = toSDescTy x : toSDescTys xs

-- | Embed a scoped list of 'Co' values into 'STm4'.
toSDescCos :: forall {s :: Scope}. List (Co s) -> List (STm4 SynTag s)
toSDescCos [] = []
toSDescCos (x : xs) = toSDescCo x : toSDescCos xs

-- | Embed a scoped list of 'RArg' values into 'STm4'.
toSDescRArgs :: forall {s :: Scope}. List (RArg s) -> List (STm4 SynTag s)
toSDescRArgs [] = []
toSDescRArgs (x : xs) = toSDescRArg x : toSDescRArgs xs

-- | Embed a scoped list of 'Expr' values into 'STm4'.
toSDescEs :: forall {s :: Scope}. List (Expr s) -> List (STm4 SynTag s)
toSDescEs [] = []
toSDescEs (x : xs) = toSDescE x : toSDescEs xs

-- | Forgetting bounds commutes with 'toSDescK'.
forgetToSDescK :: forall {s :: Scope}. foreach (x :: Kind s) -> forgetTm4 (toSDescK x) :~: toDescK (forgetK x)
forgetToSDescK KType = Refl
forgetToSDescK (KUnboxed _) = Refl
forgetToSDescK (KTy x0) = case forgetToSDescTy x0 of Refl -> Refl
forgetToSDescK (KFun x0 x1 x2) = case forgetToSDescTy x0 of Refl -> case forgetToSDescK x1 of Refl -> case forgetToSDescK x2 of Refl -> Refl
forgetToSDescK (KCoFun x0 x1 x2) = case forgetToSDescTy x0 of Refl -> case forgetToSDescTy x1 of Refl -> case forgetToSDescK x2 of Refl -> Refl

-- | Forgetting bounds commutes with 'toSDescTy'.
forgetToSDescTy :: forall {s :: Scope}. foreach (x :: Ty s) -> forgetTm4 (toSDescTy x) :~: toDescTy (forgetTy x)
forgetToSDescTy (TVar _) = Refl
forgetToSDescTy TMatchability = Refl
forgetToSDescTy TMultiplicity = Refl
forgetToSDescTy TMultOne = Refl
forgetToSDescTy TMultMany = Refl
forgetToSDescTy (TMultMul x0 x1) = case forgetToSDescTy x0 of Refl -> case forgetToSDescTy x1 of Refl -> Refl
forgetToSDescTy TSize = Refl
forgetToSDescTy TExtSize = Refl
forgetToSDescTy TSize0 = Refl
forgetToSDescTy (TSizeUp x0) = case forgetToSDescTy x0 of Refl -> Refl
forgetToSDescTy (TSolo x0) = case forgetToSDescTy x0 of Refl -> Refl
forgetToSDescTy (TSizeMax x0 x1) = case forgetToSDescTy x0 of Refl -> case forgetToSDescTy x1 of Refl -> Refl
forgetToSDescTy (TSizeFin x0) = case forgetToSDescTy x0 of Refl -> Refl
forgetToSDescTy TSizeInfty = Refl
forgetToSDescTy (TSizeLt _ x0 x1) = case forgetToSDescTy x0 of Refl -> case forgetToSDescTy x1 of Refl -> Refl
forgetToSDescTy (TSizeLe _ x0 x1) = case forgetToSDescTy x0 of Refl -> case forgetToSDescTy x1 of Refl -> Refl
forgetToSDescTy (TSizeSub x0 x1) = case forgetToSDescTy x0 of Refl -> case forgetToSDescTy x1 of Refl -> Refl
forgetToSDescTy (TDelayed _ x0 x1) = case forgetToSDescTy x0 of Refl -> case forgetToSDescTy x1 of Refl -> Refl
forgetToSDescTy (TSizeArr x0 x1) = case forgetToSDescTy x0 of Refl -> case forgetToSDescTy x1 of Refl -> Refl
forgetToSDescTy (THidden x0) = case forgetToSDescE x0 of Refl -> Refl
forgetToSDescTy (TArr _ x0 x1 x2 x3) = case forgetToSDescTy x0 of Refl -> case forgetToSDescTy x1 of Refl -> case forgetToSDescTy x2 of Refl -> case forgetToSDescTy x3 of Refl -> Refl
forgetToSDescTy (TAll _ x0 x1 x2) = case forgetToSDescTy x0 of Refl -> case forgetToSDescK x1 of Refl -> case forgetToSDescTy x2 of Refl -> Refl
forgetToSDescTy (TExists _ x1 x2) = case forgetToSDescK x1 of Refl -> case forgetToSDescTy x2 of Refl -> Refl
forgetToSDescTy (TPi _ _ x1 x2 x3) = case forgetToSDescTy x1 of Refl -> case forgetToSDescTy x2 of Refl -> case forgetToSDescTy x3 of Refl -> Refl
forgetToSDescTy (TCoArr x0 x1 x2) = case forgetToSDescTy x0 of Refl -> case forgetToSDescTy x1 of Refl -> case forgetToSDescTy x2 of Refl -> Refl
forgetToSDescTy (TCoArrR x0 x1 x2) = case forgetToSDescTy x0 of Refl -> case forgetToSDescTy x1 of Refl -> case forgetToSDescTy x2 of Refl -> Refl
forgetToSDescTy (TCon _) = Refl
forgetToSDescTy (TFam _ x1) = case forgetToSDescTys x1 of Refl -> Refl
forgetToSDescTy (TPrim _) = Refl
forgetToSDescTy (TApp x0 x1) = case forgetToSDescTy x0 of Refl -> case forgetToSDescTy x1 of Refl -> Refl
forgetToSDescTy (TCast x0 x1) = case forgetToSDescTy x0 of Refl -> case forgetToSDescKCo x1 of Refl -> Refl
forgetToSDescTy (TCApp x0 x1) = case forgetToSDescTy x0 of Refl -> case forgetToSDescCo x1 of Refl -> Refl
forgetToSDescTy (TPro _ _ x2 x3) = case forgetToSDescTys x2 of Refl -> case forgetToSDescTys x3 of Refl -> Refl
forgetToSDescTy (TTm x0) = case forgetToSDescE x0 of Refl -> Refl

-- | Forgetting bounds commutes with 'toSDescCo'.
forgetToSDescCo :: forall {s :: Scope}. foreach (x :: Co s) -> forgetTm4 (toSDescCo x) :~: toDescCo (forgetCo x)
forgetToSDescCo (CoVar _) = Refl
forgetToSDescCo (CoRefl x0) = case forgetToSDescTy x0 of Refl -> Refl
forgetToSDescCo (CoSym x0) = case forgetToSDescCo x0 of Refl -> Refl
forgetToSDescCo (CoTrans x0 x1) = case forgetToSDescCo x0 of Refl -> case forgetToSDescCo x1 of Refl -> Refl
forgetToSDescCo (CoCon _ x1) = case forgetToSDescCos x1 of Refl -> Refl
forgetToSDescCo (CoFamily _ _ x2 x3) = case forgetToSDescTys x2 of Refl -> case forgetToSDescTys x3 of Refl -> Refl
forgetToSDescCo (CoFamilyCong _ x1) = case forgetToSDescCos x1 of Refl -> Refl
forgetToSDescCo (CoApp x0 x1) = case forgetToSDescCo x0 of Refl -> case forgetToSDescCo x1 of Refl -> Refl
forgetToSDescCo (CoCApp x0 x1 x2) = case forgetToSDescCo x0 of Refl -> case forgetToSDescCo x1 of Refl -> case forgetToSDescCo x2 of Refl -> Refl
forgetToSDescCo (CoAppL x0) = case forgetToSDescCo x0 of Refl -> Refl
forgetToSDescCo (CoAppR x0) = case forgetToSDescCo x0 of Refl -> Refl
forgetToSDescCo (CoPro _ _ x2 x3) = case forgetToSDescTys x2 of Refl -> case forgetToSDescCos x3 of Refl -> Refl
forgetToSDescCo (CoStep x0 x1) = case forgetToSDescE x0 of Refl -> case forgetToSDescE x1 of Refl -> Refl
forgetToSDescCo (CoNth _ x1) = case forgetToSDescCo x1 of Refl -> Refl
forgetToSDescCo (CoCall x0 x1) = case forgetToSDescE x0 of Refl -> case forgetToSDescCos x1 of Refl -> Refl
forgetToSDescCo (CoFunExt _ f g p) = case forgetToSDescTy f of Refl -> case forgetToSDescTy g of Refl -> case forgetToSDescE p of Refl -> Refl
forgetToSDescCo (CoCase x0 x1 x2 x3) = case forgetToSDescTy x0 of Refl -> case forgetToSDescCo x1 of Refl -> case forgetToSDescCo x2 of Refl -> case forgetToSDescCos x3 of Refl -> Refl
forgetToSDescCo (CoCaseR x0 x1 x2 x3 x4 x5 x6) = case forgetToSDescTy x0 of Refl -> case forgetToSDescCo x1 of Refl -> case forgetToSDescCo x2 of Refl -> case forgetToSDescCo x3 of Refl -> case forgetToSDescCo x4 of Refl -> case forgetToSDescCo x5 of Refl -> case forgetToSDescCos x6 of Refl -> Refl
forgetToSDescCo (CoFieldR _ _ x2 x3 x4 x5) = case forgetToSDescTys x2 of Refl -> case forgetToSDescRArgs x3 of Refl -> case forgetToSDescEs x4 of Refl -> case forgetToSDescRCo x5 of Refl -> Refl
forgetToSDescCo (CoCoArrL x0) = case forgetToSDescRCo x0 of Refl -> Refl
forgetToSDescCo (CoCoArrR x0) = case forgetToSDescRCo x0 of Refl -> Refl
forgetToSDescCo (CoKindDom x0) = case forgetToSDescKCo x0 of Refl -> Refl
forgetToSDescCo (CoMultMul x0 x1) = case forgetToSDescCo x0 of Refl -> case forgetToSDescCo x1 of Refl -> Refl
forgetToSDescCo (CoSelMult x0) = case forgetToSDescCo x0 of Refl -> Refl
forgetToSDescCo (CoSelMultR x0) = case forgetToSDescRCo x0 of Refl -> Refl
forgetToSDescCo (CoSizeUp x0) = case forgetToSDescCo x0 of Refl -> Refl
forgetToSDescCo (CoSizeUpDom x0) = case forgetToSDescCo x0 of Refl -> Refl
forgetToSDescCo (CoSizeMax x0 x1) = case forgetToSDescCo x0 of Refl -> case forgetToSDescCo x1 of Refl -> Refl
forgetToSDescCo (CoSizeFin x0) = case forgetToSDescCo x0 of Refl -> Refl
forgetToSDescCo (CoSizeFinDom x0) = case forgetToSDescCo x0 of Refl -> Refl
forgetToSDescCo (CoSizeLt _ x0 x1) = case forgetToSDescCo x0 of Refl -> case forgetToSDescCo x1 of Refl -> Refl
forgetToSDescCo (CoSizeLe _ x0 x1) = case forgetToSDescCo x0 of Refl -> case forgetToSDescCo x1 of Refl -> Refl
forgetToSDescCo (CoSizeOrdL x0) = case forgetToSDescCo x0 of Refl -> Refl
forgetToSDescCo (CoSizeOrdR x0) = case forgetToSDescCo x0 of Refl -> Refl
forgetToSDescCo (CoSizeSub x0 x1) = case forgetToSDescCo x0 of Refl -> case forgetToSDescCo x1 of Refl -> Refl
forgetToSDescCo (CoSizeSubL x0) = case forgetToSDescCo x0 of Refl -> Refl
forgetToSDescCo (CoSizeSubR x0) = case forgetToSDescCo x0 of Refl -> Refl
forgetToSDescCo (CoDelayed _ x0 x1) = case forgetToSDescCo x0 of Refl -> case forgetToSDescCo x1 of Refl -> Refl
forgetToSDescCo (CoDelayedSize x0) = case forgetToSDescRCo x0 of Refl -> Refl
forgetToSDescCo (CoDelayedFn x0) = case forgetToSDescRCo x0 of Refl -> Refl
forgetToSDescCo (CoSizeArr x0 x1) = case forgetToSDescCo x0 of Refl -> case forgetToSDescCo x1 of Refl -> Refl
forgetToSDescCo (CoSizeArrDom x0) = case forgetToSDescRCo x0 of Refl -> Refl
forgetToSDescCo (CoSizeArrCod x0) = case forgetToSDescCo x0 of Refl -> Refl
forgetToSDescCo (CoArr _ x0 x1 x2 x3) = case forgetToSDescTy x0 of Refl -> case forgetToSDescCo x1 of Refl -> case forgetToSDescCo x2 of Refl -> case forgetToSDescCo x3 of Refl -> Refl
forgetToSDescCo (CoAll _ x0 x1 x2) = case forgetToSDescTy x0 of Refl -> case forgetToSDescK x1 of Refl -> case forgetToSDescCo x2 of Refl -> Refl
forgetToSDescCo (CoAllD _ x0 x1 x2) = case forgetToSDescCo x0 of Refl -> case forgetToSDescKCo x1 of Refl -> case forgetToSDescCo x2 of Refl -> Refl
forgetToSDescCo (CoExists _ x1) = case forgetToSDescCo x1 of Refl -> Refl
forgetToSDescCo (CoPi _ _ _ x2 x3 x4) = case forgetToSDescTy x2 of Refl -> case forgetToSDescTy x3 of Refl -> case forgetToSDescCo x4 of Refl -> Refl
forgetToSDescCo (CoPiD _ _ _ x2 x3 x4) = case forgetToSDescCo x2 of Refl -> case forgetToSDescCo x3 of Refl -> case forgetToSDescCo x4 of Refl -> Refl
forgetToSDescCo (CoCoArr x0 x1 x2) = case forgetToSDescCo x0 of Refl -> case forgetToSDescCo x1 of Refl -> case forgetToSDescCo x2 of Refl -> Refl
forgetToSDescCo (CoPiDom x0) = case forgetToSDescCo x0 of Refl -> Refl
forgetToSDescCo (CoDom x0) = case forgetToSDescCo x0 of Refl -> Refl
forgetToSDescCo (CoCod x0) = case forgetToSDescCo x0 of Refl -> Refl
forgetToSDescCo (CoInst x0 x1) = case forgetToSDescCo x0 of Refl -> case forgetToSDescCo x1 of Refl -> Refl
forgetToSDescCo (CoInstR x0 x1) = case forgetToSDescCo x0 of Refl -> case forgetToSDescCo x1 of Refl -> Refl
forgetToSDescCo (CoCoInst x0 x1 x2) = case forgetToSDescCo x0 of Refl -> case forgetToSDescCo x1 of Refl -> case forgetToSDescCo x2 of Refl -> Refl
forgetToSDescCo (CoGRefl x0 x1) = case forgetToSDescTy x0 of Refl -> case forgetToSDescCo x1 of Refl -> Refl
forgetToSDescCo (CoGReflFun x0 x1) = case forgetToSDescTy x0 of Refl -> case forgetToSDescKCo x1 of Refl -> Refl
forgetToSDescCo (CoLam _ x0 x1 x2) = case forgetToSDescTy x0 of Refl -> case forgetToSDescCo x1 of Refl -> case forgetToSDescCo x2 of Refl -> Refl
forgetToSDescCo (CoLamR _ _ _ x2 x3 x4) = case forgetToSDescTy x2 of Refl -> case forgetToSDescCo x3 of Refl -> case forgetToSDescCo x4 of Refl -> Refl
forgetToSDescCo (CoTLam _ x0 x1) = case forgetToSDescKCo x0 of Refl -> case forgetToSDescCo x1 of Refl -> Refl
forgetToSDescCo (CoCoLam x0 x1 x2) = case forgetToSDescCo x0 of Refl -> case forgetToSDescCo x1 of Refl -> case forgetToSDescCo x2 of Refl -> Refl
forgetToSDescCo (CoFix x0 x1) = case forgetToSDescCo x0 of Refl -> case forgetToSDescCo x1 of Refl -> Refl
forgetToSDescCo (CoLet x0 x1 x2 x3) = case forgetToSDescTy x0 of Refl -> case forgetToSDescCo x1 of Refl -> case forgetToSDescCo x2 of Refl -> case forgetToSDescCo x3 of Refl -> Refl
forgetToSDescCo (CoAbsurd x0 x1 x2) = case forgetToSDescCo x0 of Refl -> case forgetToSDescCo x1 of Refl -> case forgetToSDescCo x2 of Refl -> Refl

-- | Forgetting bounds commutes with 'toSDescKCo'.
forgetToSDescKCo :: forall {s :: Scope}. foreach (x :: KCo s) -> forgetTm4 (toSDescKCo x) :~: toDescKCo (forgetKCo x)
forgetToSDescKCo (KCoRefl x0) = case forgetToSDescK x0 of Refl -> Refl
forgetToSDescKCo (KCoSym x0) = case forgetToSDescKCo x0 of Refl -> Refl
forgetToSDescKCo (KCoTrans x0 x1) = case forgetToSDescKCo x0 of Refl -> case forgetToSDescKCo x1 of Refl -> Refl
forgetToSDescKCo (KCoTy x0) = case forgetToSDescCo x0 of Refl -> Refl
forgetToSDescKCo (KCoFunK x0 x1 x2) = case forgetToSDescCo x0 of Refl -> case forgetToSDescKCo x1 of Refl -> case forgetToSDescKCo x2 of Refl -> Refl
forgetToSDescKCo (KCoCoFun x0 x1 x2) = case forgetToSDescCo x0 of Refl -> case forgetToSDescCo x1 of Refl -> case forgetToSDescKCo x2 of Refl -> Refl
forgetToSDescKCo (KCoAllDom x0) = case forgetToSDescRCo x0 of Refl -> Refl

-- | Forgetting bounds commutes with 'toSDescRCo'.
forgetToSDescRCo :: forall {s :: Scope}. foreach (x :: RCo s) -> forgetTm4 (toSDescRCo x) :~: toDescRCo (forgetRCo x)
forgetToSDescRCo (RCoVar _) = Refl
forgetToSDescRCo (RCoRefl x0) = case forgetToSDescTy x0 of Refl -> Refl
forgetToSDescRCo (RCoReplay x0 x1 x2 x3) = case forgetToSDescTy x0 of Refl -> case forgetToSDescTy x1 of Refl -> case forgetToSDescE x2 of Refl -> case forgetToSDescE x3 of Refl -> Refl
forgetToSDescRCo (RCoPackPush x0 x1 x2 x3) = case forgetToSDescTy x0 of Refl -> case forgetToSDescTy x1 of Refl -> case forgetToSDescE x2 of Refl -> case forgetToSDescRCo x3 of Refl -> Refl
forgetToSDescRCo (RCoSym x0) = case forgetToSDescRCo x0 of Refl -> Refl
forgetToSDescRCo (RCoTrans x0 x1) = case forgetToSDescRCo x0 of Refl -> case forgetToSDescRCo x1 of Refl -> Refl
forgetToSDescRCo (RCoSub x0) = case forgetToSDescCo x0 of Refl -> Refl
forgetToSDescRCo (RCoNew _ x1) = case forgetToSDescTys x1 of Refl -> Refl
forgetToSDescRCo (RCoArr _ x0 x1 x2 x3) = case forgetToSDescTy x0 of Refl -> case forgetToSDescCo x1 of Refl -> case forgetToSDescRCo x2 of Refl -> case forgetToSDescRCo x3 of Refl -> Refl
forgetToSDescRCo (RCoAll _ x0 x1 x2) = case forgetToSDescTy x0 of Refl -> case forgetToSDescK x1 of Refl -> case forgetToSDescRCo x2 of Refl -> Refl
forgetToSDescRCo (RCoAllD _ x0 x1 x2) = case forgetToSDescCo x0 of Refl -> case forgetToSDescKCo x1 of Refl -> case forgetToSDescRCo x2 of Refl -> Refl
forgetToSDescRCo (RCoExists _ x1) = case forgetToSDescRCo x1 of Refl -> Refl
forgetToSDescRCo (RCoPi _ _ _ x2 x3 x4) = case forgetToSDescTy x2 of Refl -> case forgetToSDescTy x3 of Refl -> case forgetToSDescRCo x4 of Refl -> Refl
forgetToSDescRCo (RCoPiD _ _ _ x2 x3 x4) = case forgetToSDescCo x2 of Refl -> case forgetToSDescCo x3 of Refl -> case forgetToSDescRCo x4 of Refl -> Refl
forgetToSDescRCo (RCoCon _ x1) = case forgetToSDescRArgs x1 of Refl -> Refl
forgetToSDescRCo (RCoApp x0 x1) = case forgetToSDescRCo x0 of Refl -> case forgetToSDescCo x1 of Refl -> Refl
forgetToSDescRCo (RCoDom x0) = case forgetToSDescRCo x0 of Refl -> Refl
forgetToSDescRCo (RCoSoloField x0) = case forgetToSDescRCo x0 of Refl -> Refl
forgetToSDescRCo (RCoCod x0) = case forgetToSDescRCo x0 of Refl -> Refl
forgetToSDescRCo (RCoInst x0 x1) = case forgetToSDescRCo x0 of Refl -> case forgetToSDescTy x1 of Refl -> Refl
forgetToSDescRCo (RCoInstK x0 x1) = case forgetToSDescRCo x0 of Refl -> case forgetToSDescTy x1 of Refl -> Refl
forgetToSDescRCo (RCoInstArr x0 x1) = case forgetToSDescRCo x0 of Refl -> case forgetToSDescTy x1 of Refl -> Refl
forgetToSDescRCo (RCoFunDom x0) = case forgetToSDescRCo x0 of Refl -> Refl
forgetToSDescRCo (RCoFunInst x0 x1) = case forgetToSDescRCo x0 of Refl -> case forgetToSDescE x1 of Refl -> Refl
forgetToSDescRCo (RCoPiDom x0) = case forgetToSDescRCo x0 of Refl -> Refl
forgetToSDescRCo (RCoInstR x0 x1) = case forgetToSDescRCo x0 of Refl -> case forgetToSDescE x1 of Refl -> Refl
forgetToSDescRCo (RCoCoInst x0 x1) = case forgetToSDescRCo x0 of Refl -> case forgetToSDescCo x1 of Refl -> Refl
forgetToSDescRCo (RCoRCoArrL x0) = case forgetToSDescRCo x0 of Refl -> Refl
forgetToSDescRCo (RCoRCoArrR x0) = case forgetToSDescRCo x0 of Refl -> Refl
forgetToSDescRCo (RCoRCoInst x0 x1) = case forgetToSDescRCo x0 of Refl -> case forgetToSDescRCo x1 of Refl -> Refl
forgetToSDescRCo (RCoField _ _ x2 x3 x4 x5) = case forgetToSDescTys x2 of Refl -> case forgetToSDescRArgs x3 of Refl -> case forgetToSDescEs x4 of Refl -> case forgetToSDescRCo x5 of Refl -> Refl
forgetToSDescRCo (RCoSizeArr x0 x1) = case forgetToSDescCo x0 of Refl -> case forgetToSDescRCo x1 of Refl -> Refl
forgetToSDescRCo (RCoSizeArrCod x0) = case forgetToSDescRCo x0 of Refl -> Refl

-- | Forgetting bounds commutes with 'toSDescRArg'.
forgetToSDescRArg :: forall {s :: Scope}. foreach (x :: RArg s) -> forgetTm4 (toSDescRArg x) :~: toDescRArg (forgetRArg x)
forgetToSDescRArg (RANom x0) = case forgetToSDescCo x0 of Refl -> Refl
forgetToSDescRArg (RARep x0) = case forgetToSDescRCo x0 of Refl -> Refl
forgetToSDescRArg (RAPhant x0 x1) = case forgetToSDescTy x0 of Refl -> case forgetToSDescTy x1 of Refl -> Refl
forgetToSDescRArg (RASizeOrd x0) = case forgetToSDescSizeOrd x0 of Refl -> Refl
forgetToSDescRArg (RASizeSub x0) = case forgetToSDescSizeSub x0 of Refl -> Refl

-- | Forgetting bounds commutes with 'toSDescSubMultCo'.
forgetToSDescSubMultCo :: forall {s :: Scope}. foreach (x :: SubMultCo s) -> forgetTm4 (toSDescSubMultCo x) :~: toDescSubMultCo (forgetSubMultCo x)
forgetToSDescSubMultCo (SMCoRefl x0) = case forgetToSDescTy x0 of Refl -> Refl
forgetToSDescSubMultCo (SMCoOne _ x0 x1 x2 x3) = case forgetToSDescTy x0 of Refl -> case forgetToSDescTy x1 of Refl -> case forgetToSDescTy x2 of Refl -> case forgetToSDescTy x3 of Refl -> Refl
forgetToSDescSubMultCo (SMCoArr _ x0 x1 x2 x3) = case forgetToSDescTy x0 of Refl -> case forgetToSDescTy x1 of Refl -> case forgetToSDescSubMultCo x2 of Refl -> case forgetToSDescSubMultCo x3 of Refl -> Refl
forgetToSDescSubMultCo (SMCoAll _ x0 x1 x2) = case forgetToSDescTy x0 of Refl -> case forgetToSDescK x1 of Refl -> case forgetToSDescSubMultCo x2 of Refl -> Refl
forgetToSDescSubMultCo (SMCoPi _ _ x1 x2 x3) = case forgetToSDescTy x1 of Refl -> case forgetToSDescTy x2 of Refl -> case forgetToSDescSubMultCo x3 of Refl -> Refl
forgetToSDescSubMultCo (SMCoTrans x0 x1) = case forgetToSDescSubMultCo x0 of Refl -> case forgetToSDescSubMultCo x1 of Refl -> Refl

-- | Forgetting bounds commutes with 'toSDescSizeOrd'.
forgetToSDescSizeOrd :: forall {s :: Scope}. foreach (x :: SizeOrdEv s) -> forgetTm4 (toSDescSizeOrd x) :~: toDescSizeOrd (forgetSizeOrd x)
forgetToSDescSizeOrd (SOrdVar _) = Refl
forgetToSDescSizeOrd (SOrdCast x0 x1 x2) = case forgetToSDescSizeOrd x0 of Refl -> case forgetToSDescCo x1 of Refl -> case forgetToSDescCo x2 of Refl -> Refl
forgetToSDescSizeOrd (SOrdReflLe _ x0) = case forgetToSDescTy x0 of Refl -> Refl
forgetToSDescSizeOrd (SOrdZeroLe x0) = case forgetToSDescTy x0 of Refl -> Refl
forgetToSDescSizeOrd (SOrdUpLt x0) = case forgetToSDescTy x0 of Refl -> Refl
forgetToSDescSizeOrd (SOrdTransLe _ x0 x1) = case forgetToSDescSizeOrd x0 of Refl -> case forgetToSDescSizeOrd x1 of Refl -> Refl
forgetToSDescSizeOrd (SOrdTransLt _ x0 x1) = case forgetToSDescSizeOrd x0 of Refl -> case forgetToSDescSizeOrd x1 of Refl -> Refl
forgetToSDescSizeOrd (SOrdTransLtLe _ x0 x1) = case forgetToSDescSizeOrd x0 of Refl -> case forgetToSDescSizeOrd x1 of Refl -> Refl
forgetToSDescSizeOrd (SOrdTransLeLt _ x0 x1) = case forgetToSDescSizeOrd x0 of Refl -> case forgetToSDescSizeOrd x1 of Refl -> Refl
forgetToSDescSizeOrd (SOrdLtToLe x0) = case forgetToSDescSizeOrd x0 of Refl -> Refl
forgetToSDescSizeOrd (SOrdUpMonoLe x0) = case forgetToSDescSizeOrd x0 of Refl -> Refl
forgetToSDescSizeOrd (SOrdUpMonoLt x0) = case forgetToSDescSizeOrd x0 of Refl -> Refl
forgetToSDescSizeOrd (SOrdLtUp x0) = case forgetToSDescSizeOrd x0 of Refl -> Refl
forgetToSDescSizeOrd (SOrdUpLe x0) = case forgetToSDescSizeOrd x0 of Refl -> Refl
forgetToSDescSizeOrd (SOrdMaxL x0 x1) = case forgetToSDescTy x0 of Refl -> case forgetToSDescTy x1 of Refl -> Refl
forgetToSDescSizeOrd (SOrdMaxR x0 x1) = case forgetToSDescTy x0 of Refl -> case forgetToSDescTy x1 of Refl -> Refl
forgetToSDescSizeOrd (SOrdMaxLubLe x0 x1) = case forgetToSDescSizeOrd x0 of Refl -> case forgetToSDescSizeOrd x1 of Refl -> Refl
forgetToSDescSizeOrd (SOrdMaxLubLt _ x0 x1) = case forgetToSDescSizeOrd x0 of Refl -> case forgetToSDescSizeOrd x1 of Refl -> Refl
forgetToSDescSizeOrd (SOrdFinInf x0) = case forgetToSDescTy x0 of Refl -> Refl
forgetToSDescSizeOrd (SOrdLeInf x0) = case forgetToSDescTy x0 of Refl -> Refl
forgetToSDescSizeOrd (SOrdExtZeroLe x0) = case forgetToSDescTy x0 of Refl -> Refl
forgetToSDescSizeOrd (SOrdFinMonoLe x0) = case forgetToSDescSizeOrd x0 of Refl -> Refl
forgetToSDescSizeOrd (SOrdFinUnpackLe x0) = case forgetToSDescSizeOrd x0 of Refl -> Refl
forgetToSDescSizeOrd (SOrdFinLt x0) = case forgetToSDescSizeOrd x0 of Refl -> Refl
forgetToSDescSizeOrd (SOrdFinUnpackLt x0) = case forgetToSDescSizeOrd x0 of Refl -> Refl
forgetToSDescSizeOrd (SOrdExtLtToLe x0) = case forgetToSDescSizeOrd x0 of Refl -> Refl
forgetToSDescSizeOrd (SOrdExtUpLe x0) = case forgetToSDescSizeOrd x0 of Refl -> Refl
forgetToSDescSizeOrd (SOrdExtLtToUpLe x0) = case forgetToSDescSizeOrd x0 of Refl -> Refl
forgetToSDescSizeOrd (SOrdExtMaxLubLe x0 x1) = case forgetToSDescSizeOrd x0 of Refl -> case forgetToSDescSizeOrd x1 of Refl -> Refl

-- | Forgetting bounds commutes with 'toSDescSizeSub'.
forgetToSDescSizeSub :: forall {s :: Scope}. foreach (x :: SizeSubEv s) -> forgetTm4 (toSDescSizeSub x) :~: toDescSizeSub (forgetSizeSub x)
forgetToSDescSizeSub (SSubVar _) = Refl
forgetToSDescSizeSub (SubCast x0 x1) = case forgetToSDescSizeSub x0 of Refl -> case forgetToSDescCo x1 of Refl -> Refl
forgetToSDescSizeSub (SubRefl x0) = case forgetToSDescTy x0 of Refl -> Refl
forgetToSDescSizeSub (SubTrans x0 x1) = case forgetToSDescSizeSub x0 of Refl -> case forgetToSDescSizeSub x1 of Refl -> Refl
forgetToSDescSizeSub (SubFun _ x0 x1 x2 x3) = case forgetToSDescTy x0 of Refl -> case forgetToSDescTy x1 of Refl -> case forgetToSDescSizeSub x2 of Refl -> case forgetToSDescSizeSub x3 of Refl -> Refl
forgetToSDescSizeSub (SubDelay _ x0 x1 x2 x3 x4 x5) = case forgetToSDescTy x0 of Refl -> case forgetToSDescTy x1 of Refl -> case forgetToSDescTy x2 of Refl -> case forgetToSDescTy x3 of Refl -> case forgetToSDescSizeOrd x4 of Refl -> case forgetToSDescSizeSub x5 of Refl -> Refl

-- | Forgetting bounds commutes with 'toSDescE'.
forgetToSDescE :: forall {s :: Scope}. foreach (x :: Expr s) -> forgetTm4 (toSDescE x) :~: toDescE (forgetE x)
forgetToSDescE (EVar _) = Refl
forgetToSDescE (EMatch _) = Refl
forgetToSDescE EMultOne = Refl
forgetToSDescE EMultMany = Refl
forgetToSDescE (EMultMul x0 x1) = case forgetToSDescE x0 of Refl -> case forgetToSDescE x1 of Refl -> Refl
forgetToSDescE ESize0 = Refl
forgetToSDescE (ESizeUp x0) = case forgetToSDescE x0 of Refl -> Refl
forgetToSDescE (ESizeMax x0 x1) = case forgetToSDescE x0 of Refl -> case forgetToSDescE x1 of Refl -> Refl
forgetToSDescE (ESizeFin x0) = case forgetToSDescE x0 of Refl -> Refl
forgetToSDescE ESizeInfty = Refl
forgetToSDescE (ELam _ x0 x1 x2) = case forgetToSDescTy x0 of Refl -> case forgetToSDescTy x1 of Refl -> case forgetToSDescE x2 of Refl -> Refl
forgetToSDescE (ELamR _ _ x1 x2 x3) = case forgetToSDescTy x1 of Refl -> case forgetToSDescTy x2 of Refl -> case forgetToSDescE x3 of Refl -> Refl
forgetToSDescE (EIntAdd _ a b) = case forgetToSDescE a of Refl -> case forgetToSDescE b of Refl -> Refl
forgetToSDescE (ESolo e) = case forgetToSDescE e of Refl -> Refl
forgetToSDescE (ECaseSolo e arm) = case forgetToSDescE e of Refl -> case forgetToSDescE arm of Refl -> Refl
forgetToSDescE (EApp x0 x1) = case forgetToSDescE x0 of Refl -> case forgetToSDescE x1 of Refl -> Refl
forgetToSDescE (ETLam _ x0 x1) = case forgetToSDescK x0 of Refl -> case forgetToSDescE x1 of Refl -> Refl
forgetToSDescE (ETApp x0 x1) = case forgetToSDescE x0 of Refl -> case forgetToSDescTy x1 of Refl -> Refl
forgetToSDescE (ECoLam x0 x1 x2) = case forgetToSDescTy x0 of Refl -> case forgetToSDescTy x1 of Refl -> case forgetToSDescE x2 of Refl -> Refl
forgetToSDescE (ECoLamR x0 x1 x2) = case forgetToSDescTy x0 of Refl -> case forgetToSDescTy x1 of Refl -> case forgetToSDescE x2 of Refl -> Refl
forgetToSDescE (EPack x0 x1 x2) = case forgetToSDescTy x0 of Refl -> case forgetToSDescTy x1 of Refl -> case forgetToSDescE x2 of Refl -> Refl
forgetToSDescE (EUnpack x0 x1 x2 x3 x4) = case forgetToSDescTy x0 of Refl -> case forgetToSDescTy x1 of Refl -> case forgetToSDescE x2 of Refl -> case forgetToSDescTy x3 of Refl -> case forgetToSDescE x4 of Refl -> Refl
forgetToSDescE (EObservedCase x0 x1 x2 x3 x4) = case forgetToSDescTy x0 of Refl -> case forgetToSDescE x1 of Refl -> case forgetToSDescE x2 of Refl -> case forgetToSDescTy x3 of Refl -> case forgetToSDescEs x4 of Refl -> Refl
forgetToSDescE (EObservedField x0 x1 x2) = case forgetToSDescTy x0 of Refl -> case forgetToSDescE x1 of Refl -> case forgetToSDescE x2 of Refl -> Refl
forgetToSDescE (EPrivateField x0 x1 x2) = case forgetToSDescTy x0 of Refl -> case forgetToSDescE x1 of Refl -> case forgetToSDescE x2 of Refl -> Refl
forgetToSDescE (EUnpackNested x0 x1 x2 x3) = case forgetToSDescTy x0 of Refl -> case forgetToSDescE x1 of Refl -> case forgetToSDescTy x2 of Refl -> case forgetToSDescEs x3 of Refl -> Refl
forgetToSDescE (EUnpackCase x0 x1 x2 x3) = case forgetToSDescTy x0 of Refl -> case forgetToSDescE x1 of Refl -> case forgetToSDescTy x2 of Refl -> case forgetToSDescEs x3 of Refl -> Refl
forgetToSDescE (EUnpackPack x0 x1 x2 x3 x4) = case forgetToSDescTy x0 of Refl -> case forgetToSDescTy x1 of Refl -> case forgetToSDescTy x2 of Refl -> case forgetToSDescE x3 of Refl -> case forgetToSDescE x4 of Refl -> Refl
forgetToSDescE (ECoApp x0 x1) = case forgetToSDescE x0 of Refl -> case forgetToSDescCo x1 of Refl -> Refl
forgetToSDescE (ECoAppR x0 x1) = case forgetToSDescE x0 of Refl -> case forgetToSDescRCo x1 of Refl -> Refl
forgetToSDescE (ECast x0 x1) = case forgetToSDescE x0 of Refl -> case forgetToSDescCo x1 of Refl -> Refl
forgetToSDescE (ECastR x0 x1) = case forgetToSDescE x0 of Refl -> case forgetToSDescRCo x1 of Refl -> Refl
forgetToSDescE (ESubMult x0 x1) = case forgetToSDescE x0 of Refl -> case forgetToSDescSubMultCo x1 of Refl -> Refl
forgetToSDescE (ESizeOrdLam x0 x1) = case forgetToSDescTy x0 of Refl -> case forgetToSDescE x1 of Refl -> Refl
forgetToSDescE (ESizeSubLam x0 x1 x2) = case forgetToSDescTy x0 of Refl -> case forgetToSDescTy x1 of Refl -> case forgetToSDescE x2 of Refl -> Refl
forgetToSDescE (ESizeOrdApp x0 x1) = case forgetToSDescE x0 of Refl -> case forgetToSDescSizeOrd x1 of Refl -> Refl
forgetToSDescE (ESizeSubApp x0 x1) = case forgetToSDescE x0 of Refl -> case forgetToSDescSizeSub x1 of Refl -> Refl
forgetToSDescE (EDelay _ x0 x1 x2) = case forgetToSDescTy x0 of Refl -> case forgetToSDescTy x1 of Refl -> case forgetToSDescE x2 of Refl -> Refl
forgetToSDescE (EForce x0 x1 x2) = case forgetToSDescTy x0 of Refl -> case forgetToSDescSizeOrd x1 of Refl -> case forgetToSDescE x2 of Refl -> Refl
forgetToSDescE (ECoerceSize x0 x1) = case forgetToSDescE x0 of Refl -> case forgetToSDescSizeSub x1 of Refl -> Refl
forgetToSDescE (ECon _ _ x2 _ x4 x5 x6) = case forgetToSDescTys x2 of Refl -> case forgetToSDescTys x4 of Refl -> case forgetToSDescRArgs x5 of Refl -> case forgetToSDescEs x6 of Refl -> Refl
forgetToSDescE (ECaseLit x0 x1 _ x3 x4) = case forgetToSDescE x0 of Refl -> case forgetToSDescTy x1 of Refl -> case forgetToSDescEs x3 of Refl -> case forgetToSDescE x4 of Refl -> Refl
forgetToSDescE (ECase x0 x1 x2 x3) = case forgetToSDescTy x0 of Refl -> case forgetToSDescE x1 of Refl -> case forgetToSDescTy x2 of Refl -> case forgetToSDescEs x3 of Refl -> Refl
forgetToSDescE (ECaseMatch x0 x1 x2 x3) = case forgetToSDescE x0 of Refl -> case forgetToSDescTy x1 of Refl -> case forgetToSDescE x2 of Refl -> case forgetToSDescE x3 of Refl -> Refl
forgetToSDescE (ECaseR x0 x1 x2 x3 x4 x5) = case forgetToSDescTy x0 of Refl -> case forgetToSDescTy x1 of Refl -> case forgetToSDescE x2 of Refl -> case forgetToSDescCo x3 of Refl -> case forgetToSDescTy x4 of Refl -> case forgetToSDescEs x5 of Refl -> Refl
forgetToSDescE (ELet x0 x1 x2 x3) = case forgetToSDescTy x0 of Refl -> case forgetToSDescTy x1 of Refl -> case forgetToSDescE x2 of Refl -> case forgetToSDescE x3 of Refl -> Refl
forgetToSDescE (EFix x0 x1) = case forgetToSDescTy x0 of Refl -> case forgetToSDescE x1 of Refl -> Refl
forgetToSDescE (ELit _) = Refl
forgetToSDescE (ETy x0) = case forgetToSDescTy x0 of Refl -> Refl
forgetToSDescE (EAbsurd x0 x1) = case forgetToSDescTy x0 of Refl -> case forgetToSDescCo x1 of Refl -> Refl

-- | Forgetting bounds commutes with 'toSDescTys'.
forgetToSDescTys :: forall {s :: Scope}. foreach (xs :: List (Ty s)) -> forgetTms4 (toSDescTys xs) :~: toDescTys (forgetTys xs)
forgetToSDescTys [] = Refl
forgetToSDescTys (x : xs) = case forgetToSDescTy x of Refl -> case forgetToSDescTys xs of Refl -> Refl

-- | Forgetting bounds commutes with 'toSDescCos'.
forgetToSDescCos :: forall {s :: Scope}. foreach (xs :: List (Co s)) -> forgetTms4 (toSDescCos xs) :~: toDescCos (forgetCos xs)
forgetToSDescCos [] = Refl
forgetToSDescCos (x : xs) = case forgetToSDescCo x of Refl -> case forgetToSDescCos xs of Refl -> Refl

-- | Forgetting bounds commutes with 'toSDescRArgs'.
forgetToSDescRArgs :: forall {s :: Scope}. foreach (xs :: List (RArg s)) -> forgetTms4 (toSDescRArgs xs) :~: toDescRArgs (forgetRArgs xs)
forgetToSDescRArgs [] = Refl
forgetToSDescRArgs (x : xs) = case forgetToSDescRArg x of Refl -> case forgetToSDescRArgs xs of Refl -> Refl

-- | Forgetting bounds commutes with 'toSDescEs'.
forgetToSDescEs :: forall {s :: Scope}. foreach (xs :: List (Expr s)) -> forgetTms4 (toSDescEs xs) :~: toDescEs (forgetEs xs)
forgetToSDescEs [] = Refl
forgetToSDescEs (x : xs) = case forgetToSDescE x of Refl -> case forgetToSDescEs xs of Refl -> Refl

-- | Ten-sort raw syntax sum used as the target of 'fromDescNode'.
data Node
    = NK R.Kind
    | NTy R.Ty
    | NCo R.Co
    | NKCo R.KCo
    | NRCo R.RCo
    | NRArg R.RArg
    | NSubMultCo R.SubMultCo
    | NSizeOrd R.SizeOrdEv
    | NSizeSub R.SizeSubEv
    | NE R.Expr

-- | Ten-sort scoped syntax sum used as the target of 'fromSDescNode'.
type SNode :: Scope -> Type
data SNode s
    = SNK (Kind s)
    | SNTy (Ty s)
    | SNCo (Co s)
    | SNKCo (KCo s)
    | SNRCo (RCo s)
    | SNRArg (RArg s)
    | SNSubMultCo (SubMultCo s)
    | SNSizeOrd (SizeOrdEv s)
    | SNSizeSub (SizeSubEv s)
    | SNE (Expr s)

-- | Forget bounds on a decoded node.
forgetNode :: forall {s :: Scope}. SNode s -> Node
forgetNode (SNK x) = NK (forgetK x)
forgetNode (SNTy x) = NTy (forgetTy x)
forgetNode (SNCo x) = NCo (forgetCo x)
forgetNode (SNKCo x) = NKCo (forgetKCo x)
forgetNode (SNRCo x) = NRCo (forgetRCo x)
forgetNode (SNRArg x) = NRArg (forgetRArg x)
forgetNode (SNSubMultCo x) = NSubMultCo (forgetSubMultCo x)
forgetNode (SNSizeOrd x) = NSizeOrd (forgetSizeOrd x)
forgetNode (SNSizeSub x) = NSizeSub (forgetSizeSub x)
forgetNode (SNE x) = NE (forgetE x)

-- | Forget bounds on a decoded node list.
forgetNodes :: forall {s :: Scope}. List (SNode s) -> List Node
forgetNodes [] = []
forgetNodes (x : xs) = forgetNode x : forgetNodes xs

-- | Decoded field tree for raw terms.
data ArgNode
    = ANOne Node
    | ANMany (List Node)
    | ANUnder ArgNode

-- | Decoded field tree for scoped terms.
type SArgNode :: Scope -> Type
data SArgNode s where
    SANOne :: SNode s -> SArgNode s
    SANMany :: List (SNode s) -> SArgNode s
    SANUnder :: SArgNode (Bounds (Succ d) (Succ n)) -> SArgNode (Bounds d n)

-- | Forget bounds on one decoded field.
forgetArgNode :: forall {s :: Scope}. SArgNode s -> ArgNode
forgetArgNode (SANOne x) = ANOne (forgetNode x)
forgetArgNode (SANMany xs) = ANMany (forgetNodes xs)
forgetArgNode (SANUnder a) = ANUnder (forgetArgNode a)

-- | Forget bounds on a decoded field list.
forgetArgNodes :: forall {s :: Scope}. List (SArgNode s) -> List ArgNode
forgetArgNodes [] = []
forgetArgNodes (a : as) = forgetArgNode a : forgetArgNodes as

-- | Project a scoped 'Kind' from 'SNode', using a closed default on other sorts.
projK :: forall {d :: Nat} {n :: Nat}. SNode (Bounds d n) -> Kind (Bounds d n)
projK (SNK x) = x
projK (SNTy _) = KType
projK (SNCo _) = KType
projK (SNKCo _) = KType
projK (SNRCo _) = KType
projK (SNRArg _) = KType
projK (SNSubMultCo _) = KType
projK (SNSizeOrd _) = KType
projK (SNSizeSub _) = KType
projK (SNE _) = KType

-- | Project a raw 'R.Kind' from 'Node', using the matching closed default.
rawProjK :: Node -> R.Kind
rawProjK (NK x) = x
rawProjK (NTy _) = R.KType
rawProjK (NCo _) = R.KType
rawProjK (NKCo _) = R.KType
rawProjK (NRCo _) = R.KType
rawProjK (NRArg _) = R.KType
rawProjK (NSubMultCo _) = R.KType
rawProjK (NSizeOrd _) = R.KType
rawProjK (NSizeSub _) = R.KType
rawProjK (NE _) = R.KType

-- | 'projK' commutes with forgetting bounds.
forgetProjK :: forall {d :: Nat} {n :: Nat}. foreach (x :: SNode (Bounds d n)) -> forgetK (projK x) :~: rawProjK (forgetNode x)
forgetProjK (SNK _) = Refl
forgetProjK (SNTy _) = Refl
forgetProjK (SNCo _) = Refl
forgetProjK (SNKCo _) = Refl
forgetProjK (SNRCo _) = Refl
forgetProjK (SNRArg _) = Refl
forgetProjK (SNSubMultCo _) = Refl
forgetProjK (SNSizeOrd _) = Refl
forgetProjK (SNSizeSub _) = Refl
forgetProjK (SNE _) = Refl

-- | Project a scoped 'Ty' from 'SNode', using a closed default on other sorts.
projTy :: forall {d :: Nat} {n :: Nat}. SNode (Bounds d n) -> Ty (Bounds d n)
projTy (SNK _) = TMatchability
projTy (SNTy x) = x
projTy (SNCo _) = TMatchability
projTy (SNKCo _) = TMatchability
projTy (SNRCo _) = TMatchability
projTy (SNRArg _) = TMatchability
projTy (SNSubMultCo _) = TMatchability
projTy (SNSizeOrd _) = TMatchability
projTy (SNSizeSub _) = TMatchability
projTy (SNE _) = TMatchability

-- | Project a raw 'R.Ty' from 'Node', using the matching closed default.
rawProjTy :: Node -> R.Ty
rawProjTy (NK _) = R.TMatchability
rawProjTy (NTy x) = x
rawProjTy (NCo _) = R.TMatchability
rawProjTy (NKCo _) = R.TMatchability
rawProjTy (NRCo _) = R.TMatchability
rawProjTy (NRArg _) = R.TMatchability
rawProjTy (NSubMultCo _) = R.TMatchability
rawProjTy (NSizeOrd _) = R.TMatchability
rawProjTy (NSizeSub _) = R.TMatchability
rawProjTy (NE _) = R.TMatchability

-- | 'projTy' commutes with forgetting bounds.
forgetProjTy :: forall {d :: Nat} {n :: Nat}. foreach (x :: SNode (Bounds d n)) -> forgetTy (projTy x) :~: rawProjTy (forgetNode x)
forgetProjTy (SNK _) = Refl
forgetProjTy (SNTy _) = Refl
forgetProjTy (SNCo _) = Refl
forgetProjTy (SNKCo _) = Refl
forgetProjTy (SNRCo _) = Refl
forgetProjTy (SNRArg _) = Refl
forgetProjTy (SNSubMultCo _) = Refl
forgetProjTy (SNSizeOrd _) = Refl
forgetProjTy (SNSizeSub _) = Refl
forgetProjTy (SNE _) = Refl

-- | Project a scoped 'Co' from 'SNode', using a closed default on other sorts.
projCo :: forall {d :: Nat} {n :: Nat}. SNode (Bounds d n) -> Co (Bounds d n)
projCo (SNK _) = CoRefl TMatchability
projCo (SNTy _) = CoRefl TMatchability
projCo (SNCo x) = x
projCo (SNKCo _) = CoRefl TMatchability
projCo (SNRCo _) = CoRefl TMatchability
projCo (SNRArg _) = CoRefl TMatchability
projCo (SNSubMultCo _) = CoRefl TMatchability
projCo (SNSizeOrd _) = CoRefl TMatchability
projCo (SNSizeSub _) = CoRefl TMatchability
projCo (SNE _) = CoRefl TMatchability

-- | Project a raw 'R.Co' from 'Node', using the matching closed default.
rawProjCo :: Node -> R.Co
rawProjCo (NK _) = R.CoRefl R.TMatchability
rawProjCo (NTy _) = R.CoRefl R.TMatchability
rawProjCo (NCo x) = x
rawProjCo (NKCo _) = R.CoRefl R.TMatchability
rawProjCo (NRCo _) = R.CoRefl R.TMatchability
rawProjCo (NRArg _) = R.CoRefl R.TMatchability
rawProjCo (NSubMultCo _) = R.CoRefl R.TMatchability
rawProjCo (NSizeOrd _) = R.CoRefl R.TMatchability
rawProjCo (NSizeSub _) = R.CoRefl R.TMatchability
rawProjCo (NE _) = R.CoRefl R.TMatchability

-- | 'projCo' commutes with forgetting bounds.
forgetProjCo :: forall {d :: Nat} {n :: Nat}. foreach (x :: SNode (Bounds d n)) -> forgetCo (projCo x) :~: rawProjCo (forgetNode x)
forgetProjCo (SNK _) = Refl
forgetProjCo (SNTy _) = Refl
forgetProjCo (SNCo _) = Refl
forgetProjCo (SNKCo _) = Refl
forgetProjCo (SNRCo _) = Refl
forgetProjCo (SNRArg _) = Refl
forgetProjCo (SNSubMultCo _) = Refl
forgetProjCo (SNSizeOrd _) = Refl
forgetProjCo (SNSizeSub _) = Refl
forgetProjCo (SNE _) = Refl

-- | Project a scoped 'KCo' from 'SNode', using a closed default on other sorts.
projKCo :: forall {d :: Nat} {n :: Nat}. SNode (Bounds d n) -> KCo (Bounds d n)
projKCo (SNK _) = KCoRefl KType
projKCo (SNTy _) = KCoRefl KType
projKCo (SNCo _) = KCoRefl KType
projKCo (SNKCo x) = x
projKCo (SNRCo _) = KCoRefl KType
projKCo (SNRArg _) = KCoRefl KType
projKCo (SNSubMultCo _) = KCoRefl KType
projKCo (SNSizeOrd _) = KCoRefl KType
projKCo (SNSizeSub _) = KCoRefl KType
projKCo (SNE _) = KCoRefl KType

-- | Project a raw 'R.KCo' from 'Node', using the matching closed default.
rawProjKCo :: Node -> R.KCo
rawProjKCo (NK _) = R.KCoRefl R.KType
rawProjKCo (NTy _) = R.KCoRefl R.KType
rawProjKCo (NCo _) = R.KCoRefl R.KType
rawProjKCo (NKCo x) = x
rawProjKCo (NRCo _) = R.KCoRefl R.KType
rawProjKCo (NRArg _) = R.KCoRefl R.KType
rawProjKCo (NSubMultCo _) = R.KCoRefl R.KType
rawProjKCo (NSizeOrd _) = R.KCoRefl R.KType
rawProjKCo (NSizeSub _) = R.KCoRefl R.KType
rawProjKCo (NE _) = R.KCoRefl R.KType

-- | 'projKCo' commutes with forgetting bounds.
forgetProjKCo :: forall {d :: Nat} {n :: Nat}. foreach (x :: SNode (Bounds d n)) -> forgetKCo (projKCo x) :~: rawProjKCo (forgetNode x)
forgetProjKCo (SNK _) = Refl
forgetProjKCo (SNTy _) = Refl
forgetProjKCo (SNCo _) = Refl
forgetProjKCo (SNKCo _) = Refl
forgetProjKCo (SNRCo _) = Refl
forgetProjKCo (SNRArg _) = Refl
forgetProjKCo (SNSubMultCo _) = Refl
forgetProjKCo (SNSizeOrd _) = Refl
forgetProjKCo (SNSizeSub _) = Refl
forgetProjKCo (SNE _) = Refl

-- | Project a scoped 'RCo' from 'SNode', using a closed default on other sorts.
projRCo :: forall {d :: Nat} {n :: Nat}. SNode (Bounds d n) -> RCo (Bounds d n)
projRCo (SNK _) = RCoRefl TMatchability
projRCo (SNTy _) = RCoRefl TMatchability
projRCo (SNCo _) = RCoRefl TMatchability
projRCo (SNKCo _) = RCoRefl TMatchability
projRCo (SNRCo x) = x
projRCo (SNRArg _) = RCoRefl TMatchability
projRCo (SNSubMultCo _) = RCoRefl TMatchability
projRCo (SNSizeOrd _) = RCoRefl TMatchability
projRCo (SNSizeSub _) = RCoRefl TMatchability
projRCo (SNE _) = RCoRefl TMatchability

-- | Project a raw 'R.RCo' from 'Node', using the matching closed default.
rawProjRCo :: Node -> R.RCo
rawProjRCo (NK _) = R.RCoRefl R.TMatchability
rawProjRCo (NTy _) = R.RCoRefl R.TMatchability
rawProjRCo (NCo _) = R.RCoRefl R.TMatchability
rawProjRCo (NKCo _) = R.RCoRefl R.TMatchability
rawProjRCo (NRCo x) = x
rawProjRCo (NRArg _) = R.RCoRefl R.TMatchability
rawProjRCo (NSubMultCo _) = R.RCoRefl R.TMatchability
rawProjRCo (NSizeOrd _) = R.RCoRefl R.TMatchability
rawProjRCo (NSizeSub _) = R.RCoRefl R.TMatchability
rawProjRCo (NE _) = R.RCoRefl R.TMatchability

-- | 'projRCo' commutes with forgetting bounds.
forgetProjRCo :: forall {d :: Nat} {n :: Nat}. foreach (x :: SNode (Bounds d n)) -> forgetRCo (projRCo x) :~: rawProjRCo (forgetNode x)
forgetProjRCo (SNK _) = Refl
forgetProjRCo (SNTy _) = Refl
forgetProjRCo (SNCo _) = Refl
forgetProjRCo (SNKCo _) = Refl
forgetProjRCo (SNRCo _) = Refl
forgetProjRCo (SNRArg _) = Refl
forgetProjRCo (SNSubMultCo _) = Refl
forgetProjRCo (SNSizeOrd _) = Refl
forgetProjRCo (SNSizeSub _) = Refl
forgetProjRCo (SNE _) = Refl

-- | Project a scoped 'RArg' from 'SNode', using a closed default on other sorts.
projRArg :: forall {d :: Nat} {n :: Nat}. SNode (Bounds d n) -> RArg (Bounds d n)
projRArg (SNK _) = RAPhant TMatchability TMatchability
projRArg (SNTy _) = RAPhant TMatchability TMatchability
projRArg (SNCo _) = RAPhant TMatchability TMatchability
projRArg (SNKCo _) = RAPhant TMatchability TMatchability
projRArg (SNRCo _) = RAPhant TMatchability TMatchability
projRArg (SNRArg x) = x
projRArg (SNSubMultCo _) = RAPhant TMatchability TMatchability
projRArg (SNSizeOrd _) = RAPhant TMatchability TMatchability
projRArg (SNSizeSub _) = RAPhant TMatchability TMatchability
projRArg (SNE _) = RAPhant TMatchability TMatchability

-- | Project a raw 'R.RArg' from 'Node', using the matching closed default.
rawProjRArg :: Node -> R.RArg
rawProjRArg (NK _) = R.RAPhant R.TMatchability R.TMatchability
rawProjRArg (NTy _) = R.RAPhant R.TMatchability R.TMatchability
rawProjRArg (NCo _) = R.RAPhant R.TMatchability R.TMatchability
rawProjRArg (NKCo _) = R.RAPhant R.TMatchability R.TMatchability
rawProjRArg (NRCo _) = R.RAPhant R.TMatchability R.TMatchability
rawProjRArg (NRArg x) = x
rawProjRArg (NSubMultCo _) = R.RAPhant R.TMatchability R.TMatchability
rawProjRArg (NSizeOrd _) = R.RAPhant R.TMatchability R.TMatchability
rawProjRArg (NSizeSub _) = R.RAPhant R.TMatchability R.TMatchability
rawProjRArg (NE _) = R.RAPhant R.TMatchability R.TMatchability

-- | 'projRArg' commutes with forgetting bounds.
forgetProjRArg :: forall {d :: Nat} {n :: Nat}. foreach (x :: SNode (Bounds d n)) -> forgetRArg (projRArg x) :~: rawProjRArg (forgetNode x)
forgetProjRArg (SNK _) = Refl
forgetProjRArg (SNTy _) = Refl
forgetProjRArg (SNCo _) = Refl
forgetProjRArg (SNKCo _) = Refl
forgetProjRArg (SNRCo _) = Refl
forgetProjRArg (SNRArg _) = Refl
forgetProjRArg (SNSubMultCo _) = Refl
forgetProjRArg (SNSizeOrd _) = Refl
forgetProjRArg (SNSizeSub _) = Refl
forgetProjRArg (SNE _) = Refl

-- | Project a scoped 'SubMultCo' from 'SNode', using a closed default on other sorts.
projSubMultCo :: forall {d :: Nat} {n :: Nat}. SNode (Bounds d n) -> SubMultCo (Bounds d n)
projSubMultCo (SNK _) = SMCoRefl TMatchability
projSubMultCo (SNTy _) = SMCoRefl TMatchability
projSubMultCo (SNCo _) = SMCoRefl TMatchability
projSubMultCo (SNKCo _) = SMCoRefl TMatchability
projSubMultCo (SNRCo _) = SMCoRefl TMatchability
projSubMultCo (SNRArg _) = SMCoRefl TMatchability
projSubMultCo (SNSubMultCo x) = x
projSubMultCo (SNSizeOrd _) = SMCoRefl TMatchability
projSubMultCo (SNSizeSub _) = SMCoRefl TMatchability
projSubMultCo (SNE _) = SMCoRefl TMatchability

-- | Project a raw 'R.SubMultCo' from 'Node', using the matching closed default.
rawProjSubMultCo :: Node -> R.SubMultCo
rawProjSubMultCo (NK _) = R.SMCoRefl R.TMatchability
rawProjSubMultCo (NTy _) = R.SMCoRefl R.TMatchability
rawProjSubMultCo (NCo _) = R.SMCoRefl R.TMatchability
rawProjSubMultCo (NKCo _) = R.SMCoRefl R.TMatchability
rawProjSubMultCo (NRCo _) = R.SMCoRefl R.TMatchability
rawProjSubMultCo (NRArg _) = R.SMCoRefl R.TMatchability
rawProjSubMultCo (NSubMultCo x) = x
rawProjSubMultCo (NSizeOrd _) = R.SMCoRefl R.TMatchability
rawProjSubMultCo (NSizeSub _) = R.SMCoRefl R.TMatchability
rawProjSubMultCo (NE _) = R.SMCoRefl R.TMatchability

-- | 'projSubMultCo' commutes with forgetting bounds.
forgetProjSubMultCo :: forall {d :: Nat} {n :: Nat}. foreach (x :: SNode (Bounds d n)) -> forgetSubMultCo (projSubMultCo x) :~: rawProjSubMultCo (forgetNode x)
forgetProjSubMultCo (SNK _) = Refl
forgetProjSubMultCo (SNTy _) = Refl
forgetProjSubMultCo (SNCo _) = Refl
forgetProjSubMultCo (SNKCo _) = Refl
forgetProjSubMultCo (SNRCo _) = Refl
forgetProjSubMultCo (SNRArg _) = Refl
forgetProjSubMultCo (SNSubMultCo _) = Refl
forgetProjSubMultCo (SNSizeOrd _) = Refl
forgetProjSubMultCo (SNSizeSub _) = Refl
forgetProjSubMultCo (SNE _) = Refl

-- | Project a scoped 'SizeOrdEv' from 'SNode', using a closed default on other sorts.
projSizeOrd :: forall {d :: Nat} {n :: Nat}. SNode (Bounds d n) -> SizeOrdEv (Bounds d n)
projSizeOrd (SNK _) = SOrdReflLe R.SortSize TSize0
projSizeOrd (SNTy _) = SOrdReflLe R.SortSize TSize0
projSizeOrd (SNCo _) = SOrdReflLe R.SortSize TSize0
projSizeOrd (SNKCo _) = SOrdReflLe R.SortSize TSize0
projSizeOrd (SNRCo _) = SOrdReflLe R.SortSize TSize0
projSizeOrd (SNRArg _) = SOrdReflLe R.SortSize TSize0
projSizeOrd (SNSubMultCo _) = SOrdReflLe R.SortSize TSize0
projSizeOrd (SNSizeOrd x) = x
projSizeOrd (SNSizeSub _) = SOrdReflLe R.SortSize TSize0
projSizeOrd (SNE _) = SOrdReflLe R.SortSize TSize0

-- | Project a raw 'R.SizeOrdEv' from 'Node', using the matching closed default.
rawProjSizeOrd :: Node -> R.SizeOrdEv
rawProjSizeOrd (NK _) = R.SOrdReflLe R.SortSize R.TSize0
rawProjSizeOrd (NTy _) = R.SOrdReflLe R.SortSize R.TSize0
rawProjSizeOrd (NCo _) = R.SOrdReflLe R.SortSize R.TSize0
rawProjSizeOrd (NKCo _) = R.SOrdReflLe R.SortSize R.TSize0
rawProjSizeOrd (NRCo _) = R.SOrdReflLe R.SortSize R.TSize0
rawProjSizeOrd (NRArg _) = R.SOrdReflLe R.SortSize R.TSize0
rawProjSizeOrd (NSubMultCo _) = R.SOrdReflLe R.SortSize R.TSize0
rawProjSizeOrd (NSizeOrd x) = x
rawProjSizeOrd (NSizeSub _) = R.SOrdReflLe R.SortSize R.TSize0
rawProjSizeOrd (NE _) = R.SOrdReflLe R.SortSize R.TSize0

-- | 'projSizeOrd' commutes with forgetting bounds.
forgetProjSizeOrd :: forall {d :: Nat} {n :: Nat}. foreach (x :: SNode (Bounds d n)) -> forgetSizeOrd (projSizeOrd x) :~: rawProjSizeOrd (forgetNode x)
forgetProjSizeOrd (SNK _) = Refl
forgetProjSizeOrd (SNTy _) = Refl
forgetProjSizeOrd (SNCo _) = Refl
forgetProjSizeOrd (SNKCo _) = Refl
forgetProjSizeOrd (SNRCo _) = Refl
forgetProjSizeOrd (SNRArg _) = Refl
forgetProjSizeOrd (SNSubMultCo _) = Refl
forgetProjSizeOrd (SNSizeOrd _) = Refl
forgetProjSizeOrd (SNSizeSub _) = Refl
forgetProjSizeOrd (SNE _) = Refl

-- | Project a scoped 'SizeSubEv' from 'SNode', using a closed default on other sorts.
projSizeSub :: forall {d :: Nat} {n :: Nat}. SNode (Bounds d n) -> SizeSubEv (Bounds d n)
projSizeSub (SNK _) = SubRefl TSize
projSizeSub (SNTy _) = SubRefl TSize
projSizeSub (SNCo _) = SubRefl TSize
projSizeSub (SNKCo _) = SubRefl TSize
projSizeSub (SNRCo _) = SubRefl TSize
projSizeSub (SNRArg _) = SubRefl TSize
projSizeSub (SNSubMultCo _) = SubRefl TSize
projSizeSub (SNSizeOrd _) = SubRefl TSize
projSizeSub (SNSizeSub x) = x
projSizeSub (SNE _) = SubRefl TSize

-- | Project a raw 'R.SizeSubEv' from 'Node', using the matching closed default.
rawProjSizeSub :: Node -> R.SizeSubEv
rawProjSizeSub (NK _) = R.SubRefl R.TSize
rawProjSizeSub (NTy _) = R.SubRefl R.TSize
rawProjSizeSub (NCo _) = R.SubRefl R.TSize
rawProjSizeSub (NKCo _) = R.SubRefl R.TSize
rawProjSizeSub (NRCo _) = R.SubRefl R.TSize
rawProjSizeSub (NRArg _) = R.SubRefl R.TSize
rawProjSizeSub (NSubMultCo _) = R.SubRefl R.TSize
rawProjSizeSub (NSizeOrd _) = R.SubRefl R.TSize
rawProjSizeSub (NSizeSub x) = x
rawProjSizeSub (NE _) = R.SubRefl R.TSize

-- | 'projSizeSub' commutes with forgetting bounds.
forgetProjSizeSub :: forall {d :: Nat} {n :: Nat}. foreach (x :: SNode (Bounds d n)) -> forgetSizeSub (projSizeSub x) :~: rawProjSizeSub (forgetNode x)
forgetProjSizeSub (SNK _) = Refl
forgetProjSizeSub (SNTy _) = Refl
forgetProjSizeSub (SNCo _) = Refl
forgetProjSizeSub (SNKCo _) = Refl
forgetProjSizeSub (SNRCo _) = Refl
forgetProjSizeSub (SNRArg _) = Refl
forgetProjSizeSub (SNSubMultCo _) = Refl
forgetProjSizeSub (SNSizeOrd _) = Refl
forgetProjSizeSub (SNSizeSub _) = Refl
forgetProjSizeSub (SNE _) = Refl

-- | Project a scoped 'Expr' from 'SNode', using a closed default on other sorts.
projE :: forall {d :: Nat} {n :: Nat}. SNode (Bounds d n) -> Expr (Bounds d n)
projE (SNK _) = EMatch R.Matchable
projE (SNTy _) = EMatch R.Matchable
projE (SNCo _) = EMatch R.Matchable
projE (SNKCo _) = EMatch R.Matchable
projE (SNRCo _) = EMatch R.Matchable
projE (SNRArg _) = EMatch R.Matchable
projE (SNSubMultCo _) = EMatch R.Matchable
projE (SNSizeOrd _) = EMatch R.Matchable
projE (SNSizeSub _) = EMatch R.Matchable
projE (SNE x) = x

-- | Project a raw 'R.Expr' from 'Node', using the matching closed default.
rawProjE :: Node -> R.Expr
rawProjE (NK _) = R.EMatch R.Matchable
rawProjE (NTy _) = R.EMatch R.Matchable
rawProjE (NCo _) = R.EMatch R.Matchable
rawProjE (NKCo _) = R.EMatch R.Matchable
rawProjE (NRCo _) = R.EMatch R.Matchable
rawProjE (NRArg _) = R.EMatch R.Matchable
rawProjE (NSubMultCo _) = R.EMatch R.Matchable
rawProjE (NSizeOrd _) = R.EMatch R.Matchable
rawProjE (NSizeSub _) = R.EMatch R.Matchable
rawProjE (NE x) = x

-- | 'projE' commutes with forgetting bounds.
forgetProjE :: forall {d :: Nat} {n :: Nat}. foreach (x :: SNode (Bounds d n)) -> forgetE (projE x) :~: rawProjE (forgetNode x)
forgetProjE (SNK _) = Refl
forgetProjE (SNTy _) = Refl
forgetProjE (SNCo _) = Refl
forgetProjE (SNKCo _) = Refl
forgetProjE (SNRCo _) = Refl
forgetProjE (SNRArg _) = Refl
forgetProjE (SNSubMultCo _) = Refl
forgetProjE (SNSizeOrd _) = Refl
forgetProjE (SNSizeSub _) = Refl
forgetProjE (SNE _) = Refl

-- | Project a list of scoped 'Ty' values from 'List (SNode s)'.
projTys :: forall {d :: Nat} {n :: Nat}. List (SNode (Bounds d n)) -> List (Ty (Bounds d n))
projTys [] = []
projTys (x : xs) = projTy x : projTys xs

-- | Project a list of raw 'R.Ty' values from 'List Node'.
rawProjTys :: List Node -> List R.Ty
rawProjTys [] = []
rawProjTys (x : xs) = rawProjTy x : rawProjTys xs

-- | 'projTys' commutes with forgetting bounds.
forgetProjTys :: forall {d :: Nat} {n :: Nat}. foreach (xs :: List (SNode (Bounds d n))) -> forgetTys (projTys xs) :~: rawProjTys (forgetNodes xs)
forgetProjTys [] = Refl
forgetProjTys (x : xs) = case forgetProjTy x of Refl -> case forgetProjTys xs of Refl -> Refl

-- | Project a list of scoped 'Co' values from 'List (SNode s)'.
projCos :: forall {d :: Nat} {n :: Nat}. List (SNode (Bounds d n)) -> List (Co (Bounds d n))
projCos [] = []
projCos (x : xs) = projCo x : projCos xs

-- | Project a list of raw 'R.Co' values from 'List Node'.
rawProjCos :: List Node -> List R.Co
rawProjCos [] = []
rawProjCos (x : xs) = rawProjCo x : rawProjCos xs

-- | 'projCos' commutes with forgetting bounds.
forgetProjCos :: forall {d :: Nat} {n :: Nat}. foreach (xs :: List (SNode (Bounds d n))) -> forgetCos (projCos xs) :~: rawProjCos (forgetNodes xs)
forgetProjCos [] = Refl
forgetProjCos (x : xs) = case forgetProjCo x of Refl -> case forgetProjCos xs of Refl -> Refl

-- | Project a list of scoped 'RArg' values from 'List (SNode s)'.
projRArgs :: forall {d :: Nat} {n :: Nat}. List (SNode (Bounds d n)) -> List (RArg (Bounds d n))
projRArgs [] = []
projRArgs (x : xs) = projRArg x : projRArgs xs

-- | Project a list of raw 'R.RArg' values from 'List Node'.
rawProjRArgs :: List Node -> List R.RArg
rawProjRArgs [] = []
rawProjRArgs (x : xs) = rawProjRArg x : rawProjRArgs xs

-- | 'projRArgs' commutes with forgetting bounds.
forgetProjRArgs :: forall {d :: Nat} {n :: Nat}. foreach (xs :: List (SNode (Bounds d n))) -> forgetRArgs (projRArgs xs) :~: rawProjRArgs (forgetNodes xs)
forgetProjRArgs [] = Refl
forgetProjRArgs (x : xs) = case forgetProjRArg x of Refl -> case forgetProjRArgs xs of Refl -> Refl

-- | Project a list of scoped 'Expr' values from 'List (SNode s)'.
projEs :: forall {d :: Nat} {n :: Nat}. List (SNode (Bounds d n)) -> List (Expr (Bounds d n))
projEs [] = []
projEs (x : xs) = projE x : projEs xs

-- | Project a list of raw 'R.Expr' values from 'List Node'.
rawProjEs :: List Node -> List R.Expr
rawProjEs [] = []
rawProjEs (x : xs) = rawProjE x : rawProjEs xs

-- | 'projEs' commutes with forgetting bounds.
forgetProjEs :: forall {d :: Nat} {n :: Nat}. foreach (xs :: List (SNode (Bounds d n))) -> forgetEs (projEs xs) :~: rawProjEs (forgetNodes xs)
forgetProjEs [] = Refl
forgetProjEs (x : xs) = case forgetProjE x of Refl -> case forgetProjEs xs of Refl -> Refl

atArg0 :: forall {d :: Nat} {n :: Nat}. List (SArgNode (Bounds d n)) -> SArgNode (Bounds d n)
atArg0 (x : _) = x
atArg0 [] = SANOne (SNK KType)
rawAtArg0 :: List ArgNode -> ArgNode
rawAtArg0 (x : _) = x
rawAtArg0 [] = ANOne (NK R.KType)
forgetAtArg0 :: forall {d :: Nat} {n :: Nat}. foreach (xs :: List (SArgNode (Bounds d n))) -> forgetArgNode (atArg0 xs) :~: rawAtArg0 (forgetArgNodes xs)
forgetAtArg0 (_ : _) = Refl
forgetAtArg0 [] = Refl

atArg1 :: forall {d :: Nat} {n :: Nat}. List (SArgNode (Bounds d n)) -> SArgNode (Bounds d n)
atArg1 (_ : xs) = atArg0 xs
atArg1 [] = SANOne (SNK KType)
rawAtArg1 :: List ArgNode -> ArgNode
rawAtArg1 (_ : xs) = rawAtArg0 xs
rawAtArg1 [] = ANOne (NK R.KType)
forgetAtArg1 :: forall {d :: Nat} {n :: Nat}. foreach (xs :: List (SArgNode (Bounds d n))) -> forgetArgNode (atArg1 xs) :~: rawAtArg1 (forgetArgNodes xs)
forgetAtArg1 (_ : xs) = forgetAtArg0 xs
forgetAtArg1 [] = Refl

atArg2 :: forall {d :: Nat} {n :: Nat}. List (SArgNode (Bounds d n)) -> SArgNode (Bounds d n)
atArg2 (_ : xs) = atArg1 xs
atArg2 [] = SANOne (SNK KType)
rawAtArg2 :: List ArgNode -> ArgNode
rawAtArg2 (_ : xs) = rawAtArg1 xs
rawAtArg2 [] = ANOne (NK R.KType)
forgetAtArg2 :: forall {d :: Nat} {n :: Nat}. foreach (xs :: List (SArgNode (Bounds d n))) -> forgetArgNode (atArg2 xs) :~: rawAtArg2 (forgetArgNodes xs)
forgetAtArg2 (_ : xs) = forgetAtArg1 xs
forgetAtArg2 [] = Refl

atArg3 :: forall {d :: Nat} {n :: Nat}. List (SArgNode (Bounds d n)) -> SArgNode (Bounds d n)
atArg3 (_ : xs) = atArg2 xs
atArg3 [] = SANOne (SNK KType)
rawAtArg3 :: List ArgNode -> ArgNode
rawAtArg3 (_ : xs) = rawAtArg2 xs
rawAtArg3 [] = ANOne (NK R.KType)
forgetAtArg3 :: forall {d :: Nat} {n :: Nat}. foreach (xs :: List (SArgNode (Bounds d n))) -> forgetArgNode (atArg3 xs) :~: rawAtArg3 (forgetArgNodes xs)
forgetAtArg3 (_ : xs) = forgetAtArg2 xs
forgetAtArg3 [] = Refl

atArg4 :: forall {d :: Nat} {n :: Nat}. List (SArgNode (Bounds d n)) -> SArgNode (Bounds d n)
atArg4 (_ : xs) = atArg3 xs
atArg4 [] = SANOne (SNK KType)
rawAtArg4 :: List ArgNode -> ArgNode
rawAtArg4 (_ : xs) = rawAtArg3 xs
rawAtArg4 [] = ANOne (NK R.KType)
forgetAtArg4 :: forall {d :: Nat} {n :: Nat}. foreach (xs :: List (SArgNode (Bounds d n))) -> forgetArgNode (atArg4 xs) :~: rawAtArg4 (forgetArgNodes xs)
forgetAtArg4 (_ : xs) = forgetAtArg3 xs
forgetAtArg4 [] = Refl

atArg5 :: forall {d :: Nat} {n :: Nat}. List (SArgNode (Bounds d n)) -> SArgNode (Bounds d n)
atArg5 (_ : xs) = atArg4 xs
atArg5 [] = SANOne (SNK KType)
rawAtArg5 :: List ArgNode -> ArgNode
rawAtArg5 (_ : xs) = rawAtArg4 xs
rawAtArg5 [] = ANOne (NK R.KType)
forgetAtArg5 :: forall {d :: Nat} {n :: Nat}. foreach (xs :: List (SArgNode (Bounds d n))) -> forgetArgNode (atArg5 xs) :~: rawAtArg5 (forgetArgNodes xs)
forgetAtArg5 (_ : xs) = forgetAtArg4 xs
forgetAtArg5 [] = Refl

atArg6 :: forall {d :: Nat} {n :: Nat}. List (SArgNode (Bounds d n)) -> SArgNode (Bounds d n)
atArg6 (_ : xs) = atArg5 xs
atArg6 [] = SANOne (SNK KType)
rawAtArg6 :: List ArgNode -> ArgNode
rawAtArg6 (_ : xs) = rawAtArg5 xs
rawAtArg6 [] = ANOne (NK R.KType)
forgetAtArg6 :: forall {d :: Nat} {n :: Nat}. foreach (xs :: List (SArgNode (Bounds d n))) -> forgetArgNode (atArg6 xs) :~: rawAtArg6 (forgetArgNodes xs)
forgetAtArg6 (_ : xs) = forgetAtArg5 xs
forgetAtArg6 [] = Refl

getOne :: forall {d :: Nat} {n :: Nat}. SArgNode (Bounds d n) -> SNode (Bounds d n)
getOne (SANOne x) = x
getOne (SANMany _) = SNK KType
getOne (SANUnder _) = SNK KType

rawGetOne :: ArgNode -> Node
rawGetOne (ANOne x) = x
rawGetOne (ANMany _) = NK R.KType
rawGetOne (ANUnder _) = NK R.KType

forgetGetOne :: forall {d :: Nat} {n :: Nat}. foreach (a :: SArgNode (Bounds d n)) -> forgetNode (getOne a) :~: rawGetOne (forgetArgNode a)
forgetGetOne (SANOne _) = Refl
forgetGetOne (SANMany _) = Refl
forgetGetOne (SANUnder _) = Refl

getMany :: forall {d :: Nat} {n :: Nat}. SArgNode (Bounds d n) -> List (SNode (Bounds d n))
getMany (SANMany xs) = xs
getMany (SANOne _) = []
getMany (SANUnder _) = []

rawGetMany :: ArgNode -> List Node
rawGetMany (ANMany xs) = xs
rawGetMany (ANOne _) = []
rawGetMany (ANUnder _) = []

forgetGetMany :: forall {d :: Nat} {n :: Nat}. foreach (a :: SArgNode (Bounds d n)) -> forgetNodes (getMany a) :~: rawGetMany (forgetArgNode a)
forgetGetMany (SANMany _) = Refl
forgetGetMany (SANOne _) = Refl
forgetGetMany (SANUnder _) = Refl

getUnderOne :: forall {d :: Nat} {n :: Nat}. SArgNode (Bounds d n) -> SNode (Bounds (Succ d) (Succ n))
getUnderOne (SANUnder a) = getOne a
getUnderOne (SANOne _) = SNK KType
getUnderOne (SANMany _) = SNK KType

rawGetUnderOne :: ArgNode -> Node
rawGetUnderOne (ANUnder a) = rawGetOne a
rawGetUnderOne (ANOne _) = NK R.KType
rawGetUnderOne (ANMany _) = NK R.KType

forgetGetUnderOne :: forall {d :: Nat} {n :: Nat}. foreach (a :: SArgNode (Bounds d n)) -> forgetNode (getUnderOne a) :~: rawGetUnderOne (forgetArgNode a)
forgetGetUnderOne (SANUnder a) = forgetGetOne a
forgetGetUnderOne (SANOne _) = Refl
forgetGetUnderOne (SANMany _) = Refl

getUnderMany :: forall {d :: Nat} {n :: Nat}. SArgNode (Bounds d n) -> List (SNode (Bounds (Succ d) (Succ n)))
getUnderMany (SANUnder a) = getMany a
getUnderMany (SANOne _) = []
getUnderMany (SANMany _) = []

rawGetUnderMany :: ArgNode -> List Node
rawGetUnderMany (ANUnder a) = rawGetMany a
rawGetUnderMany (ANOne _) = []
rawGetUnderMany (ANMany _) = []

forgetGetUnderMany :: forall {d :: Nat} {n :: Nat}. foreach (a :: SArgNode (Bounds d n)) -> forgetNodes (getUnderMany a) :~: rawGetUnderMany (forgetArgNode a)
forgetGetUnderMany (SANUnder a) = forgetGetMany a
forgetGetUnderMany (SANOne _) = Refl
forgetGetUnderMany (SANMany _) = Refl

getUnder2One :: forall {d :: Nat} {n :: Nat}. SArgNode (Bounds d n) -> SNode (Bounds (Succ (Succ d)) (Succ (Succ n)))
getUnder2One (SANUnder a) = getUnderOne a
getUnder2One (SANOne _) = SNK KType
getUnder2One (SANMany _) = SNK KType

rawGetUnder2One :: ArgNode -> Node
rawGetUnder2One (ANUnder a) = rawGetUnderOne a
rawGetUnder2One (ANOne _) = NK R.KType
rawGetUnder2One (ANMany _) = NK R.KType

forgetGetUnder2One :: forall {d :: Nat} {n :: Nat}. foreach (a :: SArgNode (Bounds d n)) -> forgetNode (getUnder2One a) :~: rawGetUnder2One (forgetArgNode a)
forgetGetUnder2One (SANUnder a) = forgetGetUnderOne a
forgetGetUnder2One (SANOne _) = Refl
forgetGetUnder2One (SANMany _) = Refl

getUnder2Many :: forall {d :: Nat} {n :: Nat}. SArgNode (Bounds d n) -> List (SNode (Bounds (Succ (Succ d)) (Succ (Succ n))))
getUnder2Many (SANUnder a) = getUnderMany a
getUnder2Many (SANOne _) = []
getUnder2Many (SANMany _) = []

rawGetUnder2Many :: ArgNode -> List Node
rawGetUnder2Many (ANUnder a) = rawGetUnderMany a
rawGetUnder2Many (ANOne _) = []
rawGetUnder2Many (ANMany _) = []

forgetGetUnder2Many :: forall {d :: Nat} {n :: Nat}. foreach (a :: SArgNode (Bounds d n)) -> forgetNodes (getUnder2Many a) :~: rawGetUnder2Many (forgetArgNode a)
forgetGetUnder2Many (SANUnder a) = forgetGetUnderMany a
forgetGetUnder2Many (SANOne _) = Refl
forgetGetUnder2Many (SANMany _) = Refl

pCo :: forall {d :: Nat} {n :: Nat}. SArgNode (Bounds d n) -> Co (Bounds d n)
pCo a = projCo (getOne a)
rawPCo :: ArgNode -> R.Co
rawPCo a = rawProjCo (rawGetOne a)
forgetPCo :: forall {d :: Nat} {n :: Nat}. foreach (a :: SArgNode (Bounds d n)) -> forgetCo (pCo a) :~: rawPCo (forgetArgNode a)
forgetPCo a = case forgetGetOne a of Refl -> forgetProjCo (getOne a)

pCos :: forall {d :: Nat} {n :: Nat}. SArgNode (Bounds d n) -> List (Co (Bounds d n))
pCos a = projCos (getMany a)
rawPCos :: ArgNode -> List R.Co
rawPCos a = rawProjCos (rawGetMany a)
forgetPCos :: forall {d :: Nat} {n :: Nat}. foreach (a :: SArgNode (Bounds d n)) -> forgetCos (pCos a) :~: rawPCos (forgetArgNode a)
forgetPCos a = case forgetGetMany a of Refl -> forgetProjCos (getMany a)

pE :: forall {d :: Nat} {n :: Nat}. SArgNode (Bounds d n) -> Expr (Bounds d n)
pE a = projE (getOne a)
rawPE :: ArgNode -> R.Expr
rawPE a = rawProjE (rawGetOne a)
forgetPE :: forall {d :: Nat} {n :: Nat}. foreach (a :: SArgNode (Bounds d n)) -> forgetE (pE a) :~: rawPE (forgetArgNode a)
forgetPE a = case forgetGetOne a of Refl -> forgetProjE (getOne a)

pEs :: forall {d :: Nat} {n :: Nat}. SArgNode (Bounds d n) -> List (Expr (Bounds d n))
pEs a = projEs (getMany a)
rawPEs :: ArgNode -> List R.Expr
rawPEs a = rawProjEs (rawGetMany a)
forgetPEs :: forall {d :: Nat} {n :: Nat}. foreach (a :: SArgNode (Bounds d n)) -> forgetEs (pEs a) :~: rawPEs (forgetArgNode a)
forgetPEs a = case forgetGetMany a of Refl -> forgetProjEs (getMany a)

pK :: forall {d :: Nat} {n :: Nat}. SArgNode (Bounds d n) -> Kind (Bounds d n)
pK a = projK (getOne a)
rawPK :: ArgNode -> R.Kind
rawPK a = rawProjK (rawGetOne a)
forgetPK :: forall {d :: Nat} {n :: Nat}. foreach (a :: SArgNode (Bounds d n)) -> forgetK (pK a) :~: rawPK (forgetArgNode a)
forgetPK a = case forgetGetOne a of Refl -> forgetProjK (getOne a)

pKCo :: forall {d :: Nat} {n :: Nat}. SArgNode (Bounds d n) -> KCo (Bounds d n)
pKCo a = projKCo (getOne a)
rawPKCo :: ArgNode -> R.KCo
rawPKCo a = rawProjKCo (rawGetOne a)
forgetPKCo :: forall {d :: Nat} {n :: Nat}. foreach (a :: SArgNode (Bounds d n)) -> forgetKCo (pKCo a) :~: rawPKCo (forgetArgNode a)
forgetPKCo a = case forgetGetOne a of Refl -> forgetProjKCo (getOne a)

pRArgs :: forall {d :: Nat} {n :: Nat}. SArgNode (Bounds d n) -> List (RArg (Bounds d n))
pRArgs a = projRArgs (getMany a)
rawPRArgs :: ArgNode -> List R.RArg
rawPRArgs a = rawProjRArgs (rawGetMany a)
forgetPRArgs :: forall {d :: Nat} {n :: Nat}. foreach (a :: SArgNode (Bounds d n)) -> forgetRArgs (pRArgs a) :~: rawPRArgs (forgetArgNode a)
forgetPRArgs a = case forgetGetMany a of Refl -> forgetProjRArgs (getMany a)

pRCo :: forall {d :: Nat} {n :: Nat}. SArgNode (Bounds d n) -> RCo (Bounds d n)
pRCo a = projRCo (getOne a)
rawPRCo :: ArgNode -> R.RCo
rawPRCo a = rawProjRCo (rawGetOne a)
forgetPRCo :: forall {d :: Nat} {n :: Nat}. foreach (a :: SArgNode (Bounds d n)) -> forgetRCo (pRCo a) :~: rawPRCo (forgetArgNode a)
forgetPRCo a = case forgetGetOne a of Refl -> forgetProjRCo (getOne a)

pSubMultCo :: forall {d :: Nat} {n :: Nat}. SArgNode (Bounds d n) -> SubMultCo (Bounds d n)
pSubMultCo a = projSubMultCo (getOne a)
rawPSubMultCo :: ArgNode -> R.SubMultCo
rawPSubMultCo a = rawProjSubMultCo (rawGetOne a)
forgetPSubMultCo :: forall {d :: Nat} {n :: Nat}. foreach (a :: SArgNode (Bounds d n)) -> forgetSubMultCo (pSubMultCo a) :~: rawPSubMultCo (forgetArgNode a)
forgetPSubMultCo a = case forgetGetOne a of Refl -> forgetProjSubMultCo (getOne a)

pSizeOrd :: forall {d :: Nat} {n :: Nat}. SArgNode (Bounds d n) -> SizeOrdEv (Bounds d n)
pSizeOrd a = projSizeOrd (getOne a)
rawPSizeOrd :: ArgNode -> R.SizeOrdEv
rawPSizeOrd a = rawProjSizeOrd (rawGetOne a)
forgetPSizeOrd :: forall {d :: Nat} {n :: Nat}. foreach (a :: SArgNode (Bounds d n)) -> forgetSizeOrd (pSizeOrd a) :~: rawPSizeOrd (forgetArgNode a)
forgetPSizeOrd a = case forgetGetOne a of Refl -> forgetProjSizeOrd (getOne a)

pSizeSub :: forall {d :: Nat} {n :: Nat}. SArgNode (Bounds d n) -> SizeSubEv (Bounds d n)
pSizeSub a = projSizeSub (getOne a)
rawPSizeSub :: ArgNode -> R.SizeSubEv
rawPSizeSub a = rawProjSizeSub (rawGetOne a)
forgetPSizeSub :: forall {d :: Nat} {n :: Nat}. foreach (a :: SArgNode (Bounds d n)) -> forgetSizeSub (pSizeSub a) :~: rawPSizeSub (forgetArgNode a)
forgetPSizeSub a = case forgetGetOne a of Refl -> forgetProjSizeSub (getOne a)

pSizeSub2 :: forall {d :: Nat} {n :: Nat}. SArgNode (Bounds d n) -> SizeSubEv (Bounds (Succ (Succ d)) (Succ (Succ n)))
pSizeSub2 a = projSizeSub (getUnder2One a)
rawPSizeSub2 :: ArgNode -> R.SizeSubEv
rawPSizeSub2 a = rawProjSizeSub (rawGetUnder2One a)
forgetPSizeSub2 :: forall {d :: Nat} {n :: Nat}. foreach (a :: SArgNode (Bounds d n)) -> forgetSizeSub (pSizeSub2 a) :~: rawPSizeSub2 (forgetArgNode a)
forgetPSizeSub2 a = case forgetGetUnder2One a of Refl -> forgetProjSizeSub (getUnder2One a)

pTy :: forall {d :: Nat} {n :: Nat}. SArgNode (Bounds d n) -> Ty (Bounds d n)
pTy a = projTy (getOne a)
rawPTy :: ArgNode -> R.Ty
rawPTy a = rawProjTy (rawGetOne a)
forgetPTy :: forall {d :: Nat} {n :: Nat}. foreach (a :: SArgNode (Bounds d n)) -> forgetTy (pTy a) :~: rawPTy (forgetArgNode a)
forgetPTy a = case forgetGetOne a of Refl -> forgetProjTy (getOne a)

pTys :: forall {d :: Nat} {n :: Nat}. SArgNode (Bounds d n) -> List (Ty (Bounds d n))
pTys a = projTys (getMany a)
rawPTys :: ArgNode -> List R.Ty
rawPTys a = rawProjTys (rawGetMany a)
forgetPTys :: forall {d :: Nat} {n :: Nat}. foreach (a :: SArgNode (Bounds d n)) -> forgetTys (pTys a) :~: rawPTys (forgetArgNode a)
forgetPTys a = case forgetGetMany a of Refl -> forgetProjTys (getMany a)

pCo1 :: forall {d :: Nat} {n :: Nat}. SArgNode (Bounds d n) -> Co (Bounds (Succ d) (Succ n))
pCo1 a = projCo (getUnderOne a)
rawPCo1 :: ArgNode -> R.Co
rawPCo1 a = rawProjCo (rawGetUnderOne a)
forgetPCo1 :: forall {d :: Nat} {n :: Nat}. foreach (a :: SArgNode (Bounds d n)) -> forgetCo (pCo1 a) :~: rawPCo1 (forgetArgNode a)
forgetPCo1 a = case forgetGetUnderOne a of Refl -> forgetProjCo (getUnderOne a)

pE1 :: forall {d :: Nat} {n :: Nat}. SArgNode (Bounds d n) -> Expr (Bounds (Succ d) (Succ n))
pE1 a = projE (getUnderOne a)
rawPE1 :: ArgNode -> R.Expr
rawPE1 a = rawProjE (rawGetUnderOne a)
forgetPE1 :: forall {d :: Nat} {n :: Nat}. foreach (a :: SArgNode (Bounds d n)) -> forgetE (pE1 a) :~: rawPE1 (forgetArgNode a)
forgetPE1 a = case forgetGetUnderOne a of Refl -> forgetProjE (getUnderOne a)

pEs1 :: forall {d :: Nat} {n :: Nat}. SArgNode (Bounds d n) -> List (Expr (Bounds (Succ d) (Succ n)))
pEs1 a = projEs (getUnderMany a)
rawPEs1 :: ArgNode -> List R.Expr
rawPEs1 a = rawProjEs (rawGetUnderMany a)
forgetPEs1 :: forall {d :: Nat} {n :: Nat}. foreach (a :: SArgNode (Bounds d n)) -> forgetEs (pEs1 a) :~: rawPEs1 (forgetArgNode a)
forgetPEs1 a = case forgetGetUnderMany a of Refl -> forgetProjEs (getUnderMany a)

pK1 :: forall {d :: Nat} {n :: Nat}. SArgNode (Bounds d n) -> Kind (Bounds (Succ d) (Succ n))
pK1 a = projK (getUnderOne a)
rawPK1 :: ArgNode -> R.Kind
rawPK1 a = rawProjK (rawGetUnderOne a)
forgetPK1 :: forall {d :: Nat} {n :: Nat}. foreach (a :: SArgNode (Bounds d n)) -> forgetK (pK1 a) :~: rawPK1 (forgetArgNode a)
forgetPK1 a = case forgetGetUnderOne a of Refl -> forgetProjK (getUnderOne a)

pKCo1 :: forall {d :: Nat} {n :: Nat}. SArgNode (Bounds d n) -> KCo (Bounds (Succ d) (Succ n))
pKCo1 a = projKCo (getUnderOne a)
rawPKCo1 :: ArgNode -> R.KCo
rawPKCo1 a = rawProjKCo (rawGetUnderOne a)
forgetPKCo1 :: forall {d :: Nat} {n :: Nat}. foreach (a :: SArgNode (Bounds d n)) -> forgetKCo (pKCo1 a) :~: rawPKCo1 (forgetArgNode a)
forgetPKCo1 a = case forgetGetUnderOne a of Refl -> forgetProjKCo (getUnderOne a)

pRCo1 :: forall {d :: Nat} {n :: Nat}. SArgNode (Bounds d n) -> RCo (Bounds (Succ d) (Succ n))
pRCo1 a = projRCo (getUnderOne a)
rawPRCo1 :: ArgNode -> R.RCo
rawPRCo1 a = rawProjRCo (rawGetUnderOne a)
forgetPRCo1 :: forall {d :: Nat} {n :: Nat}. foreach (a :: SArgNode (Bounds d n)) -> forgetRCo (pRCo1 a) :~: rawPRCo1 (forgetArgNode a)
forgetPRCo1 a = case forgetGetUnderOne a of Refl -> forgetProjRCo (getUnderOne a)

pSubMultCo1 :: forall {d :: Nat} {n :: Nat}. SArgNode (Bounds d n) -> SubMultCo (Bounds (Succ d) (Succ n))
pSubMultCo1 a = projSubMultCo (getUnderOne a)
rawPSubMultCo1 :: ArgNode -> R.SubMultCo
rawPSubMultCo1 a = rawProjSubMultCo (rawGetUnderOne a)
forgetPSubMultCo1 :: forall {d :: Nat} {n :: Nat}. foreach (a :: SArgNode (Bounds d n)) -> forgetSubMultCo (pSubMultCo1 a) :~: rawPSubMultCo1 (forgetArgNode a)
forgetPSubMultCo1 a = case forgetGetUnderOne a of Refl -> forgetProjSubMultCo (getUnderOne a)

pTy1 :: forall {d :: Nat} {n :: Nat}. SArgNode (Bounds d n) -> Ty (Bounds (Succ d) (Succ n))
pTy1 a = projTy (getUnderOne a)
rawPTy1 :: ArgNode -> R.Ty
rawPTy1 a = rawProjTy (rawGetUnderOne a)
forgetPTy1 :: forall {d :: Nat} {n :: Nat}. foreach (a :: SArgNode (Bounds d n)) -> forgetTy (pTy1 a) :~: rawPTy1 (forgetArgNode a)
forgetPTy1 a = case forgetGetUnderOne a of Refl -> forgetProjTy (getUnderOne a)

pE2 :: forall {d :: Nat} {n :: Nat}. SArgNode (Bounds d n) -> Expr (Bounds (Succ (Succ d)) (Succ (Succ n)))
pE2 a = projE (getUnder2One a)
rawPE2 :: ArgNode -> R.Expr
rawPE2 a = rawProjE (rawGetUnder2One a)
forgetPE2 :: forall {d :: Nat} {n :: Nat}. foreach (a :: SArgNode (Bounds d n)) -> forgetE (pE2 a) :~: rawPE2 (forgetArgNode a)
forgetPE2 a = case forgetGetUnder2One a of Refl -> forgetProjE (getUnder2One a)

pEs2 :: forall {d :: Nat} {n :: Nat}. SArgNode (Bounds d n) -> List (Expr (Bounds (Succ (Succ d)) (Succ (Succ n))))
pEs2 a = projEs (getUnder2Many a)
rawPEs2 :: ArgNode -> List R.Expr
rawPEs2 a = rawProjEs (rawGetUnder2Many a)
forgetPEs2 :: forall {d :: Nat} {n :: Nat}. foreach (a :: SArgNode (Bounds d n)) -> forgetEs (pEs2 a) :~: rawPEs2 (forgetArgNode a)
forgetPEs2 a = case forgetGetUnder2Many a of Refl -> forgetProjEs (getUnder2Many a)

-- | Reconstruct one scoped syntax node from its tag and decoded fields.
fromSDescTag :: forall {d :: Nat} {n :: Nat}. SynTag -> List (SArgNode (Bounds d n)) -> SNode (Bounds d n)
fromSDescTag SKType _ = SNK KType
fromSDescTag (SKUnboxed s0) _ = SNK (KUnboxed s0)
fromSDescTag SKTy as = SNK (KTy (pTy (atArg0 as)))
fromSDescTag SKFun as = SNK (KFun (pTy (atArg0 as)) (pK (atArg1 as)) (pK1 (atArg2 as)))
fromSDescTag SKCoFun as = SNK (KCoFun (pTy (atArg0 as)) (pTy (atArg1 as)) (pK1 (atArg2 as)))
fromSDescTag STMatchability _ = SNTy TMatchability
fromSDescTag STMultiplicity _ = SNTy TMultiplicity
fromSDescTag STMultOne _ = SNTy TMultOne
fromSDescTag STMultMany _ = SNTy TMultMany
fromSDescTag STMultMul as = SNTy (TMultMul (pTy (atArg0 as)) (pTy (atArg1 as)))
fromSDescTag STSize _ = SNTy TSize
fromSDescTag STExtSize _ = SNTy TExtSize
fromSDescTag STSize0 _ = SNTy TSize0
fromSDescTag STSizeUp as = SNTy (TSizeUp (pTy (atArg0 as)))
fromSDescTag STSolo as = SNTy (TSolo (pTy (atArg0 as)))
fromSDescTag STSizeMax as = SNTy (TSizeMax (pTy (atArg0 as)) (pTy (atArg1 as)))
fromSDescTag STSizeFin as = SNTy (TSizeFin (pTy (atArg0 as)))
fromSDescTag STSizeInfty _ = SNTy TSizeInfty
fromSDescTag (STSizeLt s) as = SNTy (TSizeLt s (pTy (atArg0 as)) (pTy (atArg1 as)))
fromSDescTag (STSizeLe s) as = SNTy (TSizeLe s (pTy (atArg0 as)) (pTy (atArg1 as)))
fromSDescTag STSizeSub as = SNTy (TSizeSub (pTy (atArg0 as)) (pTy (atArg1 as)))
fromSDescTag (STDelayed s) as = SNTy (TDelayed s (pTy (atArg0 as)) (pTy (atArg1 as)))
fromSDescTag STSizeArr as = SNTy (TSizeArr (pTy (atArg0 as)) (pTy (atArg1 as)))
fromSDescTag STHidden as = SNTy (THidden (pE (atArg0 as)))
fromSDescTag (STArr tm) as = SNTy (TArr tm (pTy (atArg0 as)) (pTy (atArg1 as)) (pTy (atArg2 as)) (pTy (atArg3 as)))
fromSDescTag (STAll tm) as = SNTy (TAll tm (pTy (atArg0 as)) (pK (atArg1 as)) (pTy1 (atArg2 as)))
fromSDescTag (STExists s0) as = SNTy (TExists s0 (pK (atArg0 as)) (pTy1 (atArg1 as)))
fromSDescTag (STPi tm s0) as = SNTy (TPi tm s0 (pTy (atArg0 as)) (pTy (atArg1 as)) (pTy1 (atArg2 as)))
fromSDescTag STCoArr as = SNTy (TCoArr (pTy (atArg0 as)) (pTy (atArg1 as)) (pTy1 (atArg2 as)))
fromSDescTag STCoArrR as = SNTy (TCoArrR (pTy (atArg0 as)) (pTy (atArg1 as)) (pTy1 (atArg2 as)))
fromSDescTag (STCon s0) _ = SNTy (TCon s0)
fromSDescTag (STFam s0) as = SNTy (TFam s0 (pTys (atArg0 as)))
fromSDescTag (STPrim s0) _ = SNTy (TPrim s0)
fromSDescTag STApp as = SNTy (TApp (pTy (atArg0 as)) (pTy (atArg1 as)))
fromSDescTag STCast as = SNTy (TCast (pTy (atArg0 as)) (pKCo (atArg1 as)))
fromSDescTag STCApp as = SNTy (TCApp (pTy (atArg0 as)) (pCo (atArg1 as)))
fromSDescTag (STPro s0 s1) as = SNTy (TPro s0 s1 (pTys (atArg0 as)) (pTys (atArg1 as)))
fromSDescTag STTm as = SNTy (TTm (pE (atArg0 as)))
fromSDescTag SCoRefl as = SNCo (CoRefl (pTy (atArg0 as)))
fromSDescTag SCoSym as = SNCo (CoSym (pCo (atArg0 as)))
fromSDescTag SCoTrans as = SNCo (CoTrans (pCo (atArg0 as)) (pCo (atArg1 as)))
fromSDescTag (SCoCon s0) as = SNCo (CoCon s0 (pCos (atArg0 as)))
fromSDescTag (SCoFamily s0 s1) as = SNCo (CoFamily s0 s1 (pTys (atArg0 as)) (pTys (atArg1 as)))
fromSDescTag (SCoFamilyCong s0) as = SNCo (CoFamilyCong s0 (pCos (atArg0 as)))
fromSDescTag SCoApp as = SNCo (CoApp (pCo (atArg0 as)) (pCo (atArg1 as)))
fromSDescTag SCoCApp as = SNCo (CoCApp (pCo (atArg0 as)) (pCo (atArg1 as)) (pCo (atArg2 as)))
fromSDescTag SCoAppL as = SNCo (CoAppL (pCo (atArg0 as)))
fromSDescTag SCoAppR as = SNCo (CoAppR (pCo (atArg0 as)))
fromSDescTag (SCoPro s0 s1) as = SNCo (CoPro s0 s1 (pTys (atArg0 as)) (pCos (atArg1 as)))
fromSDescTag SCoStep as = SNCo (CoStep (pE (atArg0 as)) (pE (atArg1 as)))
fromSDescTag (SCoNth s0) as = SNCo (CoNth s0 (pCo (atArg0 as)))
fromSDescTag SCoCall as = SNCo (CoCall (pE (atArg0 as)) (pCos (atArg1 as)))
fromSDescTag (SCoFunExt d) as = SNCo (CoFunExt d (pTy (atArg0 as)) (pTy (atArg1 as)) (pE (atArg2 as)))
fromSDescTag SCoCase as = SNCo (CoCase (pTy (atArg0 as)) (pCo (atArg1 as)) (pCo (atArg2 as)) (pCos (atArg3 as)))
fromSDescTag SCoCaseR as = SNCo (CoCaseR (pTy (atArg0 as)) (pCo (atArg1 as)) (pCo (atArg2 as)) (pCo (atArg3 as)) (pCo (atArg4 as)) (pCo (atArg5 as)) (pCos (atArg6 as)))
fromSDescTag (SCoFieldR s0 s1) as = SNCo (CoFieldR s0 s1 (pTys (atArg0 as)) (pRArgs (atArg1 as)) (pEs (atArg2 as)) (pRCo (atArg3 as)))
fromSDescTag SCoCoArrL as = SNCo (CoCoArrL (pRCo (atArg0 as)))
fromSDescTag SCoCoArrR as = SNCo (CoCoArrR (pRCo (atArg0 as)))
fromSDescTag SCoKindDom as = SNCo (CoKindDom (pKCo (atArg0 as)))
fromSDescTag SCoMultMul as = SNCo (CoMultMul (pCo (atArg0 as)) (pCo (atArg1 as)))
fromSDescTag SCoSelMult as = SNCo (CoSelMult (pCo (atArg0 as)))
fromSDescTag SCoSelMultR as = SNCo (CoSelMultR (pRCo (atArg0 as)))
fromSDescTag SCoSizeUp as = SNCo (CoSizeUp (pCo (atArg0 as)))
fromSDescTag SCoSizeUpDom as = SNCo (CoSizeUpDom (pCo (atArg0 as)))
fromSDescTag SCoSizeMax as = SNCo (CoSizeMax (pCo (atArg0 as)) (pCo (atArg1 as)))
fromSDescTag SCoSizeFin as = SNCo (CoSizeFin (pCo (atArg0 as)))
fromSDescTag SCoSizeFinDom as = SNCo (CoSizeFinDom (pCo (atArg0 as)))
fromSDescTag (SCoSizeLt s) as = SNCo (CoSizeLt s (pCo (atArg0 as)) (pCo (atArg1 as)))
fromSDescTag (SCoSizeLe s) as = SNCo (CoSizeLe s (pCo (atArg0 as)) (pCo (atArg1 as)))
fromSDescTag SCoSizeOrdL as = SNCo (CoSizeOrdL (pCo (atArg0 as)))
fromSDescTag SCoSizeOrdR as = SNCo (CoSizeOrdR (pCo (atArg0 as)))
fromSDescTag SCoSizeSub as = SNCo (CoSizeSub (pCo (atArg0 as)) (pCo (atArg1 as)))
fromSDescTag SCoSizeSubL as = SNCo (CoSizeSubL (pCo (atArg0 as)))
fromSDescTag SCoSizeSubR as = SNCo (CoSizeSubR (pCo (atArg0 as)))
fromSDescTag (SCoDelayed s) as = SNCo (CoDelayed s (pCo (atArg0 as)) (pCo (atArg1 as)))
fromSDescTag SCoDelayedSize as = SNCo (CoDelayedSize (pRCo (atArg0 as)))
fromSDescTag SCoDelayedFn as = SNCo (CoDelayedFn (pRCo (atArg0 as)))
fromSDescTag SCoSizeArr as = SNCo (CoSizeArr (pCo (atArg0 as)) (pCo (atArg1 as)))
fromSDescTag SCoSizeArrDom as = SNCo (CoSizeArrDom (pRCo (atArg0 as)))
fromSDescTag SCoSizeArrCod as = SNCo (CoSizeArrCod (pCo (atArg0 as)))
fromSDescTag (SCoArr tm) as = SNCo (CoArr tm (pTy (atArg0 as)) (pCo (atArg1 as)) (pCo (atArg2 as)) (pCo (atArg3 as)))
fromSDescTag (SCoAll tm) as = SNCo (CoAll tm (pTy (atArg0 as)) (pK (atArg1 as)) (pCo1 (atArg2 as)))
fromSDescTag (SCoAllD tm) as = SNCo (CoAllD tm (pCo (atArg0 as)) (pKCo (atArg1 as)) (pCo1 (atArg2 as)))
fromSDescTag (SCoExists s0) as = SNCo (CoExists s0 (pCo (atArg0 as)))
fromSDescTag (SCoPi tm s0 s1) as = SNCo (CoPi tm s0 s1 (pTy (atArg0 as)) (pTy (atArg1 as)) (pCo1 (atArg2 as)))
fromSDescTag (SCoPiD tm s0 s1) as = SNCo (CoPiD tm s0 s1 (pCo (atArg0 as)) (pCo (atArg1 as)) (pCo1 (atArg2 as)))
fromSDescTag SCoCoArr as = SNCo (CoCoArr (pCo (atArg0 as)) (pCo (atArg1 as)) (pCo1 (atArg2 as)))
fromSDescTag SCoPiDom as = SNCo (CoPiDom (pCo (atArg0 as)))
fromSDescTag SCoDom as = SNCo (CoDom (pCo (atArg0 as)))
fromSDescTag SCoCod as = SNCo (CoCod (pCo (atArg0 as)))
fromSDescTag SCoInst as = SNCo (CoInst (pCo (atArg0 as)) (pCo (atArg1 as)))
fromSDescTag SCoInstR as = SNCo (CoInstR (pCo (atArg0 as)) (pCo (atArg1 as)))
fromSDescTag SCoCoInst as = SNCo (CoCoInst (pCo (atArg0 as)) (pCo (atArg1 as)) (pCo (atArg2 as)))
fromSDescTag SCoGRefl as = SNCo (CoGRefl (pTy (atArg0 as)) (pCo (atArg1 as)))
fromSDescTag SCoGReflFun as = SNCo (CoGReflFun (pTy (atArg0 as)) (pKCo (atArg1 as)))
fromSDescTag (SCoLam tm) as = SNCo (CoLam tm (pTy (atArg0 as)) (pCo (atArg1 as)) (pCo1 (atArg2 as)))
fromSDescTag (SCoLamR tm s0 s1) as = SNCo (CoLamR tm s0 s1 (pTy (atArg0 as)) (pCo (atArg1 as)) (pCo1 (atArg2 as)))
fromSDescTag (SCoTLam tm) as = SNCo (CoTLam tm (pKCo (atArg0 as)) (pCo1 (atArg1 as)))
fromSDescTag SCoCoLam as = SNCo (CoCoLam (pCo (atArg0 as)) (pCo (atArg1 as)) (pCo1 (atArg2 as)))
fromSDescTag SCoFix as = SNCo (CoFix (pCo (atArg0 as)) (pCo1 (atArg1 as)))
fromSDescTag SCoLet as = SNCo (CoLet (pTy (atArg0 as)) (pCo (atArg1 as)) (pCo (atArg2 as)) (pCo1 (atArg3 as)))
fromSDescTag SCoAbsurd as = SNCo (CoAbsurd (pCo (atArg0 as)) (pCo (atArg1 as)) (pCo (atArg2 as)))
fromSDescTag SKCoRefl as = SNKCo (KCoRefl (pK (atArg0 as)))
fromSDescTag SKCoSym as = SNKCo (KCoSym (pKCo (atArg0 as)))
fromSDescTag SKCoTrans as = SNKCo (KCoTrans (pKCo (atArg0 as)) (pKCo (atArg1 as)))
fromSDescTag SKCoTy as = SNKCo (KCoTy (pCo (atArg0 as)))
fromSDescTag SKCoFunK as = SNKCo (KCoFunK (pCo (atArg0 as)) (pKCo (atArg1 as)) (pKCo1 (atArg2 as)))
fromSDescTag SKCoCoFun as = SNKCo (KCoCoFun (pCo (atArg0 as)) (pCo (atArg1 as)) (pKCo1 (atArg2 as)))
fromSDescTag SKCoAllDom as = SNKCo (KCoAllDom (pRCo (atArg0 as)))
fromSDescTag SRCoRefl as = SNRCo (RCoRefl (pTy (atArg0 as)))
fromSDescTag SRCoReplay as = SNRCo (RCoReplay (pTy (atArg0 as)) (pTy (atArg1 as)) (pE (atArg2 as)) (pE (atArg3 as)))
fromSDescTag SRCoPackPush as = SNRCo (RCoPackPush (pTy (atArg0 as)) (pTy (atArg1 as)) (pE (atArg2 as)) (pRCo (atArg3 as)))
fromSDescTag SRCoSym as = SNRCo (RCoSym (pRCo (atArg0 as)))
fromSDescTag SRCoTrans as = SNRCo (RCoTrans (pRCo (atArg0 as)) (pRCo (atArg1 as)))
fromSDescTag SRCoSub as = SNRCo (RCoSub (pCo (atArg0 as)))
fromSDescTag (SRCoNew s0) as = SNRCo (RCoNew s0 (pTys (atArg0 as)))
fromSDescTag (SRCoArr tm) as = SNRCo (RCoArr tm (pTy (atArg0 as)) (pCo (atArg1 as)) (pRCo (atArg2 as)) (pRCo (atArg3 as)))
fromSDescTag (SRCoAll tm) as = SNRCo (RCoAll tm (pTy (atArg0 as)) (pK (atArg1 as)) (pRCo1 (atArg2 as)))
fromSDescTag (SRCoAllD tm) as = SNRCo (RCoAllD tm (pCo (atArg0 as)) (pKCo (atArg1 as)) (pRCo1 (atArg2 as)))
fromSDescTag (SRCoExists s0) as = SNRCo (RCoExists s0 (pRCo (atArg0 as)))
fromSDescTag (SRCoPi tm s0 s1) as = SNRCo (RCoPi tm s0 s1 (pTy (atArg0 as)) (pTy (atArg1 as)) (pRCo1 (atArg2 as)))
fromSDescTag (SRCoPiD tm s0 s1) as = SNRCo (RCoPiD tm s0 s1 (pCo (atArg0 as)) (pCo (atArg1 as)) (pRCo1 (atArg2 as)))
fromSDescTag (SRCoCon s0) as = SNRCo (RCoCon s0 (pRArgs (atArg0 as)))
fromSDescTag SRCoApp as = SNRCo (RCoApp (pRCo (atArg0 as)) (pCo (atArg1 as)))
fromSDescTag SRCoDom as = SNRCo (RCoDom (pRCo (atArg0 as)))
fromSDescTag SRCoSoloField as = SNRCo (RCoSoloField (pRCo (atArg0 as)))
fromSDescTag SRCoCod as = SNRCo (RCoCod (pRCo (atArg0 as)))
fromSDescTag SRCoInst as = SNRCo (RCoInst (pRCo (atArg0 as)) (pTy (atArg1 as)))
fromSDescTag SRCoInstK as = SNRCo (RCoInstK (pRCo (atArg0 as)) (pTy (atArg1 as)))
fromSDescTag SRCoInstArr as = SNRCo (RCoInstArr (pRCo (atArg0 as)) (pTy (atArg1 as)))
fromSDescTag SRCoFunDom as = SNRCo (RCoFunDom (pRCo (atArg0 as)))
fromSDescTag SRCoFunInst as = SNRCo (RCoFunInst (pRCo (atArg0 as)) (pE (atArg1 as)))
fromSDescTag SRCoPiDom as = SNRCo (RCoPiDom (pRCo (atArg0 as)))
fromSDescTag SRCoInstR as = SNRCo (RCoInstR (pRCo (atArg0 as)) (pE (atArg1 as)))
fromSDescTag SRCoCoInst as = SNRCo (RCoCoInst (pRCo (atArg0 as)) (pCo (atArg1 as)))
fromSDescTag SRCoRCoArrL as = SNRCo (RCoRCoArrL (pRCo (atArg0 as)))
fromSDescTag SRCoRCoArrR as = SNRCo (RCoRCoArrR (pRCo (atArg0 as)))
fromSDescTag SRCoRCoInst as = SNRCo (RCoRCoInst (pRCo (atArg0 as)) (pRCo (atArg1 as)))
fromSDescTag (SRCoField s0 s1) as = SNRCo (RCoField s0 s1 (pTys (atArg0 as)) (pRArgs (atArg1 as)) (pEs (atArg2 as)) (pRCo (atArg3 as)))
fromSDescTag SRCoSizeArr as = SNRCo (RCoSizeArr (pCo (atArg0 as)) (pRCo (atArg1 as)))
fromSDescTag SRCoSizeArrCod as = SNRCo (RCoSizeArrCod (pRCo (atArg0 as)))
fromSDescTag SRANom as = SNRArg (RANom (pCo (atArg0 as)))
fromSDescTag SRARep as = SNRArg (RARep (pRCo (atArg0 as)))
fromSDescTag SRAPhant as = SNRArg (RAPhant (pTy (atArg0 as)) (pTy (atArg1 as)))
fromSDescTag SRASizeOrd as = SNRArg (RASizeOrd (pSizeOrd (atArg0 as)))
fromSDescTag SRASizeSub as = SNRArg (RASizeSub (pSizeSub (atArg0 as)))
fromSDescTag SSMCoRefl as = SNSubMultCo (SMCoRefl (pTy (atArg0 as)))
fromSDescTag (SSMCoOne tm) as = SNSubMultCo (SMCoOne tm (pTy (atArg0 as)) (pTy (atArg1 as)) (pTy (atArg2 as)) (pTy (atArg3 as)))
fromSDescTag (SSMCoArr tm) as = SNSubMultCo (SMCoArr tm (pTy (atArg0 as)) (pTy (atArg1 as)) (pSubMultCo (atArg2 as)) (pSubMultCo (atArg3 as)))
fromSDescTag (SSMCoAll tm) as = SNSubMultCo (SMCoAll tm (pTy (atArg0 as)) (pK (atArg1 as)) (pSubMultCo1 (atArg2 as)))
fromSDescTag (SSMCoPi tm s0) as = SNSubMultCo (SMCoPi tm s0 (pTy (atArg0 as)) (pTy (atArg1 as)) (pSubMultCo1 (atArg2 as)))
fromSDescTag SSMCoTrans as = SNSubMultCo (SMCoTrans (pSubMultCo (atArg0 as)) (pSubMultCo (atArg1 as)))
fromSDescTag SSOrdCast as = SNSizeOrd (SOrdCast (pSizeOrd (atArg0 as)) (pCo (atArg1 as)) (pCo (atArg2 as)))
fromSDescTag (SSOrdReflLe s) as = SNSizeOrd (SOrdReflLe s (pTy (atArg0 as)))
fromSDescTag SSOrdZeroLe as = SNSizeOrd (SOrdZeroLe (pTy (atArg0 as)))
fromSDescTag SSOrdUpLt as = SNSizeOrd (SOrdUpLt (pTy (atArg0 as)))
fromSDescTag (SSOrdTransLe s) as = SNSizeOrd (SOrdTransLe s (pSizeOrd (atArg0 as)) (pSizeOrd (atArg1 as)))
fromSDescTag (SSOrdTransLt s) as = SNSizeOrd (SOrdTransLt s (pSizeOrd (atArg0 as)) (pSizeOrd (atArg1 as)))
fromSDescTag (SSOrdTransLtLe s) as = SNSizeOrd (SOrdTransLtLe s (pSizeOrd (atArg0 as)) (pSizeOrd (atArg1 as)))
fromSDescTag (SSOrdTransLeLt s) as = SNSizeOrd (SOrdTransLeLt s (pSizeOrd (atArg0 as)) (pSizeOrd (atArg1 as)))
fromSDescTag SSOrdLtToLe as = SNSizeOrd (SOrdLtToLe (pSizeOrd (atArg0 as)))
fromSDescTag SSOrdUpMonoLe as = SNSizeOrd (SOrdUpMonoLe (pSizeOrd (atArg0 as)))
fromSDescTag SSOrdUpMonoLt as = SNSizeOrd (SOrdUpMonoLt (pSizeOrd (atArg0 as)))
fromSDescTag SSOrdLtUp as = SNSizeOrd (SOrdLtUp (pSizeOrd (atArg0 as)))
fromSDescTag SSOrdUpLe as = SNSizeOrd (SOrdUpLe (pSizeOrd (atArg0 as)))
fromSDescTag SSOrdMaxL as = SNSizeOrd (SOrdMaxL (pTy (atArg0 as)) (pTy (atArg1 as)))
fromSDescTag SSOrdMaxR as = SNSizeOrd (SOrdMaxR (pTy (atArg0 as)) (pTy (atArg1 as)))
fromSDescTag SSOrdMaxLubLe as = SNSizeOrd (SOrdMaxLubLe (pSizeOrd (atArg0 as)) (pSizeOrd (atArg1 as)))
fromSDescTag (SSOrdMaxLubLt s) as = SNSizeOrd (SOrdMaxLubLt s (pSizeOrd (atArg0 as)) (pSizeOrd (atArg1 as)))
fromSDescTag SSOrdFinInf as = SNSizeOrd (SOrdFinInf (pTy (atArg0 as)))
fromSDescTag SSOrdLeInf as = SNSizeOrd (SOrdLeInf (pTy (atArg0 as)))
fromSDescTag SSOrdExtZeroLe as = SNSizeOrd (SOrdExtZeroLe (pTy (atArg0 as)))
fromSDescTag SSOrdFinMonoLe as = SNSizeOrd (SOrdFinMonoLe (pSizeOrd (atArg0 as)))
fromSDescTag SSOrdFinUnpackLe as = SNSizeOrd (SOrdFinUnpackLe (pSizeOrd (atArg0 as)))
fromSDescTag SSOrdFinLt as = SNSizeOrd (SOrdFinLt (pSizeOrd (atArg0 as)))
fromSDescTag SSOrdFinUnpackLt as = SNSizeOrd (SOrdFinUnpackLt (pSizeOrd (atArg0 as)))
fromSDescTag SSOrdExtLtToLe as = SNSizeOrd (SOrdExtLtToLe (pSizeOrd (atArg0 as)))
fromSDescTag SSOrdExtUpLe as = SNSizeOrd (SOrdExtUpLe (pSizeOrd (atArg0 as)))
fromSDescTag SSOrdExtLtToUpLe as = SNSizeOrd (SOrdExtLtToUpLe (pSizeOrd (atArg0 as)))
fromSDescTag SSOrdExtMaxLubLe as = SNSizeOrd (SOrdExtMaxLubLe (pSizeOrd (atArg0 as)) (pSizeOrd (atArg1 as)))
fromSDescTag SSubCast as = SNSizeSub (SubCast (pSizeSub (atArg0 as)) (pCo (atArg1 as)))
fromSDescTag SSubRefl as = SNSizeSub (SubRefl (pTy (atArg0 as)))
fromSDescTag SSubTrans as = SNSizeSub (SubTrans (pSizeSub (atArg0 as)) (pSizeSub (atArg1 as)))
fromSDescTag (SSubFun tm) as = SNSizeSub (SubFun tm (pTy (atArg0 as)) (pTy (atArg1 as)) (pSizeSub (atArg2 as)) (pSizeSub (atArg3 as)))
fromSDescTag (SSubDelay s) as = SNSizeSub (SubDelay s (pTy (atArg0 as)) (pTy (atArg1 as)) (pTy (atArg2 as)) (pTy (atArg3 as)) (pSizeOrd (atArg4 as)) (pSizeSub2 (atArg5 as)))
fromSDescTag (SEMatch s0) _ = SNE (EMatch s0)
fromSDescTag SEMultOne _ = SNE EMultOne
fromSDescTag SEMultMany _ = SNE EMultMany
fromSDescTag SEMultMul as = SNE (EMultMul (pE (atArg0 as)) (pE (atArg1 as)))
fromSDescTag SESize0 _ = SNE ESize0
fromSDescTag SESizeUp as = SNE (ESizeUp (pE (atArg0 as)))
fromSDescTag SESizeMax as = SNE (ESizeMax (pE (atArg0 as)) (pE (atArg1 as)))
fromSDescTag SESizeFin as = SNE (ESizeFin (pE (atArg0 as)))
fromSDescTag SESizeInfty _ = SNE ESizeInfty
fromSDescTag (SELam tm) as = SNE (ELam tm (pTy (atArg0 as)) (pTy (atArg1 as)) (pE1 (atArg2 as)))
fromSDescTag (SELamR tm s0) as = SNE (ELamR tm s0 (pTy (atArg0 as)) (pTy (atArg1 as)) (pE1 (atArg2 as)))
fromSDescTag (SEIntAdd w) as = SNE (EIntAdd w (pE (atArg0 as)) (pE (atArg1 as)))
fromSDescTag SESolo as = SNE (ESolo (pE (atArg0 as)))
fromSDescTag SECaseSolo as = SNE (ECaseSolo (pE (atArg0 as)) (pE (atArg1 as)))
fromSDescTag SEApp as = SNE (EApp (pE (atArg0 as)) (pE (atArg1 as)))
fromSDescTag (SETLam tm) as = SNE (ETLam tm (pK (atArg0 as)) (pE1 (atArg1 as)))
fromSDescTag SETApp as = SNE (ETApp (pE (atArg0 as)) (pTy (atArg1 as)))
fromSDescTag SECoLam as = SNE (ECoLam (pTy (atArg0 as)) (pTy (atArg1 as)) (pE1 (atArg2 as)))
fromSDescTag SECoLamR as = SNE (ECoLamR (pTy (atArg0 as)) (pTy (atArg1 as)) (pE1 (atArg2 as)))
fromSDescTag SEPack as = SNE (EPack (pTy (atArg0 as)) (pTy (atArg1 as)) (pE (atArg2 as)))
fromSDescTag SEUnpack as = SNE (EUnpack (pTy (atArg0 as)) (pTy (atArg1 as)) (pE (atArg2 as)) (pTy (atArg3 as)) (pE2 (atArg4 as)))
fromSDescTag SEObservedCase as = SNE (EObservedCase (pTy (atArg0 as)) (pE (atArg1 as)) (pE (atArg2 as)) (pTy (atArg3 as)) (pEs2 (atArg4 as)))
fromSDescTag SEObservedField as = SNE (EObservedField (pTy (atArg0 as)) (pE (atArg1 as)) (pE (atArg2 as)))
fromSDescTag SEPrivateField as = SNE (EPrivateField (pTy (atArg0 as)) (pE (atArg1 as)) (pE (atArg2 as)))
fromSDescTag SEUnpackNested as = SNE (EUnpackNested (pTy (atArg0 as)) (pE (atArg1 as)) (pTy (atArg2 as)) (pEs2 (atArg3 as)))
fromSDescTag SEUnpackCase as = SNE (EUnpackCase (pTy (atArg0 as)) (pE (atArg1 as)) (pTy (atArg2 as)) (pEs1 (atArg3 as)))
fromSDescTag SEUnpackPack as = SNE (EUnpackPack (pTy (atArg0 as)) (pTy (atArg1 as)) (pTy (atArg2 as)) (pE (atArg3 as)) (pE2 (atArg4 as)))
fromSDescTag SECoApp as = SNE (ECoApp (pE (atArg0 as)) (pCo (atArg1 as)))
fromSDescTag SECoAppR as = SNE (ECoAppR (pE (atArg0 as)) (pRCo (atArg1 as)))
fromSDescTag SECast as = SNE (ECast (pE (atArg0 as)) (pCo (atArg1 as)))
fromSDescTag SECastR as = SNE (ECastR (pE (atArg0 as)) (pRCo (atArg1 as)))
fromSDescTag SESubMult as = SNE (ESubMult (pE (atArg0 as)) (pSubMultCo (atArg1 as)))
fromSDescTag SESizeOrdLam as = SNE (ESizeOrdLam (pTy (atArg0 as)) (pE1 (atArg1 as)))
fromSDescTag SESizeSubLam as = SNE (ESizeSubLam (pTy (atArg0 as)) (pTy (atArg1 as)) (pE1 (atArg2 as)))
fromSDescTag SESizeOrdApp as = SNE (ESizeOrdApp (pE (atArg0 as)) (pSizeOrd (atArg1 as)))
fromSDescTag SESizeSubApp as = SNE (ESizeSubApp (pE (atArg0 as)) (pSizeSub (atArg1 as)))
fromSDescTag (SEDelay s) as = SNE (EDelay s (pTy (atArg0 as)) (pTy (atArg1 as)) (pE (atArg2 as)))
fromSDescTag SEForce as = SNE (EForce (pTy (atArg0 as)) (pSizeOrd (atArg1 as)) (pE (atArg2 as)))
fromSDescTag SECoerceSize as = SNE (ECoerceSize (pE (atArg0 as)) (pSizeSub (atArg1 as)))
fromSDescTag (SECon s0 s1 s3) as = SNE (ECon s0 s1 (pTys (atArg0 as)) s3 (pTys (atArg1 as)) (pRArgs (atArg2 as)) (pEs (atArg3 as)))
fromSDescTag (SECaseLit s2) as = SNE (ECaseLit (pE (atArg0 as)) (pTy (atArg1 as)) s2 (pEs1 (atArg2 as)) (pE1 (atArg3 as)))
fromSDescTag SECase as = SNE (ECase (pTy (atArg0 as)) (pE (atArg1 as)) (pTy (atArg2 as)) (pEs (atArg3 as)))
fromSDescTag SECaseMatch as = SNE (ECaseMatch (pE (atArg0 as)) (pTy (atArg1 as)) (pE (atArg2 as)) (pE (atArg3 as)))
fromSDescTag SECaseR as = SNE (ECaseR (pTy (atArg0 as)) (pTy (atArg1 as)) (pE (atArg2 as)) (pCo (atArg3 as)) (pTy (atArg4 as)) (pEs (atArg5 as)))
fromSDescTag SELet as = SNE (ELet (pTy (atArg0 as)) (pTy (atArg1 as)) (pE (atArg2 as)) (pE1 (atArg3 as)))
fromSDescTag SEFix as = SNE (EFix (pTy (atArg0 as)) (pE1 (atArg1 as)))
fromSDescTag (SELit s0) _ = SNE (ELit s0)
fromSDescTag SETy as = SNE (ETy (pTy (atArg0 as)))
fromSDescTag SEAbsurd as = SNE (EAbsurd (pTy (atArg0 as)) (pCo (atArg1 as)))

-- | Reconstruct one raw syntax node from its tag and decoded fields.
fromDescTag :: SynTag -> List ArgNode -> Node
fromDescTag SKType _ = NK R.KType
fromDescTag (SKUnboxed s0) _ = NK (R.KUnboxed s0)
fromDescTag SKTy as = NK (R.KTy (rawPTy (rawAtArg0 as)))
fromDescTag SKFun as = NK (R.KFun (rawPTy (rawAtArg0 as)) (rawPK (rawAtArg1 as)) (rawPK1 (rawAtArg2 as)))
fromDescTag SKCoFun as = NK (R.KCoFun (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)) (rawPK1 (rawAtArg2 as)))
fromDescTag STMatchability _ = NTy R.TMatchability
fromDescTag STMultiplicity _ = NTy R.TMultiplicity
fromDescTag STMultOne _ = NTy R.TMultOne
fromDescTag STMultMany _ = NTy R.TMultMany
fromDescTag STMultMul as = NTy (R.TMultMul (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)))
fromDescTag STSize _ = NTy R.TSize
fromDescTag STExtSize _ = NTy R.TExtSize
fromDescTag STSize0 _ = NTy R.TSize0
fromDescTag STSizeUp as = NTy (R.TSizeUp (rawPTy (rawAtArg0 as)))
fromDescTag STSolo as = NTy (R.TSolo (rawPTy (rawAtArg0 as)))
fromDescTag STSizeMax as = NTy (R.TSizeMax (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)))
fromDescTag STSizeFin as = NTy (R.TSizeFin (rawPTy (rawAtArg0 as)))
fromDescTag STSizeInfty _ = NTy R.TSizeInfty
fromDescTag (STSizeLt s) as = NTy (R.TSizeLt s (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)))
fromDescTag (STSizeLe s) as = NTy (R.TSizeLe s (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)))
fromDescTag STSizeSub as = NTy (R.TSizeSub (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)))
fromDescTag (STDelayed s) as = NTy (R.TDelayed s (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)))
fromDescTag STSizeArr as = NTy (R.TSizeArr (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)))
fromDescTag STHidden as = NTy (R.THidden (rawPE (rawAtArg0 as)))
fromDescTag (STArr tm) as = NTy (R.TArr tm (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)) (rawPTy (rawAtArg2 as)) (rawPTy (rawAtArg3 as)))
fromDescTag (STAll tm) as = NTy (R.TAll tm (rawPTy (rawAtArg0 as)) (rawPK (rawAtArg1 as)) (rawPTy1 (rawAtArg2 as)))
fromDescTag (STExists s0) as = NTy (R.TExists s0 (rawPK (rawAtArg0 as)) (rawPTy1 (rawAtArg1 as)))
fromDescTag (STPi tm s0) as = NTy (R.TPi tm s0 (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)) (rawPTy1 (rawAtArg2 as)))
fromDescTag STCoArr as = NTy (R.TCoArr (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)) (rawPTy1 (rawAtArg2 as)))
fromDescTag STCoArrR as = NTy (R.TCoArrR (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)) (rawPTy1 (rawAtArg2 as)))
fromDescTag (STCon s0) _ = NTy (R.TCon s0)
fromDescTag (STFam s0) as = NTy (R.TFam s0 (rawPTys (rawAtArg0 as)))
fromDescTag (STPrim s0) _ = NTy (R.TPrim s0)
fromDescTag STApp as = NTy (R.TApp (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)))
fromDescTag STCast as = NTy (R.TCast (rawPTy (rawAtArg0 as)) (rawPKCo (rawAtArg1 as)))
fromDescTag STCApp as = NTy (R.TCApp (rawPTy (rawAtArg0 as)) (rawPCo (rawAtArg1 as)))
fromDescTag (STPro s0 s1) as = NTy (R.TPro s0 s1 (rawPTys (rawAtArg0 as)) (rawPTys (rawAtArg1 as)))
fromDescTag STTm as = NTy (R.TTm (rawPE (rawAtArg0 as)))
fromDescTag SCoRefl as = NCo (R.CoRefl (rawPTy (rawAtArg0 as)))
fromDescTag SCoSym as = NCo (R.CoSym (rawPCo (rawAtArg0 as)))
fromDescTag SCoTrans as = NCo (R.CoTrans (rawPCo (rawAtArg0 as)) (rawPCo (rawAtArg1 as)))
fromDescTag (SCoCon s0) as = NCo (R.CoCon s0 (rawPCos (rawAtArg0 as)))
fromDescTag (SCoFamily s0 s1) as = NCo (R.CoFamily s0 s1 (rawPTys (rawAtArg0 as)) (rawPTys (rawAtArg1 as)))
fromDescTag (SCoFamilyCong s0) as = NCo (R.CoFamilyCong s0 (rawPCos (rawAtArg0 as)))
fromDescTag SCoApp as = NCo (R.CoApp (rawPCo (rawAtArg0 as)) (rawPCo (rawAtArg1 as)))
fromDescTag SCoCApp as = NCo (R.CoCApp (rawPCo (rawAtArg0 as)) (rawPCo (rawAtArg1 as)) (rawPCo (rawAtArg2 as)))
fromDescTag SCoAppL as = NCo (R.CoAppL (rawPCo (rawAtArg0 as)))
fromDescTag SCoAppR as = NCo (R.CoAppR (rawPCo (rawAtArg0 as)))
fromDescTag (SCoPro s0 s1) as = NCo (R.CoPro s0 s1 (rawPTys (rawAtArg0 as)) (rawPCos (rawAtArg1 as)))
fromDescTag SCoStep as = NCo (R.CoStep (rawPE (rawAtArg0 as)) (rawPE (rawAtArg1 as)))
fromDescTag (SCoNth s0) as = NCo (R.CoNth s0 (rawPCo (rawAtArg0 as)))
fromDescTag SCoCall as = NCo (R.CoCall (rawPE (rawAtArg0 as)) (rawPCos (rawAtArg1 as)))
fromDescTag (SCoFunExt d) as = NCo (R.CoFunExt d (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)) (rawPE (rawAtArg2 as)))
fromDescTag SCoCase as = NCo (R.CoCase (rawPTy (rawAtArg0 as)) (rawPCo (rawAtArg1 as)) (rawPCo (rawAtArg2 as)) (rawPCos (rawAtArg3 as)))
fromDescTag SCoCaseR as = NCo (R.CoCaseR (rawPTy (rawAtArg0 as)) (rawPCo (rawAtArg1 as)) (rawPCo (rawAtArg2 as)) (rawPCo (rawAtArg3 as)) (rawPCo (rawAtArg4 as)) (rawPCo (rawAtArg5 as)) (rawPCos (rawAtArg6 as)))
fromDescTag (SCoFieldR s0 s1) as = NCo (R.CoFieldR s0 s1 (rawPTys (rawAtArg0 as)) (rawPRArgs (rawAtArg1 as)) (rawPEs (rawAtArg2 as)) (rawPRCo (rawAtArg3 as)))
fromDescTag SCoCoArrL as = NCo (R.CoCoArrL (rawPRCo (rawAtArg0 as)))
fromDescTag SCoCoArrR as = NCo (R.CoCoArrR (rawPRCo (rawAtArg0 as)))
fromDescTag SCoKindDom as = NCo (R.CoKindDom (rawPKCo (rawAtArg0 as)))
fromDescTag SCoMultMul as = NCo (R.CoMultMul (rawPCo (rawAtArg0 as)) (rawPCo (rawAtArg1 as)))
fromDescTag SCoSelMult as = NCo (R.CoSelMult (rawPCo (rawAtArg0 as)))
fromDescTag SCoSelMultR as = NCo (R.CoSelMultR (rawPRCo (rawAtArg0 as)))
fromDescTag SCoSizeUp as = NCo (R.CoSizeUp (rawPCo (rawAtArg0 as)))
fromDescTag SCoSizeUpDom as = NCo (R.CoSizeUpDom (rawPCo (rawAtArg0 as)))
fromDescTag SCoSizeMax as = NCo (R.CoSizeMax (rawPCo (rawAtArg0 as)) (rawPCo (rawAtArg1 as)))
fromDescTag SCoSizeFin as = NCo (R.CoSizeFin (rawPCo (rawAtArg0 as)))
fromDescTag SCoSizeFinDom as = NCo (R.CoSizeFinDom (rawPCo (rawAtArg0 as)))
fromDescTag (SCoSizeLt s) as = NCo (R.CoSizeLt s (rawPCo (rawAtArg0 as)) (rawPCo (rawAtArg1 as)))
fromDescTag (SCoSizeLe s) as = NCo (R.CoSizeLe s (rawPCo (rawAtArg0 as)) (rawPCo (rawAtArg1 as)))
fromDescTag SCoSizeOrdL as = NCo (R.CoSizeOrdL (rawPCo (rawAtArg0 as)))
fromDescTag SCoSizeOrdR as = NCo (R.CoSizeOrdR (rawPCo (rawAtArg0 as)))
fromDescTag SCoSizeSub as = NCo (R.CoSizeSub (rawPCo (rawAtArg0 as)) (rawPCo (rawAtArg1 as)))
fromDescTag SCoSizeSubL as = NCo (R.CoSizeSubL (rawPCo (rawAtArg0 as)))
fromDescTag SCoSizeSubR as = NCo (R.CoSizeSubR (rawPCo (rawAtArg0 as)))
fromDescTag (SCoDelayed s) as = NCo (R.CoDelayed s (rawPCo (rawAtArg0 as)) (rawPCo (rawAtArg1 as)))
fromDescTag SCoDelayedSize as = NCo (R.CoDelayedSize (rawPRCo (rawAtArg0 as)))
fromDescTag SCoDelayedFn as = NCo (R.CoDelayedFn (rawPRCo (rawAtArg0 as)))
fromDescTag SCoSizeArr as = NCo (R.CoSizeArr (rawPCo (rawAtArg0 as)) (rawPCo (rawAtArg1 as)))
fromDescTag SCoSizeArrDom as = NCo (R.CoSizeArrDom (rawPRCo (rawAtArg0 as)))
fromDescTag SCoSizeArrCod as = NCo (R.CoSizeArrCod (rawPCo (rawAtArg0 as)))
fromDescTag (SCoArr tm) as = NCo (R.CoArr tm (rawPTy (rawAtArg0 as)) (rawPCo (rawAtArg1 as)) (rawPCo (rawAtArg2 as)) (rawPCo (rawAtArg3 as)))
fromDescTag (SCoAll tm) as = NCo (R.CoAll tm (rawPTy (rawAtArg0 as)) (rawPK (rawAtArg1 as)) (rawPCo1 (rawAtArg2 as)))
fromDescTag (SCoAllD tm) as = NCo (R.CoAllD tm (rawPCo (rawAtArg0 as)) (rawPKCo (rawAtArg1 as)) (rawPCo1 (rawAtArg2 as)))
fromDescTag (SCoExists s0) as = NCo (R.CoExists s0 (rawPCo (rawAtArg0 as)))
fromDescTag (SCoPi tm s0 s1) as = NCo (R.CoPi tm s0 s1 (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)) (rawPCo1 (rawAtArg2 as)))
fromDescTag (SCoPiD tm s0 s1) as = NCo (R.CoPiD tm s0 s1 (rawPCo (rawAtArg0 as)) (rawPCo (rawAtArg1 as)) (rawPCo1 (rawAtArg2 as)))
fromDescTag SCoCoArr as = NCo (R.CoCoArr (rawPCo (rawAtArg0 as)) (rawPCo (rawAtArg1 as)) (rawPCo1 (rawAtArg2 as)))
fromDescTag SCoPiDom as = NCo (R.CoPiDom (rawPCo (rawAtArg0 as)))
fromDescTag SCoDom as = NCo (R.CoDom (rawPCo (rawAtArg0 as)))
fromDescTag SCoCod as = NCo (R.CoCod (rawPCo (rawAtArg0 as)))
fromDescTag SCoInst as = NCo (R.CoInst (rawPCo (rawAtArg0 as)) (rawPCo (rawAtArg1 as)))
fromDescTag SCoInstR as = NCo (R.CoInstR (rawPCo (rawAtArg0 as)) (rawPCo (rawAtArg1 as)))
fromDescTag SCoCoInst as = NCo (R.CoCoInst (rawPCo (rawAtArg0 as)) (rawPCo (rawAtArg1 as)) (rawPCo (rawAtArg2 as)))
fromDescTag SCoGRefl as = NCo (R.CoGRefl (rawPTy (rawAtArg0 as)) (rawPCo (rawAtArg1 as)))
fromDescTag SCoGReflFun as = NCo (R.CoGReflFun (rawPTy (rawAtArg0 as)) (rawPKCo (rawAtArg1 as)))
fromDescTag (SCoLam tm) as = NCo (R.CoLam tm (rawPTy (rawAtArg0 as)) (rawPCo (rawAtArg1 as)) (rawPCo1 (rawAtArg2 as)))
fromDescTag (SCoLamR tm s0 s1) as = NCo (R.CoLamR tm s0 s1 (rawPTy (rawAtArg0 as)) (rawPCo (rawAtArg1 as)) (rawPCo1 (rawAtArg2 as)))
fromDescTag (SCoTLam tm) as = NCo (R.CoTLam tm (rawPKCo (rawAtArg0 as)) (rawPCo1 (rawAtArg1 as)))
fromDescTag SCoCoLam as = NCo (R.CoCoLam (rawPCo (rawAtArg0 as)) (rawPCo (rawAtArg1 as)) (rawPCo1 (rawAtArg2 as)))
fromDescTag SCoFix as = NCo (R.CoFix (rawPCo (rawAtArg0 as)) (rawPCo1 (rawAtArg1 as)))
fromDescTag SCoLet as = NCo (R.CoLet (rawPTy (rawAtArg0 as)) (rawPCo (rawAtArg1 as)) (rawPCo (rawAtArg2 as)) (rawPCo1 (rawAtArg3 as)))
fromDescTag SCoAbsurd as = NCo (R.CoAbsurd (rawPCo (rawAtArg0 as)) (rawPCo (rawAtArg1 as)) (rawPCo (rawAtArg2 as)))
fromDescTag SKCoRefl as = NKCo (R.KCoRefl (rawPK (rawAtArg0 as)))
fromDescTag SKCoSym as = NKCo (R.KCoSym (rawPKCo (rawAtArg0 as)))
fromDescTag SKCoTrans as = NKCo (R.KCoTrans (rawPKCo (rawAtArg0 as)) (rawPKCo (rawAtArg1 as)))
fromDescTag SKCoTy as = NKCo (R.KCoTy (rawPCo (rawAtArg0 as)))
fromDescTag SKCoFunK as = NKCo (R.KCoFunK (rawPCo (rawAtArg0 as)) (rawPKCo (rawAtArg1 as)) (rawPKCo1 (rawAtArg2 as)))
fromDescTag SKCoCoFun as = NKCo (R.KCoCoFun (rawPCo (rawAtArg0 as)) (rawPCo (rawAtArg1 as)) (rawPKCo1 (rawAtArg2 as)))
fromDescTag SKCoAllDom as = NKCo (R.KCoAllDom (rawPRCo (rawAtArg0 as)))
fromDescTag SRCoRefl as = NRCo (R.RCoRefl (rawPTy (rawAtArg0 as)))
fromDescTag SRCoReplay as = NRCo (R.RCoReplay (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)) (rawPE (rawAtArg2 as)) (rawPE (rawAtArg3 as)))
fromDescTag SRCoPackPush as = NRCo (R.RCoPackPush (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)) (rawPE (rawAtArg2 as)) (rawPRCo (rawAtArg3 as)))
fromDescTag SRCoSym as = NRCo (R.RCoSym (rawPRCo (rawAtArg0 as)))
fromDescTag SRCoTrans as = NRCo (R.RCoTrans (rawPRCo (rawAtArg0 as)) (rawPRCo (rawAtArg1 as)))
fromDescTag SRCoSub as = NRCo (R.RCoSub (rawPCo (rawAtArg0 as)))
fromDescTag (SRCoNew s0) as = NRCo (R.RCoNew s0 (rawPTys (rawAtArg0 as)))
fromDescTag (SRCoArr tm) as = NRCo (R.RCoArr tm (rawPTy (rawAtArg0 as)) (rawPCo (rawAtArg1 as)) (rawPRCo (rawAtArg2 as)) (rawPRCo (rawAtArg3 as)))
fromDescTag (SRCoAll tm) as = NRCo (R.RCoAll tm (rawPTy (rawAtArg0 as)) (rawPK (rawAtArg1 as)) (rawPRCo1 (rawAtArg2 as)))
fromDescTag (SRCoAllD tm) as = NRCo (R.RCoAllD tm (rawPCo (rawAtArg0 as)) (rawPKCo (rawAtArg1 as)) (rawPRCo1 (rawAtArg2 as)))
fromDescTag (SRCoExists s0) as = NRCo (R.RCoExists s0 (rawPRCo (rawAtArg0 as)))
fromDescTag (SRCoPi tm s0 s1) as = NRCo (R.RCoPi tm s0 s1 (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)) (rawPRCo1 (rawAtArg2 as)))
fromDescTag (SRCoPiD tm s0 s1) as = NRCo (R.RCoPiD tm s0 s1 (rawPCo (rawAtArg0 as)) (rawPCo (rawAtArg1 as)) (rawPRCo1 (rawAtArg2 as)))
fromDescTag (SRCoCon s0) as = NRCo (R.RCoCon s0 (rawPRArgs (rawAtArg0 as)))
fromDescTag SRCoApp as = NRCo (R.RCoApp (rawPRCo (rawAtArg0 as)) (rawPCo (rawAtArg1 as)))
fromDescTag SRCoDom as = NRCo (R.RCoDom (rawPRCo (rawAtArg0 as)))
fromDescTag SRCoSoloField as = NRCo (R.RCoSoloField (rawPRCo (rawAtArg0 as)))
fromDescTag SRCoCod as = NRCo (R.RCoCod (rawPRCo (rawAtArg0 as)))
fromDescTag SRCoInst as = NRCo (R.RCoInst (rawPRCo (rawAtArg0 as)) (rawPTy (rawAtArg1 as)))
fromDescTag SRCoInstK as = NRCo (R.RCoInstK (rawPRCo (rawAtArg0 as)) (rawPTy (rawAtArg1 as)))
fromDescTag SRCoInstArr as = NRCo (R.RCoInstArr (rawPRCo (rawAtArg0 as)) (rawPTy (rawAtArg1 as)))
fromDescTag SRCoFunDom as = NRCo (R.RCoFunDom (rawPRCo (rawAtArg0 as)))
fromDescTag SRCoFunInst as = NRCo (R.RCoFunInst (rawPRCo (rawAtArg0 as)) (rawPE (rawAtArg1 as)))
fromDescTag SRCoPiDom as = NRCo (R.RCoPiDom (rawPRCo (rawAtArg0 as)))
fromDescTag SRCoInstR as = NRCo (R.RCoInstR (rawPRCo (rawAtArg0 as)) (rawPE (rawAtArg1 as)))
fromDescTag SRCoCoInst as = NRCo (R.RCoCoInst (rawPRCo (rawAtArg0 as)) (rawPCo (rawAtArg1 as)))
fromDescTag SRCoRCoArrL as = NRCo (R.RCoRCoArrL (rawPRCo (rawAtArg0 as)))
fromDescTag SRCoRCoArrR as = NRCo (R.RCoRCoArrR (rawPRCo (rawAtArg0 as)))
fromDescTag SRCoRCoInst as = NRCo (R.RCoRCoInst (rawPRCo (rawAtArg0 as)) (rawPRCo (rawAtArg1 as)))
fromDescTag (SRCoField s0 s1) as = NRCo (R.RCoField s0 s1 (rawPTys (rawAtArg0 as)) (rawPRArgs (rawAtArg1 as)) (rawPEs (rawAtArg2 as)) (rawPRCo (rawAtArg3 as)))
fromDescTag SRCoSizeArr as = NRCo (R.RCoSizeArr (rawPCo (rawAtArg0 as)) (rawPRCo (rawAtArg1 as)))
fromDescTag SRCoSizeArrCod as = NRCo (R.RCoSizeArrCod (rawPRCo (rawAtArg0 as)))
fromDescTag SRANom as = NRArg (R.RANom (rawPCo (rawAtArg0 as)))
fromDescTag SRARep as = NRArg (R.RARep (rawPRCo (rawAtArg0 as)))
fromDescTag SRAPhant as = NRArg (R.RAPhant (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)))
fromDescTag SRASizeOrd as = NRArg (R.RASizeOrd (rawPSizeOrd (rawAtArg0 as)))
fromDescTag SRASizeSub as = NRArg (R.RASizeSub (rawPSizeSub (rawAtArg0 as)))
fromDescTag SSMCoRefl as = NSubMultCo (R.SMCoRefl (rawPTy (rawAtArg0 as)))
fromDescTag (SSMCoOne tm) as = NSubMultCo (R.SMCoOne tm (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)) (rawPTy (rawAtArg2 as)) (rawPTy (rawAtArg3 as)))
fromDescTag (SSMCoArr tm) as = NSubMultCo (R.SMCoArr tm (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)) (rawPSubMultCo (rawAtArg2 as)) (rawPSubMultCo (rawAtArg3 as)))
fromDescTag (SSMCoAll tm) as = NSubMultCo (R.SMCoAll tm (rawPTy (rawAtArg0 as)) (rawPK (rawAtArg1 as)) (rawPSubMultCo1 (rawAtArg2 as)))
fromDescTag (SSMCoPi tm s0) as = NSubMultCo (R.SMCoPi tm s0 (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)) (rawPSubMultCo1 (rawAtArg2 as)))
fromDescTag SSMCoTrans as = NSubMultCo (R.SMCoTrans (rawPSubMultCo (rawAtArg0 as)) (rawPSubMultCo (rawAtArg1 as)))
fromDescTag SSOrdCast as = NSizeOrd (R.SOrdCast (rawPSizeOrd (rawAtArg0 as)) (rawPCo (rawAtArg1 as)) (rawPCo (rawAtArg2 as)))
fromDescTag (SSOrdReflLe s) as = NSizeOrd (R.SOrdReflLe s (rawPTy (rawAtArg0 as)))
fromDescTag SSOrdZeroLe as = NSizeOrd (R.SOrdZeroLe (rawPTy (rawAtArg0 as)))
fromDescTag SSOrdUpLt as = NSizeOrd (R.SOrdUpLt (rawPTy (rawAtArg0 as)))
fromDescTag (SSOrdTransLe s) as = NSizeOrd (R.SOrdTransLe s (rawPSizeOrd (rawAtArg0 as)) (rawPSizeOrd (rawAtArg1 as)))
fromDescTag (SSOrdTransLt s) as = NSizeOrd (R.SOrdTransLt s (rawPSizeOrd (rawAtArg0 as)) (rawPSizeOrd (rawAtArg1 as)))
fromDescTag (SSOrdTransLtLe s) as = NSizeOrd (R.SOrdTransLtLe s (rawPSizeOrd (rawAtArg0 as)) (rawPSizeOrd (rawAtArg1 as)))
fromDescTag (SSOrdTransLeLt s) as = NSizeOrd (R.SOrdTransLeLt s (rawPSizeOrd (rawAtArg0 as)) (rawPSizeOrd (rawAtArg1 as)))
fromDescTag SSOrdLtToLe as = NSizeOrd (R.SOrdLtToLe (rawPSizeOrd (rawAtArg0 as)))
fromDescTag SSOrdUpMonoLe as = NSizeOrd (R.SOrdUpMonoLe (rawPSizeOrd (rawAtArg0 as)))
fromDescTag SSOrdUpMonoLt as = NSizeOrd (R.SOrdUpMonoLt (rawPSizeOrd (rawAtArg0 as)))
fromDescTag SSOrdLtUp as = NSizeOrd (R.SOrdLtUp (rawPSizeOrd (rawAtArg0 as)))
fromDescTag SSOrdUpLe as = NSizeOrd (R.SOrdUpLe (rawPSizeOrd (rawAtArg0 as)))
fromDescTag SSOrdMaxL as = NSizeOrd (R.SOrdMaxL (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)))
fromDescTag SSOrdMaxR as = NSizeOrd (R.SOrdMaxR (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)))
fromDescTag SSOrdMaxLubLe as = NSizeOrd (R.SOrdMaxLubLe (rawPSizeOrd (rawAtArg0 as)) (rawPSizeOrd (rawAtArg1 as)))
fromDescTag (SSOrdMaxLubLt s) as = NSizeOrd (R.SOrdMaxLubLt s (rawPSizeOrd (rawAtArg0 as)) (rawPSizeOrd (rawAtArg1 as)))
fromDescTag SSOrdFinInf as = NSizeOrd (R.SOrdFinInf (rawPTy (rawAtArg0 as)))
fromDescTag SSOrdLeInf as = NSizeOrd (R.SOrdLeInf (rawPTy (rawAtArg0 as)))
fromDescTag SSOrdExtZeroLe as = NSizeOrd (R.SOrdExtZeroLe (rawPTy (rawAtArg0 as)))
fromDescTag SSOrdFinMonoLe as = NSizeOrd (R.SOrdFinMonoLe (rawPSizeOrd (rawAtArg0 as)))
fromDescTag SSOrdFinUnpackLe as = NSizeOrd (R.SOrdFinUnpackLe (rawPSizeOrd (rawAtArg0 as)))
fromDescTag SSOrdFinLt as = NSizeOrd (R.SOrdFinLt (rawPSizeOrd (rawAtArg0 as)))
fromDescTag SSOrdFinUnpackLt as = NSizeOrd (R.SOrdFinUnpackLt (rawPSizeOrd (rawAtArg0 as)))
fromDescTag SSOrdExtLtToLe as = NSizeOrd (R.SOrdExtLtToLe (rawPSizeOrd (rawAtArg0 as)))
fromDescTag SSOrdExtUpLe as = NSizeOrd (R.SOrdExtUpLe (rawPSizeOrd (rawAtArg0 as)))
fromDescTag SSOrdExtLtToUpLe as = NSizeOrd (R.SOrdExtLtToUpLe (rawPSizeOrd (rawAtArg0 as)))
fromDescTag SSOrdExtMaxLubLe as = NSizeOrd (R.SOrdExtMaxLubLe (rawPSizeOrd (rawAtArg0 as)) (rawPSizeOrd (rawAtArg1 as)))
fromDescTag SSubCast as = NSizeSub (R.SubCast (rawPSizeSub (rawAtArg0 as)) (rawPCo (rawAtArg1 as)))
fromDescTag SSubRefl as = NSizeSub (R.SubRefl (rawPTy (rawAtArg0 as)))
fromDescTag SSubTrans as = NSizeSub (R.SubTrans (rawPSizeSub (rawAtArg0 as)) (rawPSizeSub (rawAtArg1 as)))
fromDescTag (SSubFun tm) as = NSizeSub (R.SubFun tm (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)) (rawPSizeSub (rawAtArg2 as)) (rawPSizeSub (rawAtArg3 as)))
fromDescTag (SSubDelay s) as = NSizeSub (R.SubDelay s (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)) (rawPTy (rawAtArg2 as)) (rawPTy (rawAtArg3 as)) (rawPSizeOrd (rawAtArg4 as)) (rawPSizeSub2 (rawAtArg5 as)))
fromDescTag (SEMatch s0) _ = NE (R.EMatch s0)
fromDescTag SEMultOne _ = NE R.EMultOne
fromDescTag SEMultMany _ = NE R.EMultMany
fromDescTag SEMultMul as = NE (R.EMultMul (rawPE (rawAtArg0 as)) (rawPE (rawAtArg1 as)))
fromDescTag SESize0 _ = NE R.ESize0
fromDescTag SESizeUp as = NE (R.ESizeUp (rawPE (rawAtArg0 as)))
fromDescTag SESizeMax as = NE (R.ESizeMax (rawPE (rawAtArg0 as)) (rawPE (rawAtArg1 as)))
fromDescTag SESizeFin as = NE (R.ESizeFin (rawPE (rawAtArg0 as)))
fromDescTag SESizeInfty _ = NE R.ESizeInfty
fromDescTag (SELam tm) as = NE (R.ELam tm (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)) (rawPE1 (rawAtArg2 as)))
fromDescTag (SELamR tm s0) as = NE (R.ELamR tm s0 (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)) (rawPE1 (rawAtArg2 as)))
fromDescTag (SEIntAdd w) as = NE (R.EIntAdd w (rawPE (rawAtArg0 as)) (rawPE (rawAtArg1 as)))
fromDescTag SESolo as = NE (R.ESolo (rawPE (rawAtArg0 as)))
fromDescTag SECaseSolo as = NE (R.ECaseSolo (rawPE (rawAtArg0 as)) (rawPE (rawAtArg1 as)))
fromDescTag SEApp as = NE (R.EApp (rawPE (rawAtArg0 as)) (rawPE (rawAtArg1 as)))
fromDescTag (SETLam tm) as = NE (R.ETLam tm (rawPK (rawAtArg0 as)) (rawPE1 (rawAtArg1 as)))
fromDescTag SETApp as = NE (R.ETApp (rawPE (rawAtArg0 as)) (rawPTy (rawAtArg1 as)))
fromDescTag SECoLam as = NE (R.ECoLam (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)) (rawPE1 (rawAtArg2 as)))
fromDescTag SECoLamR as = NE (R.ECoLamR (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)) (rawPE1 (rawAtArg2 as)))
fromDescTag SEPack as = NE (R.EPack (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)) (rawPE (rawAtArg2 as)))
fromDescTag SEUnpack as = NE (R.EUnpack (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)) (rawPE (rawAtArg2 as)) (rawPTy (rawAtArg3 as)) (rawPE2 (rawAtArg4 as)))
fromDescTag SEObservedCase as = NE (R.EObservedCase (rawPTy (rawAtArg0 as)) (rawPE (rawAtArg1 as)) (rawPE (rawAtArg2 as)) (rawPTy (rawAtArg3 as)) (rawPEs2 (rawAtArg4 as)))
fromDescTag SEObservedField as = NE (R.EObservedField (rawPTy (rawAtArg0 as)) (rawPE (rawAtArg1 as)) (rawPE (rawAtArg2 as)))
fromDescTag SEPrivateField as = NE (R.EPrivateField (rawPTy (rawAtArg0 as)) (rawPE (rawAtArg1 as)) (rawPE (rawAtArg2 as)))
fromDescTag SEUnpackNested as = NE (R.EUnpackNested (rawPTy (rawAtArg0 as)) (rawPE (rawAtArg1 as)) (rawPTy (rawAtArg2 as)) (rawPEs2 (rawAtArg3 as)))
fromDescTag SEUnpackCase as = NE (R.EUnpackCase (rawPTy (rawAtArg0 as)) (rawPE (rawAtArg1 as)) (rawPTy (rawAtArg2 as)) (rawPEs1 (rawAtArg3 as)))
fromDescTag SEUnpackPack as = NE (R.EUnpackPack (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)) (rawPTy (rawAtArg2 as)) (rawPE (rawAtArg3 as)) (rawPE2 (rawAtArg4 as)))
fromDescTag SECoApp as = NE (R.ECoApp (rawPE (rawAtArg0 as)) (rawPCo (rawAtArg1 as)))
fromDescTag SECoAppR as = NE (R.ECoAppR (rawPE (rawAtArg0 as)) (rawPRCo (rawAtArg1 as)))
fromDescTag SECast as = NE (R.ECast (rawPE (rawAtArg0 as)) (rawPCo (rawAtArg1 as)))
fromDescTag SECastR as = NE (R.ECastR (rawPE (rawAtArg0 as)) (rawPRCo (rawAtArg1 as)))
fromDescTag SESubMult as = NE (R.ESubMult (rawPE (rawAtArg0 as)) (rawPSubMultCo (rawAtArg1 as)))
fromDescTag SESizeOrdLam as = NE (R.ESizeOrdLam (rawPTy (rawAtArg0 as)) (rawPE1 (rawAtArg1 as)))
fromDescTag SESizeSubLam as = NE (R.ESizeSubLam (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)) (rawPE1 (rawAtArg2 as)))
fromDescTag SESizeOrdApp as = NE (R.ESizeOrdApp (rawPE (rawAtArg0 as)) (rawPSizeOrd (rawAtArg1 as)))
fromDescTag SESizeSubApp as = NE (R.ESizeSubApp (rawPE (rawAtArg0 as)) (rawPSizeSub (rawAtArg1 as)))
fromDescTag (SEDelay s) as = NE (R.EDelay s (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)) (rawPE (rawAtArg2 as)))
fromDescTag SEForce as = NE (R.EForce (rawPTy (rawAtArg0 as)) (rawPSizeOrd (rawAtArg1 as)) (rawPE (rawAtArg2 as)))
fromDescTag SECoerceSize as = NE (R.ECoerceSize (rawPE (rawAtArg0 as)) (rawPSizeSub (rawAtArg1 as)))
fromDescTag (SECon s0 s1 s3) as = NE (R.ECon s0 s1 (rawPTys (rawAtArg0 as)) s3 (rawPTys (rawAtArg1 as)) (rawPRArgs (rawAtArg2 as)) (rawPEs (rawAtArg3 as)))
fromDescTag (SECaseLit s2) as = NE (R.ECaseLit (rawPE (rawAtArg0 as)) (rawPTy (rawAtArg1 as)) s2 (rawPEs1 (rawAtArg2 as)) (rawPE1 (rawAtArg3 as)))
fromDescTag SECase as = NE (R.ECase (rawPTy (rawAtArg0 as)) (rawPE (rawAtArg1 as)) (rawPTy (rawAtArg2 as)) (rawPEs (rawAtArg3 as)))
fromDescTag SECaseMatch as = NE (R.ECaseMatch (rawPE (rawAtArg0 as)) (rawPTy (rawAtArg1 as)) (rawPE (rawAtArg2 as)) (rawPE (rawAtArg3 as)))
fromDescTag SECaseR as = NE (R.ECaseR (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)) (rawPE (rawAtArg2 as)) (rawPCo (rawAtArg3 as)) (rawPTy (rawAtArg4 as)) (rawPEs (rawAtArg5 as)))
fromDescTag SELet as = NE (R.ELet (rawPTy (rawAtArg0 as)) (rawPTy (rawAtArg1 as)) (rawPE (rawAtArg2 as)) (rawPE1 (rawAtArg3 as)))
fromDescTag SEFix as = NE (R.EFix (rawPTy (rawAtArg0 as)) (rawPE1 (rawAtArg1 as)))
fromDescTag (SELit s0) _ = NE (R.ELit s0)
fromDescTag SETy as = NE (R.ETy (rawPTy (rawAtArg0 as)))
fromDescTag SEAbsurd as = NE (R.EAbsurd (rawPTy (rawAtArg0 as)) (rawPCo (rawAtArg1 as)))

-- | 'fromSDescTag' commutes with forgetting bounds.
forgetFromSDescTag :: forall {d :: Nat} {n :: Nat}. foreach (tag :: SynTag) (as :: List (SArgNode (Bounds d n))) -> forgetNode (fromSDescTag tag as) :~: fromDescTag tag (forgetArgNodes as)
forgetFromSDescTag SKType _ = Refl
forgetFromSDescTag (SKUnboxed _) _ = Refl
forgetFromSDescTag SKTy as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> Refl
forgetFromSDescTag SKFun as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPK (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPK1 (atArg2 as) of Refl -> Refl
forgetFromSDescTag SKCoFun as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPK1 (atArg2 as) of Refl -> Refl
forgetFromSDescTag STMatchability _ = Refl
forgetFromSDescTag STMultiplicity _ = Refl
forgetFromSDescTag STMultOne _ = Refl
forgetFromSDescTag STMultMany _ = Refl
forgetFromSDescTag STMultMul as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> Refl
forgetFromSDescTag STSize _ = Refl
forgetFromSDescTag STExtSize _ = Refl
forgetFromSDescTag STSize0 _ = Refl
forgetFromSDescTag STSizeUp as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> Refl
forgetFromSDescTag STSolo as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> Refl
forgetFromSDescTag STSizeMax as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> Refl
forgetFromSDescTag STSizeFin as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> Refl
forgetFromSDescTag STSizeInfty _ = Refl
forgetFromSDescTag (STSizeLt _) as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> Refl
forgetFromSDescTag (STSizeLe _) as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> Refl
forgetFromSDescTag STSizeSub as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> Refl
forgetFromSDescTag (STDelayed _) as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> Refl
forgetFromSDescTag STSizeArr as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> Refl
forgetFromSDescTag STHidden as = case forgetAtArg0 as of Refl -> case forgetPE (atArg0 as) of Refl -> Refl
forgetFromSDescTag (STArr _) as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPTy (atArg2 as) of Refl -> case forgetAtArg3 as of Refl -> case forgetPTy (atArg3 as) of Refl -> Refl
forgetFromSDescTag (STAll _) as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPK (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPTy1 (atArg2 as) of Refl -> Refl
forgetFromSDescTag (STExists _) as = case forgetAtArg0 as of Refl -> case forgetPK (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy1 (atArg1 as) of Refl -> Refl
forgetFromSDescTag (STPi _ _) as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPTy1 (atArg2 as) of Refl -> Refl
forgetFromSDescTag STCoArr as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPTy1 (atArg2 as) of Refl -> Refl
forgetFromSDescTag STCoArrR as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPTy1 (atArg2 as) of Refl -> Refl
forgetFromSDescTag (STCon _) _ = Refl
forgetFromSDescTag (STFam _) as = case forgetAtArg0 as of Refl -> case forgetPTys (atArg0 as) of Refl -> Refl
forgetFromSDescTag (STPrim _) _ = Refl
forgetFromSDescTag STApp as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> Refl
forgetFromSDescTag STCast as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPKCo (atArg1 as) of Refl -> Refl
forgetFromSDescTag STCApp as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo (atArg1 as) of Refl -> Refl
forgetFromSDescTag (STPro _ _) as = case forgetAtArg0 as of Refl -> case forgetPTys (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTys (atArg1 as) of Refl -> Refl
forgetFromSDescTag STTm as = case forgetAtArg0 as of Refl -> case forgetPE (atArg0 as) of Refl -> Refl
forgetFromSDescTag SCoRefl as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> Refl
forgetFromSDescTag SCoSym as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag SCoTrans as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo (atArg1 as) of Refl -> Refl
forgetFromSDescTag (SCoCon _) as = case forgetAtArg0 as of Refl -> case forgetPCos (atArg0 as) of Refl -> Refl
forgetFromSDescTag (SCoFamily _ _) as = case forgetAtArg0 as of Refl -> case forgetPTys (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTys (atArg1 as) of Refl -> Refl
forgetFromSDescTag (SCoFamilyCong _) as = case forgetAtArg0 as of Refl -> case forgetPCos (atArg0 as) of Refl -> Refl
forgetFromSDescTag SCoApp as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo (atArg1 as) of Refl -> Refl
forgetFromSDescTag SCoCApp as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPCo (atArg2 as) of Refl -> Refl
forgetFromSDescTag SCoAppL as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag SCoAppR as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag (SCoPro _ _) as = case forgetAtArg0 as of Refl -> case forgetPTys (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCos (atArg1 as) of Refl -> Refl
forgetFromSDescTag SCoStep as = case forgetAtArg0 as of Refl -> case forgetPE (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPE (atArg1 as) of Refl -> Refl
forgetFromSDescTag (SCoNth _) as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag SCoCall as = case forgetAtArg0 as of Refl -> case forgetPE (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCos (atArg1 as) of Refl -> Refl
forgetFromSDescTag (SCoFunExt _) as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPE (atArg2 as) of Refl -> Refl
forgetFromSDescTag SCoCase as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPCo (atArg2 as) of Refl -> case forgetAtArg3 as of Refl -> case forgetPCos (atArg3 as) of Refl -> Refl
forgetFromSDescTag SCoCaseR as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPCo (atArg2 as) of Refl -> case forgetAtArg3 as of Refl -> case forgetPCo (atArg3 as) of Refl -> case forgetAtArg4 as of Refl -> case forgetPCo (atArg4 as) of Refl -> case forgetAtArg5 as of Refl -> case forgetPCo (atArg5 as) of Refl -> case forgetAtArg6 as of Refl -> case forgetPCos (atArg6 as) of Refl -> Refl
forgetFromSDescTag (SCoFieldR _ _) as = case forgetAtArg0 as of Refl -> case forgetPTys (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPRArgs (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPEs (atArg2 as) of Refl -> case forgetAtArg3 as of Refl -> case forgetPRCo (atArg3 as) of Refl -> Refl
forgetFromSDescTag SCoCoArrL as = case forgetAtArg0 as of Refl -> case forgetPRCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag SCoCoArrR as = case forgetAtArg0 as of Refl -> case forgetPRCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag SCoKindDom as = case forgetAtArg0 as of Refl -> case forgetPKCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag SCoMultMul as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo (atArg1 as) of Refl -> Refl
forgetFromSDescTag SCoSelMult as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag SCoSelMultR as = case forgetAtArg0 as of Refl -> case forgetPRCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag SCoSizeUp as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag SCoSizeUpDom as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag SCoSizeMax as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo (atArg1 as) of Refl -> Refl
forgetFromSDescTag SCoSizeFin as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag SCoSizeFinDom as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag (SCoSizeLt _) as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo (atArg1 as) of Refl -> Refl
forgetFromSDescTag (SCoSizeLe _) as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo (atArg1 as) of Refl -> Refl
forgetFromSDescTag SCoSizeOrdL as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag SCoSizeOrdR as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag SCoSizeSub as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo (atArg1 as) of Refl -> Refl
forgetFromSDescTag SCoSizeSubL as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag SCoSizeSubR as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag (SCoDelayed _) as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo (atArg1 as) of Refl -> Refl
forgetFromSDescTag SCoDelayedSize as = case forgetAtArg0 as of Refl -> case forgetPRCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag SCoDelayedFn as = case forgetAtArg0 as of Refl -> case forgetPRCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag SCoSizeArr as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo (atArg1 as) of Refl -> Refl
forgetFromSDescTag SCoSizeArrDom as = case forgetAtArg0 as of Refl -> case forgetPRCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag SCoSizeArrCod as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag (SCoArr _) as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPCo (atArg2 as) of Refl -> case forgetAtArg3 as of Refl -> case forgetPCo (atArg3 as) of Refl -> Refl
forgetFromSDescTag (SCoAll _) as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPK (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPCo1 (atArg2 as) of Refl -> Refl
forgetFromSDescTag (SCoAllD _) as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPKCo (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPCo1 (atArg2 as) of Refl -> Refl
forgetFromSDescTag (SCoExists _) as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag (SCoPi _ _ _) as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPCo1 (atArg2 as) of Refl -> Refl
forgetFromSDescTag (SCoPiD _ _ _) as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPCo1 (atArg2 as) of Refl -> Refl
forgetFromSDescTag SCoCoArr as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPCo1 (atArg2 as) of Refl -> Refl
forgetFromSDescTag SCoPiDom as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag SCoDom as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag SCoCod as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag SCoInst as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo (atArg1 as) of Refl -> Refl
forgetFromSDescTag SCoInstR as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo (atArg1 as) of Refl -> Refl
forgetFromSDescTag SCoCoInst as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPCo (atArg2 as) of Refl -> Refl
forgetFromSDescTag SCoGRefl as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo (atArg1 as) of Refl -> Refl
forgetFromSDescTag SCoGReflFun as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPKCo (atArg1 as) of Refl -> Refl
forgetFromSDescTag (SCoLam _) as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPCo1 (atArg2 as) of Refl -> Refl
forgetFromSDescTag (SCoLamR _ _ _) as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPCo1 (atArg2 as) of Refl -> Refl
forgetFromSDescTag (SCoTLam _) as = case forgetAtArg0 as of Refl -> case forgetPKCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo1 (atArg1 as) of Refl -> Refl
forgetFromSDescTag SCoCoLam as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPCo1 (atArg2 as) of Refl -> Refl
forgetFromSDescTag SCoFix as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo1 (atArg1 as) of Refl -> Refl
forgetFromSDescTag SCoLet as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPCo (atArg2 as) of Refl -> case forgetAtArg3 as of Refl -> case forgetPCo1 (atArg3 as) of Refl -> Refl
forgetFromSDescTag SCoAbsurd as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPCo (atArg2 as) of Refl -> Refl
forgetFromSDescTag SKCoRefl as = case forgetAtArg0 as of Refl -> case forgetPK (atArg0 as) of Refl -> Refl
forgetFromSDescTag SKCoSym as = case forgetAtArg0 as of Refl -> case forgetPKCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag SKCoTrans as = case forgetAtArg0 as of Refl -> case forgetPKCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPKCo (atArg1 as) of Refl -> Refl
forgetFromSDescTag SKCoTy as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag SKCoFunK as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPKCo (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPKCo1 (atArg2 as) of Refl -> Refl
forgetFromSDescTag SKCoCoFun as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPKCo1 (atArg2 as) of Refl -> Refl
forgetFromSDescTag SKCoAllDom as = case forgetAtArg0 as of Refl -> case forgetPRCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag SRCoRefl as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> Refl
forgetFromSDescTag SRCoReplay as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPE (atArg2 as) of Refl -> case forgetAtArg3 as of Refl -> case forgetPE (atArg3 as) of Refl -> Refl
forgetFromSDescTag SRCoPackPush as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPE (atArg2 as) of Refl -> case forgetAtArg3 as of Refl -> case forgetPRCo (atArg3 as) of Refl -> Refl
forgetFromSDescTag SRCoSym as = case forgetAtArg0 as of Refl -> case forgetPRCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag SRCoTrans as = case forgetAtArg0 as of Refl -> case forgetPRCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPRCo (atArg1 as) of Refl -> Refl
forgetFromSDescTag SRCoSub as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag (SRCoNew _) as = case forgetAtArg0 as of Refl -> case forgetPTys (atArg0 as) of Refl -> Refl
forgetFromSDescTag (SRCoArr _) as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPRCo (atArg2 as) of Refl -> case forgetAtArg3 as of Refl -> case forgetPRCo (atArg3 as) of Refl -> Refl
forgetFromSDescTag (SRCoAll _) as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPK (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPRCo1 (atArg2 as) of Refl -> Refl
forgetFromSDescTag (SRCoAllD _) as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPKCo (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPRCo1 (atArg2 as) of Refl -> Refl
forgetFromSDescTag (SRCoExists _) as = case forgetAtArg0 as of Refl -> case forgetPRCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag (SRCoPi _ _ _) as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPRCo1 (atArg2 as) of Refl -> Refl
forgetFromSDescTag (SRCoPiD _ _ _) as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPRCo1 (atArg2 as) of Refl -> Refl
forgetFromSDescTag (SRCoCon _) as = case forgetAtArg0 as of Refl -> case forgetPRArgs (atArg0 as) of Refl -> Refl
forgetFromSDescTag SRCoApp as = case forgetAtArg0 as of Refl -> case forgetPRCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo (atArg1 as) of Refl -> Refl
forgetFromSDescTag SRCoDom as = case forgetAtArg0 as of Refl -> case forgetPRCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag SRCoSoloField as = case forgetAtArg0 as of Refl -> case forgetPRCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag SRCoCod as = case forgetAtArg0 as of Refl -> case forgetPRCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag SRCoInst as = case forgetAtArg0 as of Refl -> case forgetPRCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> Refl
forgetFromSDescTag SRCoInstK as = case forgetAtArg0 as of Refl -> case forgetPRCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> Refl
forgetFromSDescTag SRCoInstArr as = case forgetAtArg0 as of Refl -> case forgetPRCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> Refl
forgetFromSDescTag SRCoFunDom as = case forgetAtArg0 as of Refl -> case forgetPRCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag SRCoFunInst as = case forgetAtArg0 as of Refl -> case forgetPRCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPE (atArg1 as) of Refl -> Refl
forgetFromSDescTag SRCoPiDom as = case forgetAtArg0 as of Refl -> case forgetPRCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag SRCoInstR as = case forgetAtArg0 as of Refl -> case forgetPRCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPE (atArg1 as) of Refl -> Refl
forgetFromSDescTag SRCoCoInst as = case forgetAtArg0 as of Refl -> case forgetPRCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo (atArg1 as) of Refl -> Refl
forgetFromSDescTag SRCoRCoArrL as = case forgetAtArg0 as of Refl -> case forgetPRCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag SRCoRCoArrR as = case forgetAtArg0 as of Refl -> case forgetPRCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag SRCoRCoInst as = case forgetAtArg0 as of Refl -> case forgetPRCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPRCo (atArg1 as) of Refl -> Refl
forgetFromSDescTag (SRCoField _ _) as = case forgetAtArg0 as of Refl -> case forgetPTys (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPRArgs (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPEs (atArg2 as) of Refl -> case forgetAtArg3 as of Refl -> case forgetPRCo (atArg3 as) of Refl -> Refl
forgetFromSDescTag SRCoSizeArr as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPRCo (atArg1 as) of Refl -> Refl
forgetFromSDescTag SRCoSizeArrCod as = case forgetAtArg0 as of Refl -> case forgetPRCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag SRANom as = case forgetAtArg0 as of Refl -> case forgetPCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag SRARep as = case forgetAtArg0 as of Refl -> case forgetPRCo (atArg0 as) of Refl -> Refl
forgetFromSDescTag SRAPhant as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> Refl
forgetFromSDescTag SRASizeOrd as = case forgetAtArg0 as of Refl -> case forgetPSizeOrd (atArg0 as) of Refl -> Refl
forgetFromSDescTag SRASizeSub as = case forgetAtArg0 as of Refl -> case forgetPSizeSub (atArg0 as) of Refl -> Refl
forgetFromSDescTag SSMCoRefl as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> Refl
forgetFromSDescTag (SSMCoOne _) as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPTy (atArg2 as) of Refl -> case forgetAtArg3 as of Refl -> case forgetPTy (atArg3 as) of Refl -> Refl
forgetFromSDescTag (SSMCoArr _) as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPSubMultCo (atArg2 as) of Refl -> case forgetAtArg3 as of Refl -> case forgetPSubMultCo (atArg3 as) of Refl -> Refl
forgetFromSDescTag (SSMCoAll _) as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPK (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPSubMultCo1 (atArg2 as) of Refl -> Refl
forgetFromSDescTag (SSMCoPi _ _) as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPSubMultCo1 (atArg2 as) of Refl -> Refl
forgetFromSDescTag SSMCoTrans as = case forgetAtArg0 as of Refl -> case forgetPSubMultCo (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPSubMultCo (atArg1 as) of Refl -> Refl
forgetFromSDescTag SSOrdCast as = case forgetAtArg0 as of Refl -> case forgetPSizeOrd (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPCo (atArg2 as) of Refl -> Refl
forgetFromSDescTag (SSOrdReflLe _) as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> Refl
forgetFromSDescTag SSOrdZeroLe as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> Refl
forgetFromSDescTag SSOrdUpLt as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> Refl
forgetFromSDescTag (SSOrdTransLe _) as = case forgetAtArg0 as of Refl -> case forgetPSizeOrd (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPSizeOrd (atArg1 as) of Refl -> Refl
forgetFromSDescTag (SSOrdTransLt _) as = case forgetAtArg0 as of Refl -> case forgetPSizeOrd (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPSizeOrd (atArg1 as) of Refl -> Refl
forgetFromSDescTag (SSOrdTransLtLe _) as = case forgetAtArg0 as of Refl -> case forgetPSizeOrd (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPSizeOrd (atArg1 as) of Refl -> Refl
forgetFromSDescTag (SSOrdTransLeLt _) as = case forgetAtArg0 as of Refl -> case forgetPSizeOrd (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPSizeOrd (atArg1 as) of Refl -> Refl
forgetFromSDescTag SSOrdLtToLe as = case forgetAtArg0 as of Refl -> case forgetPSizeOrd (atArg0 as) of Refl -> Refl
forgetFromSDescTag SSOrdUpMonoLe as = case forgetAtArg0 as of Refl -> case forgetPSizeOrd (atArg0 as) of Refl -> Refl
forgetFromSDescTag SSOrdUpMonoLt as = case forgetAtArg0 as of Refl -> case forgetPSizeOrd (atArg0 as) of Refl -> Refl
forgetFromSDescTag SSOrdLtUp as = case forgetAtArg0 as of Refl -> case forgetPSizeOrd (atArg0 as) of Refl -> Refl
forgetFromSDescTag SSOrdUpLe as = case forgetAtArg0 as of Refl -> case forgetPSizeOrd (atArg0 as) of Refl -> Refl
forgetFromSDescTag SSOrdMaxL as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> Refl
forgetFromSDescTag SSOrdMaxR as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> Refl
forgetFromSDescTag SSOrdMaxLubLe as = case forgetAtArg0 as of Refl -> case forgetPSizeOrd (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPSizeOrd (atArg1 as) of Refl -> Refl
forgetFromSDescTag (SSOrdMaxLubLt _) as = case forgetAtArg0 as of Refl -> case forgetPSizeOrd (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPSizeOrd (atArg1 as) of Refl -> Refl
forgetFromSDescTag SSOrdFinInf as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> Refl
forgetFromSDescTag SSOrdLeInf as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> Refl
forgetFromSDescTag SSOrdExtZeroLe as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> Refl
forgetFromSDescTag SSOrdFinMonoLe as = case forgetAtArg0 as of Refl -> case forgetPSizeOrd (atArg0 as) of Refl -> Refl
forgetFromSDescTag SSOrdFinUnpackLe as = case forgetAtArg0 as of Refl -> case forgetPSizeOrd (atArg0 as) of Refl -> Refl
forgetFromSDescTag SSOrdFinLt as = case forgetAtArg0 as of Refl -> case forgetPSizeOrd (atArg0 as) of Refl -> Refl
forgetFromSDescTag SSOrdFinUnpackLt as = case forgetAtArg0 as of Refl -> case forgetPSizeOrd (atArg0 as) of Refl -> Refl
forgetFromSDescTag SSOrdExtLtToLe as = case forgetAtArg0 as of Refl -> case forgetPSizeOrd (atArg0 as) of Refl -> Refl
forgetFromSDescTag SSOrdExtUpLe as = case forgetAtArg0 as of Refl -> case forgetPSizeOrd (atArg0 as) of Refl -> Refl
forgetFromSDescTag SSOrdExtLtToUpLe as = case forgetAtArg0 as of Refl -> case forgetPSizeOrd (atArg0 as) of Refl -> Refl
forgetFromSDescTag SSOrdExtMaxLubLe as = case forgetAtArg0 as of Refl -> case forgetPSizeOrd (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPSizeOrd (atArg1 as) of Refl -> Refl
forgetFromSDescTag SSubCast as = case forgetAtArg0 as of Refl -> case forgetPSizeSub (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo (atArg1 as) of Refl -> Refl
forgetFromSDescTag SSubRefl as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> Refl
forgetFromSDescTag SSubTrans as = case forgetAtArg0 as of Refl -> case forgetPSizeSub (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPSizeSub (atArg1 as) of Refl -> Refl
forgetFromSDescTag (SSubFun _) as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPSizeSub (atArg2 as) of Refl -> case forgetAtArg3 as of Refl -> case forgetPSizeSub (atArg3 as) of Refl -> Refl
forgetFromSDescTag (SSubDelay _) as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPTy (atArg2 as) of Refl -> case forgetAtArg3 as of Refl -> case forgetPTy (atArg3 as) of Refl -> case forgetAtArg4 as of Refl -> case forgetPSizeOrd (atArg4 as) of Refl -> case forgetAtArg5 as of Refl -> case forgetPSizeSub2 (atArg5 as) of Refl -> Refl
forgetFromSDescTag (SEMatch _) _ = Refl
forgetFromSDescTag SEMultOne _ = Refl
forgetFromSDescTag SEMultMany _ = Refl
forgetFromSDescTag SEMultMul as = case forgetAtArg0 as of Refl -> case forgetPE (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPE (atArg1 as) of Refl -> Refl
forgetFromSDescTag SESize0 _ = Refl
forgetFromSDescTag SESizeUp as = case forgetAtArg0 as of Refl -> case forgetPE (atArg0 as) of Refl -> Refl
forgetFromSDescTag SESizeMax as = case forgetAtArg0 as of Refl -> case forgetPE (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPE (atArg1 as) of Refl -> Refl
forgetFromSDescTag SESizeFin as = case forgetAtArg0 as of Refl -> case forgetPE (atArg0 as) of Refl -> Refl
forgetFromSDescTag SESizeInfty _ = Refl
forgetFromSDescTag (SELam _) as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPE1 (atArg2 as) of Refl -> Refl
forgetFromSDescTag (SELamR _ _) as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPE1 (atArg2 as) of Refl -> Refl
forgetFromSDescTag SEApp as = case forgetAtArg0 as of Refl -> case forgetPE (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPE (atArg1 as) of Refl -> Refl
forgetFromSDescTag (SETLam _) as = case forgetAtArg0 as of Refl -> case forgetPK (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPE1 (atArg1 as) of Refl -> Refl
forgetFromSDescTag SETApp as = case forgetAtArg0 as of Refl -> case forgetPE (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> Refl
forgetFromSDescTag SECoLam as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPE1 (atArg2 as) of Refl -> Refl
forgetFromSDescTag SECoLamR as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPE1 (atArg2 as) of Refl -> Refl
forgetFromSDescTag SEPack as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPE (atArg2 as) of Refl -> Refl
forgetFromSDescTag SEUnpack as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPE (atArg2 as) of Refl -> case forgetAtArg3 as of Refl -> case forgetPTy (atArg3 as) of Refl -> case forgetAtArg4 as of Refl -> case forgetPE2 (atArg4 as) of Refl -> Refl
forgetFromSDescTag SEObservedCase as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPE (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPE (atArg2 as) of Refl -> case forgetAtArg3 as of Refl -> case forgetPTy (atArg3 as) of Refl -> case forgetAtArg4 as of Refl -> case forgetPEs2 (atArg4 as) of Refl -> Refl
forgetFromSDescTag SEObservedField as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPE (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPE (atArg2 as) of Refl -> Refl
forgetFromSDescTag SEPrivateField as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPE (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPE (atArg2 as) of Refl -> Refl
forgetFromSDescTag SEUnpackNested as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPE (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPTy (atArg2 as) of Refl -> case forgetAtArg3 as of Refl -> case forgetPEs2 (atArg3 as) of Refl -> Refl
forgetFromSDescTag SEUnpackCase as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPE (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPTy (atArg2 as) of Refl -> case forgetAtArg3 as of Refl -> case forgetPEs1 (atArg3 as) of Refl -> Refl
forgetFromSDescTag SEUnpackPack as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPTy (atArg2 as) of Refl -> case forgetAtArg3 as of Refl -> case forgetPE (atArg3 as) of Refl -> case forgetAtArg4 as of Refl -> case forgetPE2 (atArg4 as) of Refl -> Refl
forgetFromSDescTag SECoApp as = case forgetAtArg0 as of Refl -> case forgetPE (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo (atArg1 as) of Refl -> Refl
forgetFromSDescTag SECoAppR as = case forgetAtArg0 as of Refl -> case forgetPE (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPRCo (atArg1 as) of Refl -> Refl
forgetFromSDescTag SECast as = case forgetAtArg0 as of Refl -> case forgetPE (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo (atArg1 as) of Refl -> Refl
forgetFromSDescTag SECastR as = case forgetAtArg0 as of Refl -> case forgetPE (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPRCo (atArg1 as) of Refl -> Refl
forgetFromSDescTag SESubMult as = case forgetAtArg0 as of Refl -> case forgetPE (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPSubMultCo (atArg1 as) of Refl -> Refl
forgetFromSDescTag SESizeOrdLam as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPE1 (atArg1 as) of Refl -> Refl
forgetFromSDescTag SESizeSubLam as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPE1 (atArg2 as) of Refl -> Refl
forgetFromSDescTag SESizeOrdApp as = case forgetAtArg0 as of Refl -> case forgetPE (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPSizeOrd (atArg1 as) of Refl -> Refl
forgetFromSDescTag SESizeSubApp as = case forgetAtArg0 as of Refl -> case forgetPE (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPSizeSub (atArg1 as) of Refl -> Refl
forgetFromSDescTag (SEDelay _) as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPE (atArg2 as) of Refl -> Refl
forgetFromSDescTag SEForce as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPSizeOrd (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPE (atArg2 as) of Refl -> Refl
forgetFromSDescTag SECoerceSize as = case forgetAtArg0 as of Refl -> case forgetPE (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPSizeSub (atArg1 as) of Refl -> Refl
forgetFromSDescTag (SECon _ _ _) as = case forgetAtArg0 as of Refl -> case forgetPTys (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTys (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPRArgs (atArg2 as) of Refl -> case forgetAtArg3 as of Refl -> case forgetPEs (atArg3 as) of Refl -> Refl
forgetFromSDescTag (SEIntAdd _) as =
    case forgetAtArg0 as of Refl -> case forgetPE (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPE (atArg1 as) of Refl -> Refl
forgetFromSDescTag SESolo as = case forgetAtArg0 as of Refl -> case forgetPE (atArg0 as) of Refl -> Refl
forgetFromSDescTag SECaseSolo as =
    case forgetAtArg0 as of Refl -> case forgetPE (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPE (atArg1 as) of Refl -> Refl
forgetFromSDescTag (SECaseLit _) as = case forgetAtArg0 as of Refl -> case forgetPE (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPEs1 (atArg2 as) of Refl -> case forgetAtArg3 as of Refl -> case forgetPE1 (atArg3 as) of Refl -> Refl
forgetFromSDescTag SECase as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPE (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPTy (atArg2 as) of Refl -> case forgetAtArg3 as of Refl -> case forgetPEs (atArg3 as) of Refl -> Refl
forgetFromSDescTag SECaseMatch as = case forgetAtArg0 as of Refl -> case forgetPE (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPE (atArg2 as) of Refl -> case forgetAtArg3 as of Refl -> case forgetPE (atArg3 as) of Refl -> Refl
forgetFromSDescTag SECaseR as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPE (atArg2 as) of Refl -> case forgetAtArg3 as of Refl -> case forgetPCo (atArg3 as) of Refl -> case forgetAtArg4 as of Refl -> case forgetPTy (atArg4 as) of Refl -> case forgetAtArg5 as of Refl -> case forgetPEs (atArg5 as) of Refl -> Refl
forgetFromSDescTag SELet as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPTy (atArg1 as) of Refl -> case forgetAtArg2 as of Refl -> case forgetPE (atArg2 as) of Refl -> case forgetAtArg3 as of Refl -> case forgetPE1 (atArg3 as) of Refl -> Refl
forgetFromSDescTag SEFix as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPE1 (atArg1 as) of Refl -> Refl
forgetFromSDescTag (SELit _) _ = Refl
forgetFromSDescTag SETy as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> Refl
forgetFromSDescTag SEAbsurd as = case forgetAtArg0 as of Refl -> case forgetPTy (atArg0 as) of Refl -> case forgetAtArg1 as of Refl -> case forgetPCo (atArg1 as) of Refl -> Refl

-- | Fold a scoped generic term into a concrete scoped syntax node.
fromSDescNode :: forall {d :: Nat} {n :: Nat}. STm4 SynTag (Bounds d n) -> SNode (Bounds d n)
fromSDescNode (SDVarTy i) = SNTy (TVar i)
fromSDescNode (SDVarCo i) = SNCo (CoVar i)
fromSDescNode (SDVarRCo i) = SNRCo (RCoVar i)
fromSDescNode (SDVarE i) = SNE (EVar i)
fromSDescNode (SDVarSizeOrd i) = SNSizeOrd (SOrdVar i)
fromSDescNode (SDVarSizeSub i) = SNSizeSub (SSubVar i)
fromSDescNode (SDCon tag args) = fromSDescTag tag (fromSDescArgs4 args)

-- | Fold a list of scoped generic terms into concrete scoped syntax nodes.
fromSDescTms4 :: forall {d :: Nat} {n :: Nat}. List (STm4 SynTag (Bounds d n)) -> List (SNode (Bounds d n))
fromSDescTms4 [] = []
fromSDescTms4 (t : ts) = fromSDescNode t : fromSDescTms4 ts

fromSDescArg4 :: forall {d :: Nat} {n :: Nat}. SArg4 SynTag (Bounds d n) -> SArgNode (Bounds d n)
fromSDescArg4 (SAOne t) = SANOne (fromSDescNode t)
fromSDescArg4 (SAMany ts) = SANMany (fromSDescTms4 ts)
fromSDescArg4 (SAUnder a) = SANUnder (fromSDescArg4 a)

fromSDescArgs4 :: forall {d :: Nat} {n :: Nat}. List (SArg4 SynTag (Bounds d n)) -> List (SArgNode (Bounds d n))
fromSDescArgs4 [] = []
fromSDescArgs4 (a : as) = fromSDescArg4 a : fromSDescArgs4 as

-- | Fold a raw generic term into a concrete raw syntax node.
fromDescNode :: Tm4 SynTag -> Node
fromDescNode (DVar VTy i) = NTy (R.TVar i)
fromDescNode (DVar VCo i) = NCo (R.CoVar i)
fromDescNode (DVar VRCo i) = NRCo (R.RCoVar i)
fromDescNode (DVar VEx i) = NE (R.EVar i)
fromDescNode (DVar VSizeOrd i) = NSizeOrd (R.SOrdVar i)
fromDescNode (DVar VSizeSub i) = NSizeSub (R.SSubVar i)
fromDescNode (DCon tag args) = fromDescTag tag (fromDescArgs4 args)

-- | Fold a list of raw generic terms into concrete raw syntax nodes.
fromDescTms4 :: List (Tm4 SynTag) -> List Node
fromDescTms4 [] = []
fromDescTms4 (t : ts) = fromDescNode t : fromDescTms4 ts

fromDescArg4 :: Arg4 SynTag -> ArgNode
fromDescArg4 (AOne t) = ANOne (fromDescNode t)
fromDescArg4 (AMany ts) = ANMany (fromDescTms4 ts)
fromDescArg4 (AUnder a) = ANUnder (fromDescArg4 a)

fromDescArgs4 :: List (Arg4 SynTag) -> List ArgNode
fromDescArgs4 [] = []
fromDescArgs4 (a : as) = fromDescArg4 a : fromDescArgs4 as

-- | 'fromSDescNode' commutes with forgetting bounds.
forgetFromSDescNode :: forall {d :: Nat} {n :: Nat}. foreach (st :: STm4 SynTag (Bounds d n)) -> forgetNode (fromSDescNode st) :~: fromDescNode (forgetTm4 st)
forgetFromSDescNode (SDVarTy _) = Refl
forgetFromSDescNode (SDVarCo _) = Refl
forgetFromSDescNode (SDVarRCo _) = Refl
forgetFromSDescNode (SDVarE _) = Refl
forgetFromSDescNode (SDVarSizeOrd _) = Refl
forgetFromSDescNode (SDVarSizeSub _) = Refl
forgetFromSDescNode (SDCon tag args) = case forgetFromSDescArgs4 args of Refl -> forgetFromSDescTag tag (fromSDescArgs4 args)

forgetFromSDescTms4 :: forall {d :: Nat} {n :: Nat}. foreach (sts :: List (STm4 SynTag (Bounds d n))) -> forgetNodes (fromSDescTms4 sts) :~: fromDescTms4 (forgetTms4 sts)
forgetFromSDescTms4 [] = Refl
forgetFromSDescTms4 (t : ts) = case forgetFromSDescNode t of Refl -> case forgetFromSDescTms4 ts of Refl -> Refl

forgetFromSDescArg4 :: forall {d :: Nat} {n :: Nat}. foreach (a :: SArg4 SynTag (Bounds d n)) -> forgetArgNode (fromSDescArg4 a) :~: fromDescArg4 (forgetArg4 a)
forgetFromSDescArg4 (SAOne t) = case forgetFromSDescNode t of Refl -> Refl
forgetFromSDescArg4 (SAMany ts) = case forgetFromSDescTms4 ts of Refl -> Refl
forgetFromSDescArg4 (SAUnder a) = case forgetFromSDescArg4 a of Refl -> Refl

forgetFromSDescArgs4 :: forall {d :: Nat} {n :: Nat}. foreach (as :: List (SArg4 SynTag (Bounds d n))) -> forgetArgNodes (fromSDescArgs4 as) :~: fromDescArgs4 (forgetArgs4 as)
forgetFromSDescArgs4 [] = Refl
forgetFromSDescArgs4 (a : as) = case forgetFromSDescArg4 a of Refl -> case forgetFromSDescArgs4 as of Refl -> Refl

-- | Decode a scoped generic term as a scoped 'Kind'.
fromSDescK :: forall {d :: Nat} {n :: Nat}. STm4 SynTag (Bounds d n) -> Kind (Bounds d n)
fromSDescK st = projK (fromSDescNode st)

-- | 'fromSDescK' commutes with forgetting bounds.
forgetFromSDescK :: forall {d :: Nat} {n :: Nat}. foreach (st :: STm4 SynTag (Bounds d n)) -> forgetK (fromSDescK st) :~: rawProjK (fromDescNode (forgetTm4 st))
forgetFromSDescK st = case forgetProjK (fromSDescNode st) of Refl -> case forgetFromSDescNode st of Refl -> Refl

-- | Decode a scoped generic term as a scoped 'Ty'.
fromSDescTy :: forall {d :: Nat} {n :: Nat}. STm4 SynTag (Bounds d n) -> Ty (Bounds d n)
fromSDescTy st = projTy (fromSDescNode st)

-- | 'fromSDescTy' commutes with forgetting bounds.
forgetFromSDescTy :: forall {d :: Nat} {n :: Nat}. foreach (st :: STm4 SynTag (Bounds d n)) -> forgetTy (fromSDescTy st) :~: rawProjTy (fromDescNode (forgetTm4 st))
forgetFromSDescTy st = case forgetProjTy (fromSDescNode st) of Refl -> case forgetFromSDescNode st of Refl -> Refl

-- | Decode a scoped generic term as a scoped 'Co'.
fromSDescCo :: forall {d :: Nat} {n :: Nat}. STm4 SynTag (Bounds d n) -> Co (Bounds d n)
fromSDescCo st = projCo (fromSDescNode st)

-- | 'fromSDescCo' commutes with forgetting bounds.
forgetFromSDescCo :: forall {d :: Nat} {n :: Nat}. foreach (st :: STm4 SynTag (Bounds d n)) -> forgetCo (fromSDescCo st) :~: rawProjCo (fromDescNode (forgetTm4 st))
forgetFromSDescCo st = case forgetProjCo (fromSDescNode st) of Refl -> case forgetFromSDescNode st of Refl -> Refl

-- | Decode a scoped generic term as a scoped 'KCo'.
fromSDescKCo :: forall {d :: Nat} {n :: Nat}. STm4 SynTag (Bounds d n) -> KCo (Bounds d n)
fromSDescKCo st = projKCo (fromSDescNode st)

-- | 'fromSDescKCo' commutes with forgetting bounds.
forgetFromSDescKCo :: forall {d :: Nat} {n :: Nat}. foreach (st :: STm4 SynTag (Bounds d n)) -> forgetKCo (fromSDescKCo st) :~: rawProjKCo (fromDescNode (forgetTm4 st))
forgetFromSDescKCo st = case forgetProjKCo (fromSDescNode st) of Refl -> case forgetFromSDescNode st of Refl -> Refl

-- | Decode a scoped generic term as a scoped 'RCo'.
fromSDescRCo :: forall {d :: Nat} {n :: Nat}. STm4 SynTag (Bounds d n) -> RCo (Bounds d n)
fromSDescRCo st = projRCo (fromSDescNode st)

-- | 'fromSDescRCo' commutes with forgetting bounds.
forgetFromSDescRCo :: forall {d :: Nat} {n :: Nat}. foreach (st :: STm4 SynTag (Bounds d n)) -> forgetRCo (fromSDescRCo st) :~: rawProjRCo (fromDescNode (forgetTm4 st))
forgetFromSDescRCo st = case forgetProjRCo (fromSDescNode st) of Refl -> case forgetFromSDescNode st of Refl -> Refl

-- | Decode a scoped generic term as a scoped 'RArg'.
fromSDescRArg :: forall {d :: Nat} {n :: Nat}. STm4 SynTag (Bounds d n) -> RArg (Bounds d n)
fromSDescRArg st = projRArg (fromSDescNode st)

-- | 'fromSDescRArg' commutes with forgetting bounds.
forgetFromSDescRArg :: forall {d :: Nat} {n :: Nat}. foreach (st :: STm4 SynTag (Bounds d n)) -> forgetRArg (fromSDescRArg st) :~: rawProjRArg (fromDescNode (forgetTm4 st))
forgetFromSDescRArg st = case forgetProjRArg (fromSDescNode st) of Refl -> case forgetFromSDescNode st of Refl -> Refl

-- | Decode a scoped generic term as a scoped 'SubMultCo'.
fromSDescSubMultCo :: forall {d :: Nat} {n :: Nat}. STm4 SynTag (Bounds d n) -> SubMultCo (Bounds d n)
fromSDescSubMultCo st = projSubMultCo (fromSDescNode st)

-- | 'fromSDescSubMultCo' commutes with forgetting bounds.
forgetFromSDescSubMultCo :: forall {d :: Nat} {n :: Nat}. foreach (st :: STm4 SynTag (Bounds d n)) -> forgetSubMultCo (fromSDescSubMultCo st) :~: rawProjSubMultCo (fromDescNode (forgetTm4 st))
forgetFromSDescSubMultCo st = case forgetProjSubMultCo (fromSDescNode st) of Refl -> case forgetFromSDescNode st of Refl -> Refl

-- | Decode a scoped generic term as a scoped 'SizeOrdEv'.
fromSDescSizeOrd :: forall {d :: Nat} {n :: Nat}. STm4 SynTag (Bounds d n) -> SizeOrdEv (Bounds d n)
fromSDescSizeOrd st = projSizeOrd (fromSDescNode st)

-- | 'fromSDescSizeOrd' commutes with forgetting bounds.
forgetFromSDescSizeOrd :: forall {d :: Nat} {n :: Nat}. foreach (st :: STm4 SynTag (Bounds d n)) -> forgetSizeOrd (fromSDescSizeOrd st) :~: rawProjSizeOrd (fromDescNode (forgetTm4 st))
forgetFromSDescSizeOrd st = case forgetProjSizeOrd (fromSDescNode st) of Refl -> case forgetFromSDescNode st of Refl -> Refl

-- | Decode a scoped generic term as a scoped 'SizeSubEv'.
fromSDescSizeSub :: forall {d :: Nat} {n :: Nat}. STm4 SynTag (Bounds d n) -> SizeSubEv (Bounds d n)
fromSDescSizeSub st = projSizeSub (fromSDescNode st)

-- | 'fromSDescSizeSub' commutes with forgetting bounds.
forgetFromSDescSizeSub :: forall {d :: Nat} {n :: Nat}. foreach (st :: STm4 SynTag (Bounds d n)) -> forgetSizeSub (fromSDescSizeSub st) :~: rawProjSizeSub (fromDescNode (forgetTm4 st))
forgetFromSDescSizeSub st = case forgetProjSizeSub (fromSDescNode st) of Refl -> case forgetFromSDescNode st of Refl -> Refl

-- | Decode a scoped generic term as a scoped 'Expr'.
fromSDescE :: forall {d :: Nat} {n :: Nat}. STm4 SynTag (Bounds d n) -> Expr (Bounds d n)
fromSDescE st = projE (fromSDescNode st)

-- | 'fromSDescE' commutes with forgetting bounds.
forgetFromSDescE :: forall {d :: Nat} {n :: Nat}. foreach (st :: STm4 SynTag (Bounds d n)) -> forgetE (fromSDescE st) :~: rawProjE (fromDescNode (forgetTm4 st))
forgetFromSDescE st = case forgetProjE (fromSDescNode st) of Refl -> case forgetFromSDescNode st of Refl -> Refl

-- | Decode a scoped generic term list as a list of scoped 'Ty' values.
fromSDescTys :: forall {d :: Nat} {n :: Nat}. List (STm4 SynTag (Bounds d n)) -> List (Ty (Bounds d n))
fromSDescTys sts = projTys (fromSDescTms4 sts)

-- | 'fromSDescTys' commutes with forgetting bounds.
forgetFromSDescTys :: forall {d :: Nat} {n :: Nat}. foreach (sts :: List (STm4 SynTag (Bounds d n))) -> forgetTys (fromSDescTys sts) :~: rawProjTys (fromDescTms4 (forgetTms4 sts))
forgetFromSDescTys sts = case forgetProjTys (fromSDescTms4 sts) of Refl -> case forgetFromSDescTms4 sts of Refl -> Refl

-- | Decode a scoped generic term list as a list of scoped 'Co' values.
fromSDescCos :: forall {d :: Nat} {n :: Nat}. List (STm4 SynTag (Bounds d n)) -> List (Co (Bounds d n))
fromSDescCos sts = projCos (fromSDescTms4 sts)

-- | 'fromSDescCos' commutes with forgetting bounds.
forgetFromSDescCos :: forall {d :: Nat} {n :: Nat}. foreach (sts :: List (STm4 SynTag (Bounds d n))) -> forgetCos (fromSDescCos sts) :~: rawProjCos (fromDescTms4 (forgetTms4 sts))
forgetFromSDescCos sts = case forgetProjCos (fromSDescTms4 sts) of Refl -> case forgetFromSDescTms4 sts of Refl -> Refl

-- | Decode a scoped generic term list as a list of scoped 'RArg' values.
fromSDescRArgs :: forall {d :: Nat} {n :: Nat}. List (STm4 SynTag (Bounds d n)) -> List (RArg (Bounds d n))
fromSDescRArgs sts = projRArgs (fromSDescTms4 sts)

-- | 'fromSDescRArgs' commutes with forgetting bounds.
forgetFromSDescRArgs :: forall {d :: Nat} {n :: Nat}. foreach (sts :: List (STm4 SynTag (Bounds d n))) -> forgetRArgs (fromSDescRArgs sts) :~: rawProjRArgs (fromDescTms4 (forgetTms4 sts))
forgetFromSDescRArgs sts = case forgetProjRArgs (fromSDescTms4 sts) of Refl -> case forgetFromSDescTms4 sts of Refl -> Refl

-- | Decode a scoped generic term list as a list of scoped 'Expr' values.
fromSDescEs :: forall {d :: Nat} {n :: Nat}. List (STm4 SynTag (Bounds d n)) -> List (Expr (Bounds d n))
fromSDescEs sts = projEs (fromSDescTms4 sts)

-- | 'fromSDescEs' commutes with forgetting bounds.
forgetFromSDescEs :: forall {d :: Nat} {n :: Nat}. foreach (sts :: List (STm4 SynTag (Bounds d n))) -> forgetEs (fromSDescEs sts) :~: rawProjEs (fromDescTms4 (forgetTms4 sts))
forgetFromSDescEs sts = case forgetProjEs (fromSDescTms4 sts) of Refl -> case forgetFromSDescTms4 sts of Refl -> Refl

-- | 'fromDescNode' inverts 'toDescK'.
fromDescNodeToK :: foreach (raw :: R.Kind) -> fromDescNode (toDescK raw) :~: NK raw
fromDescNodeToK R.KType = Refl
fromDescNodeToK (R.KUnboxed _) = Refl
fromDescNodeToK (R.KTy x0) = case fromDescNodeToTy x0 of Refl -> Refl
fromDescNodeToK (R.KFun x0 x1 x2) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToK x1 of Refl -> case fromDescNodeToK x2 of Refl -> Refl
fromDescNodeToK (R.KCoFun x0 x1 x2) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToTy x1 of Refl -> case fromDescNodeToK x2 of Refl -> Refl

-- | 'fromDescNode' inverts 'toDescTy'.
fromDescNodeToTy :: foreach (raw :: R.Ty) -> fromDescNode (toDescTy raw) :~: NTy raw
fromDescNodeToTy (R.TVar _) = Refl
fromDescNodeToTy R.TMatchability = Refl
fromDescNodeToTy R.TMultiplicity = Refl
fromDescNodeToTy R.TMultOne = Refl
fromDescNodeToTy R.TMultMany = Refl
fromDescNodeToTy (R.TMultMul x0 x1) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToTy x1 of Refl -> Refl
fromDescNodeToTy R.TSize = Refl
fromDescNodeToTy R.TExtSize = Refl
fromDescNodeToTy R.TSize0 = Refl
fromDescNodeToTy (R.TSizeUp x0) = case fromDescNodeToTy x0 of Refl -> Refl
fromDescNodeToTy (R.TSolo x0) = case fromDescNodeToTy x0 of Refl -> Refl
fromDescNodeToTy (R.TSizeMax x0 x1) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToTy x1 of Refl -> Refl
fromDescNodeToTy (R.TSizeFin x0) = case fromDescNodeToTy x0 of Refl -> Refl
fromDescNodeToTy R.TSizeInfty = Refl
fromDescNodeToTy (R.TSizeLt _ x0 x1) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToTy x1 of Refl -> Refl
fromDescNodeToTy (R.TSizeLe _ x0 x1) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToTy x1 of Refl -> Refl
fromDescNodeToTy (R.TSizeSub x0 x1) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToTy x1 of Refl -> Refl
fromDescNodeToTy (R.TDelayed _ x0 x1) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToTy x1 of Refl -> Refl
fromDescNodeToTy (R.TSizeArr x0 x1) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToTy x1 of Refl -> Refl
fromDescNodeToTy (R.THidden x0) = case fromDescNodeToE x0 of Refl -> Refl
fromDescNodeToTy (R.TArr _ x0 x1 x2 x3) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToTy x1 of Refl -> case fromDescNodeToTy x2 of Refl -> case fromDescNodeToTy x3 of Refl -> Refl
fromDescNodeToTy (R.TAll _ x0 x1 x2) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToK x1 of Refl -> case fromDescNodeToTy x2 of Refl -> Refl
fromDescNodeToTy (R.TExists _ x1 x2) = case fromDescNodeToK x1 of Refl -> case fromDescNodeToTy x2 of Refl -> Refl
fromDescNodeToTy (R.TPi _ _ x1 x2 x3) = case fromDescNodeToTy x1 of Refl -> case fromDescNodeToTy x2 of Refl -> case fromDescNodeToTy x3 of Refl -> Refl
fromDescNodeToTy (R.TCoArr x0 x1 x2) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToTy x1 of Refl -> case fromDescNodeToTy x2 of Refl -> Refl
fromDescNodeToTy (R.TCoArrR x0 x1 x2) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToTy x1 of Refl -> case fromDescNodeToTy x2 of Refl -> Refl
fromDescNodeToTy (R.TCon _) = Refl
fromDescNodeToTy (R.TFam _ x1) = case fromDescNodeToTys x1 of Refl -> Refl
fromDescNodeToTy (R.TPrim _) = Refl
fromDescNodeToTy (R.TApp x0 x1) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToTy x1 of Refl -> Refl
fromDescNodeToTy (R.TCast x0 x1) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToKCo x1 of Refl -> Refl
fromDescNodeToTy (R.TCApp x0 x1) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToCo x1 of Refl -> Refl
fromDescNodeToTy (R.TPro _ _ x2 x3) = case fromDescNodeToTys x2 of Refl -> case fromDescNodeToTys x3 of Refl -> Refl
fromDescNodeToTy (R.TTm x0) = case fromDescNodeToE x0 of Refl -> Refl

-- | 'fromDescNode' inverts 'toDescCo'.
fromDescNodeToCo :: foreach (raw :: R.Co) -> fromDescNode (toDescCo raw) :~: NCo raw
fromDescNodeToCo (R.CoVar _) = Refl
fromDescNodeToCo (R.CoRefl x0) = case fromDescNodeToTy x0 of Refl -> Refl
fromDescNodeToCo (R.CoSym x0) = case fromDescNodeToCo x0 of Refl -> Refl
fromDescNodeToCo (R.CoTrans x0 x1) = case fromDescNodeToCo x0 of Refl -> case fromDescNodeToCo x1 of Refl -> Refl
fromDescNodeToCo (R.CoCon _ x1) = case fromDescNodeToCos x1 of Refl -> Refl
fromDescNodeToCo (R.CoFamily _ _ x2 x3) = case fromDescNodeToTys x2 of Refl -> case fromDescNodeToTys x3 of Refl -> Refl
fromDescNodeToCo (R.CoFamilyCong _ x1) = case fromDescNodeToCos x1 of Refl -> Refl
fromDescNodeToCo (R.CoApp x0 x1) = case fromDescNodeToCo x0 of Refl -> case fromDescNodeToCo x1 of Refl -> Refl
fromDescNodeToCo (R.CoCApp x0 x1 x2) = case fromDescNodeToCo x0 of Refl -> case fromDescNodeToCo x1 of Refl -> case fromDescNodeToCo x2 of Refl -> Refl
fromDescNodeToCo (R.CoAppL x0) = case fromDescNodeToCo x0 of Refl -> Refl
fromDescNodeToCo (R.CoAppR x0) = case fromDescNodeToCo x0 of Refl -> Refl
fromDescNodeToCo (R.CoPro _ _ x2 x3) = case fromDescNodeToTys x2 of Refl -> case fromDescNodeToCos x3 of Refl -> Refl
fromDescNodeToCo (R.CoStep x0 x1) = case fromDescNodeToE x0 of Refl -> case fromDescNodeToE x1 of Refl -> Refl
fromDescNodeToCo (R.CoNth _ x1) = case fromDescNodeToCo x1 of Refl -> Refl
fromDescNodeToCo (R.CoCall x0 x1) = case fromDescNodeToE x0 of Refl -> case fromDescNodeToCos x1 of Refl -> Refl
fromDescNodeToCo (R.CoFunExt _ f g p) = case fromDescNodeToTy f of Refl -> case fromDescNodeToTy g of Refl -> case fromDescNodeToE p of Refl -> Refl
fromDescNodeToCo (R.CoCase x0 x1 x2 x3) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToCo x1 of Refl -> case fromDescNodeToCo x2 of Refl -> case fromDescNodeToCos x3 of Refl -> Refl
fromDescNodeToCo (R.CoCaseR x0 x1 x2 x3 x4 x5 x6) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToCo x1 of Refl -> case fromDescNodeToCo x2 of Refl -> case fromDescNodeToCo x3 of Refl -> case fromDescNodeToCo x4 of Refl -> case fromDescNodeToCo x5 of Refl -> case fromDescNodeToCos x6 of Refl -> Refl
fromDescNodeToCo (R.CoFieldR _ _ x2 x3 x4 x5) = case fromDescNodeToTys x2 of Refl -> case fromDescNodeToRArgs x3 of Refl -> case fromDescNodeToEs x4 of Refl -> case fromDescNodeToRCo x5 of Refl -> Refl
fromDescNodeToCo (R.CoCoArrL x0) = case fromDescNodeToRCo x0 of Refl -> Refl
fromDescNodeToCo (R.CoCoArrR x0) = case fromDescNodeToRCo x0 of Refl -> Refl
fromDescNodeToCo (R.CoKindDom x0) = case fromDescNodeToKCo x0 of Refl -> Refl
fromDescNodeToCo (R.CoMultMul x0 x1) = case fromDescNodeToCo x0 of Refl -> case fromDescNodeToCo x1 of Refl -> Refl
fromDescNodeToCo (R.CoSelMult x0) = case fromDescNodeToCo x0 of Refl -> Refl
fromDescNodeToCo (R.CoSelMultR x0) = case fromDescNodeToRCo x0 of Refl -> Refl
fromDescNodeToCo (R.CoSizeUp x0) = case fromDescNodeToCo x0 of Refl -> Refl
fromDescNodeToCo (R.CoSizeUpDom x0) = case fromDescNodeToCo x0 of Refl -> Refl
fromDescNodeToCo (R.CoSizeMax x0 x1) = case fromDescNodeToCo x0 of Refl -> case fromDescNodeToCo x1 of Refl -> Refl
fromDescNodeToCo (R.CoSizeFin x0) = case fromDescNodeToCo x0 of Refl -> Refl
fromDescNodeToCo (R.CoSizeFinDom x0) = case fromDescNodeToCo x0 of Refl -> Refl
fromDescNodeToCo (R.CoSizeLt _ x0 x1) = case fromDescNodeToCo x0 of Refl -> case fromDescNodeToCo x1 of Refl -> Refl
fromDescNodeToCo (R.CoSizeLe _ x0 x1) = case fromDescNodeToCo x0 of Refl -> case fromDescNodeToCo x1 of Refl -> Refl
fromDescNodeToCo (R.CoSizeOrdL x0) = case fromDescNodeToCo x0 of Refl -> Refl
fromDescNodeToCo (R.CoSizeOrdR x0) = case fromDescNodeToCo x0 of Refl -> Refl
fromDescNodeToCo (R.CoSizeSub x0 x1) = case fromDescNodeToCo x0 of Refl -> case fromDescNodeToCo x1 of Refl -> Refl
fromDescNodeToCo (R.CoSizeSubL x0) = case fromDescNodeToCo x0 of Refl -> Refl
fromDescNodeToCo (R.CoSizeSubR x0) = case fromDescNodeToCo x0 of Refl -> Refl
fromDescNodeToCo (R.CoDelayed _ x0 x1) = case fromDescNodeToCo x0 of Refl -> case fromDescNodeToCo x1 of Refl -> Refl
fromDescNodeToCo (R.CoDelayedSize x0) = case fromDescNodeToRCo x0 of Refl -> Refl
fromDescNodeToCo (R.CoDelayedFn x0) = case fromDescNodeToRCo x0 of Refl -> Refl
fromDescNodeToCo (R.CoSizeArr x0 x1) = case fromDescNodeToCo x0 of Refl -> case fromDescNodeToCo x1 of Refl -> Refl
fromDescNodeToCo (R.CoSizeArrDom x0) = case fromDescNodeToRCo x0 of Refl -> Refl
fromDescNodeToCo (R.CoSizeArrCod x0) = case fromDescNodeToCo x0 of Refl -> Refl
fromDescNodeToCo (R.CoArr _ x0 x1 x2 x3) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToCo x1 of Refl -> case fromDescNodeToCo x2 of Refl -> case fromDescNodeToCo x3 of Refl -> Refl
fromDescNodeToCo (R.CoAll _ x0 x1 x2) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToK x1 of Refl -> case fromDescNodeToCo x2 of Refl -> Refl
fromDescNodeToCo (R.CoAllD _ x0 x1 x2) = case fromDescNodeToCo x0 of Refl -> case fromDescNodeToKCo x1 of Refl -> case fromDescNodeToCo x2 of Refl -> Refl
fromDescNodeToCo (R.CoExists _ x1) = case fromDescNodeToCo x1 of Refl -> Refl
fromDescNodeToCo (R.CoPi _ _ _ x2 x3 x4) = case fromDescNodeToTy x2 of Refl -> case fromDescNodeToTy x3 of Refl -> case fromDescNodeToCo x4 of Refl -> Refl
fromDescNodeToCo (R.CoPiD _ _ _ x2 x3 x4) = case fromDescNodeToCo x2 of Refl -> case fromDescNodeToCo x3 of Refl -> case fromDescNodeToCo x4 of Refl -> Refl
fromDescNodeToCo (R.CoCoArr x0 x1 x2) = case fromDescNodeToCo x0 of Refl -> case fromDescNodeToCo x1 of Refl -> case fromDescNodeToCo x2 of Refl -> Refl
fromDescNodeToCo (R.CoPiDom x0) = case fromDescNodeToCo x0 of Refl -> Refl
fromDescNodeToCo (R.CoDom x0) = case fromDescNodeToCo x0 of Refl -> Refl
fromDescNodeToCo (R.CoCod x0) = case fromDescNodeToCo x0 of Refl -> Refl
fromDescNodeToCo (R.CoInst x0 x1) = case fromDescNodeToCo x0 of Refl -> case fromDescNodeToCo x1 of Refl -> Refl
fromDescNodeToCo (R.CoInstR x0 x1) = case fromDescNodeToCo x0 of Refl -> case fromDescNodeToCo x1 of Refl -> Refl
fromDescNodeToCo (R.CoCoInst x0 x1 x2) = case fromDescNodeToCo x0 of Refl -> case fromDescNodeToCo x1 of Refl -> case fromDescNodeToCo x2 of Refl -> Refl
fromDescNodeToCo (R.CoGRefl x0 x1) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToCo x1 of Refl -> Refl
fromDescNodeToCo (R.CoGReflFun x0 x1) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToKCo x1 of Refl -> Refl
fromDescNodeToCo (R.CoLam _ x0 x1 x2) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToCo x1 of Refl -> case fromDescNodeToCo x2 of Refl -> Refl
fromDescNodeToCo (R.CoLamR _ _ _ x2 x3 x4) = case fromDescNodeToTy x2 of Refl -> case fromDescNodeToCo x3 of Refl -> case fromDescNodeToCo x4 of Refl -> Refl
fromDescNodeToCo (R.CoTLam _ x0 x1) = case fromDescNodeToKCo x0 of Refl -> case fromDescNodeToCo x1 of Refl -> Refl
fromDescNodeToCo (R.CoCoLam x0 x1 x2) = case fromDescNodeToCo x0 of Refl -> case fromDescNodeToCo x1 of Refl -> case fromDescNodeToCo x2 of Refl -> Refl
fromDescNodeToCo (R.CoFix x0 x1) = case fromDescNodeToCo x0 of Refl -> case fromDescNodeToCo x1 of Refl -> Refl
fromDescNodeToCo (R.CoLet x0 x1 x2 x3) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToCo x1 of Refl -> case fromDescNodeToCo x2 of Refl -> case fromDescNodeToCo x3 of Refl -> Refl
fromDescNodeToCo (R.CoAbsurd x0 x1 x2) = case fromDescNodeToCo x0 of Refl -> case fromDescNodeToCo x1 of Refl -> case fromDescNodeToCo x2 of Refl -> Refl

-- | 'fromDescNode' inverts 'toDescKCo'.
fromDescNodeToKCo :: foreach (raw :: R.KCo) -> fromDescNode (toDescKCo raw) :~: NKCo raw
fromDescNodeToKCo (R.KCoRefl x0) = case fromDescNodeToK x0 of Refl -> Refl
fromDescNodeToKCo (R.KCoSym x0) = case fromDescNodeToKCo x0 of Refl -> Refl
fromDescNodeToKCo (R.KCoTrans x0 x1) = case fromDescNodeToKCo x0 of Refl -> case fromDescNodeToKCo x1 of Refl -> Refl
fromDescNodeToKCo (R.KCoTy x0) = case fromDescNodeToCo x0 of Refl -> Refl
fromDescNodeToKCo (R.KCoFunK x0 x1 x2) = case fromDescNodeToCo x0 of Refl -> case fromDescNodeToKCo x1 of Refl -> case fromDescNodeToKCo x2 of Refl -> Refl
fromDescNodeToKCo (R.KCoCoFun x0 x1 x2) = case fromDescNodeToCo x0 of Refl -> case fromDescNodeToCo x1 of Refl -> case fromDescNodeToKCo x2 of Refl -> Refl
fromDescNodeToKCo (R.KCoAllDom x0) = case fromDescNodeToRCo x0 of Refl -> Refl

-- | 'fromDescNode' inverts 'toDescRCo'.
fromDescNodeToRCo :: foreach (raw :: R.RCo) -> fromDescNode (toDescRCo raw) :~: NRCo raw
fromDescNodeToRCo (R.RCoVar _) = Refl
fromDescNodeToRCo (R.RCoRefl x0) = case fromDescNodeToTy x0 of Refl -> Refl
fromDescNodeToRCo (R.RCoReplay x0 x1 x2 x3) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToTy x1 of Refl -> case fromDescNodeToE x2 of Refl -> case fromDescNodeToE x3 of Refl -> Refl
fromDescNodeToRCo (R.RCoPackPush x0 x1 x2 x3) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToTy x1 of Refl -> case fromDescNodeToE x2 of Refl -> case fromDescNodeToRCo x3 of Refl -> Refl
fromDescNodeToRCo (R.RCoSym x0) = case fromDescNodeToRCo x0 of Refl -> Refl
fromDescNodeToRCo (R.RCoTrans x0 x1) = case fromDescNodeToRCo x0 of Refl -> case fromDescNodeToRCo x1 of Refl -> Refl
fromDescNodeToRCo (R.RCoSub x0) = case fromDescNodeToCo x0 of Refl -> Refl
fromDescNodeToRCo (R.RCoNew _ x1) = case fromDescNodeToTys x1 of Refl -> Refl
fromDescNodeToRCo (R.RCoArr _ x0 x1 x2 x3) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToCo x1 of Refl -> case fromDescNodeToRCo x2 of Refl -> case fromDescNodeToRCo x3 of Refl -> Refl
fromDescNodeToRCo (R.RCoAll _ x0 x1 x2) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToK x1 of Refl -> case fromDescNodeToRCo x2 of Refl -> Refl
fromDescNodeToRCo (R.RCoAllD _ x0 x1 x2) = case fromDescNodeToCo x0 of Refl -> case fromDescNodeToKCo x1 of Refl -> case fromDescNodeToRCo x2 of Refl -> Refl
fromDescNodeToRCo (R.RCoExists _ x1) = case fromDescNodeToRCo x1 of Refl -> Refl
fromDescNodeToRCo (R.RCoPi _ _ _ x2 x3 x4) = case fromDescNodeToTy x2 of Refl -> case fromDescNodeToTy x3 of Refl -> case fromDescNodeToRCo x4 of Refl -> Refl
fromDescNodeToRCo (R.RCoPiD _ _ _ x2 x3 x4) = case fromDescNodeToCo x2 of Refl -> case fromDescNodeToCo x3 of Refl -> case fromDescNodeToRCo x4 of Refl -> Refl
fromDescNodeToRCo (R.RCoCon _ x1) = case fromDescNodeToRArgs x1 of Refl -> Refl
fromDescNodeToRCo (R.RCoApp x0 x1) = case fromDescNodeToRCo x0 of Refl -> case fromDescNodeToCo x1 of Refl -> Refl
fromDescNodeToRCo (R.RCoDom x0) = case fromDescNodeToRCo x0 of Refl -> Refl
fromDescNodeToRCo (R.RCoSoloField x0) = case fromDescNodeToRCo x0 of Refl -> Refl
fromDescNodeToRCo (R.RCoCod x0) = case fromDescNodeToRCo x0 of Refl -> Refl
fromDescNodeToRCo (R.RCoInst x0 x1) = case fromDescNodeToRCo x0 of Refl -> case fromDescNodeToTy x1 of Refl -> Refl
fromDescNodeToRCo (R.RCoInstK x0 x1) = case fromDescNodeToRCo x0 of Refl -> case fromDescNodeToTy x1 of Refl -> Refl
fromDescNodeToRCo (R.RCoInstArr x0 x1) = case fromDescNodeToRCo x0 of Refl -> case fromDescNodeToTy x1 of Refl -> Refl
fromDescNodeToRCo (R.RCoFunDom x0) = case fromDescNodeToRCo x0 of Refl -> Refl
fromDescNodeToRCo (R.RCoFunInst x0 x1) = case fromDescNodeToRCo x0 of Refl -> case fromDescNodeToE x1 of Refl -> Refl
fromDescNodeToRCo (R.RCoPiDom x0) = case fromDescNodeToRCo x0 of Refl -> Refl
fromDescNodeToRCo (R.RCoInstR x0 x1) = case fromDescNodeToRCo x0 of Refl -> case fromDescNodeToE x1 of Refl -> Refl
fromDescNodeToRCo (R.RCoCoInst x0 x1) = case fromDescNodeToRCo x0 of Refl -> case fromDescNodeToCo x1 of Refl -> Refl
fromDescNodeToRCo (R.RCoRCoArrL x0) = case fromDescNodeToRCo x0 of Refl -> Refl
fromDescNodeToRCo (R.RCoRCoArrR x0) = case fromDescNodeToRCo x0 of Refl -> Refl
fromDescNodeToRCo (R.RCoRCoInst x0 x1) = case fromDescNodeToRCo x0 of Refl -> case fromDescNodeToRCo x1 of Refl -> Refl
fromDescNodeToRCo (R.RCoField _ _ x2 x3 x4 x5) = case fromDescNodeToTys x2 of Refl -> case fromDescNodeToRArgs x3 of Refl -> case fromDescNodeToEs x4 of Refl -> case fromDescNodeToRCo x5 of Refl -> Refl
fromDescNodeToRCo (R.RCoSizeArr x0 x1) = case fromDescNodeToCo x0 of Refl -> case fromDescNodeToRCo x1 of Refl -> Refl
fromDescNodeToRCo (R.RCoSizeArrCod x0) = case fromDescNodeToRCo x0 of Refl -> Refl

-- | 'fromDescNode' inverts 'toDescRArg'.
fromDescNodeToRArg :: foreach (raw :: R.RArg) -> fromDescNode (toDescRArg raw) :~: NRArg raw
fromDescNodeToRArg (R.RANom x0) = case fromDescNodeToCo x0 of Refl -> Refl
fromDescNodeToRArg (R.RARep x0) = case fromDescNodeToRCo x0 of Refl -> Refl
fromDescNodeToRArg (R.RAPhant x0 x1) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToTy x1 of Refl -> Refl
fromDescNodeToRArg (R.RASizeOrd x0) = case fromDescNodeToSizeOrd x0 of Refl -> Refl
fromDescNodeToRArg (R.RASizeSub x0) = case fromDescNodeToSizeSub x0 of Refl -> Refl

-- | 'fromDescNode' inverts 'toDescSubMultCo'.
fromDescNodeToSubMultCo :: foreach (raw :: R.SubMultCo) -> fromDescNode (toDescSubMultCo raw) :~: NSubMultCo raw
fromDescNodeToSubMultCo (R.SMCoRefl x0) = case fromDescNodeToTy x0 of Refl -> Refl
fromDescNodeToSubMultCo (R.SMCoOne _ x0 x1 x2 x3) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToTy x1 of Refl -> case fromDescNodeToTy x2 of Refl -> case fromDescNodeToTy x3 of Refl -> Refl
fromDescNodeToSubMultCo (R.SMCoArr _ x0 x1 x2 x3) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToTy x1 of Refl -> case fromDescNodeToSubMultCo x2 of Refl -> case fromDescNodeToSubMultCo x3 of Refl -> Refl
fromDescNodeToSubMultCo (R.SMCoAll _ x0 x1 x2) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToK x1 of Refl -> case fromDescNodeToSubMultCo x2 of Refl -> Refl
fromDescNodeToSubMultCo (R.SMCoPi _ _ x1 x2 x3) = case fromDescNodeToTy x1 of Refl -> case fromDescNodeToTy x2 of Refl -> case fromDescNodeToSubMultCo x3 of Refl -> Refl
fromDescNodeToSubMultCo (R.SMCoTrans x0 x1) = case fromDescNodeToSubMultCo x0 of Refl -> case fromDescNodeToSubMultCo x1 of Refl -> Refl

-- | 'fromDescNode' inverts 'toDescSizeOrd'.
fromDescNodeToSizeOrd :: foreach (raw :: R.SizeOrdEv) -> fromDescNode (toDescSizeOrd raw) :~: NSizeOrd raw
fromDescNodeToSizeOrd (R.SOrdVar _) = Refl
fromDescNodeToSizeOrd (R.SOrdCast x0 x1 x2) = case fromDescNodeToSizeOrd x0 of Refl -> case fromDescNodeToCo x1 of Refl -> case fromDescNodeToCo x2 of Refl -> Refl
fromDescNodeToSizeOrd (R.SOrdReflLe _ x0) = case fromDescNodeToTy x0 of Refl -> Refl
fromDescNodeToSizeOrd (R.SOrdZeroLe x0) = case fromDescNodeToTy x0 of Refl -> Refl
fromDescNodeToSizeOrd (R.SOrdUpLt x0) = case fromDescNodeToTy x0 of Refl -> Refl
fromDescNodeToSizeOrd (R.SOrdTransLe _ x0 x1) = case fromDescNodeToSizeOrd x0 of Refl -> case fromDescNodeToSizeOrd x1 of Refl -> Refl
fromDescNodeToSizeOrd (R.SOrdTransLt _ x0 x1) = case fromDescNodeToSizeOrd x0 of Refl -> case fromDescNodeToSizeOrd x1 of Refl -> Refl
fromDescNodeToSizeOrd (R.SOrdTransLtLe _ x0 x1) = case fromDescNodeToSizeOrd x0 of Refl -> case fromDescNodeToSizeOrd x1 of Refl -> Refl
fromDescNodeToSizeOrd (R.SOrdTransLeLt _ x0 x1) = case fromDescNodeToSizeOrd x0 of Refl -> case fromDescNodeToSizeOrd x1 of Refl -> Refl
fromDescNodeToSizeOrd (R.SOrdLtToLe x0) = case fromDescNodeToSizeOrd x0 of Refl -> Refl
fromDescNodeToSizeOrd (R.SOrdUpMonoLe x0) = case fromDescNodeToSizeOrd x0 of Refl -> Refl
fromDescNodeToSizeOrd (R.SOrdUpMonoLt x0) = case fromDescNodeToSizeOrd x0 of Refl -> Refl
fromDescNodeToSizeOrd (R.SOrdLtUp x0) = case fromDescNodeToSizeOrd x0 of Refl -> Refl
fromDescNodeToSizeOrd (R.SOrdUpLe x0) = case fromDescNodeToSizeOrd x0 of Refl -> Refl
fromDescNodeToSizeOrd (R.SOrdMaxL x0 x1) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToTy x1 of Refl -> Refl
fromDescNodeToSizeOrd (R.SOrdMaxR x0 x1) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToTy x1 of Refl -> Refl
fromDescNodeToSizeOrd (R.SOrdMaxLubLe x0 x1) = case fromDescNodeToSizeOrd x0 of Refl -> case fromDescNodeToSizeOrd x1 of Refl -> Refl
fromDescNodeToSizeOrd (R.SOrdMaxLubLt _ x0 x1) = case fromDescNodeToSizeOrd x0 of Refl -> case fromDescNodeToSizeOrd x1 of Refl -> Refl
fromDescNodeToSizeOrd (R.SOrdFinInf x0) = case fromDescNodeToTy x0 of Refl -> Refl
fromDescNodeToSizeOrd (R.SOrdLeInf x0) = case fromDescNodeToTy x0 of Refl -> Refl
fromDescNodeToSizeOrd (R.SOrdExtZeroLe x0) = case fromDescNodeToTy x0 of Refl -> Refl
fromDescNodeToSizeOrd (R.SOrdFinMonoLe x0) = case fromDescNodeToSizeOrd x0 of Refl -> Refl
fromDescNodeToSizeOrd (R.SOrdFinUnpackLe x0) = case fromDescNodeToSizeOrd x0 of Refl -> Refl
fromDescNodeToSizeOrd (R.SOrdFinLt x0) = case fromDescNodeToSizeOrd x0 of Refl -> Refl
fromDescNodeToSizeOrd (R.SOrdFinUnpackLt x0) = case fromDescNodeToSizeOrd x0 of Refl -> Refl
fromDescNodeToSizeOrd (R.SOrdExtLtToLe x0) = case fromDescNodeToSizeOrd x0 of Refl -> Refl
fromDescNodeToSizeOrd (R.SOrdExtUpLe x0) = case fromDescNodeToSizeOrd x0 of Refl -> Refl
fromDescNodeToSizeOrd (R.SOrdExtLtToUpLe x0) = case fromDescNodeToSizeOrd x0 of Refl -> Refl
fromDescNodeToSizeOrd (R.SOrdExtMaxLubLe x0 x1) = case fromDescNodeToSizeOrd x0 of Refl -> case fromDescNodeToSizeOrd x1 of Refl -> Refl

-- | 'fromDescNode' inverts 'toDescSizeSub'.
fromDescNodeToSizeSub :: foreach (raw :: R.SizeSubEv) -> fromDescNode (toDescSizeSub raw) :~: NSizeSub raw
fromDescNodeToSizeSub (R.SSubVar _) = Refl
fromDescNodeToSizeSub (R.SubCast x0 x1) = case fromDescNodeToSizeSub x0 of Refl -> case fromDescNodeToCo x1 of Refl -> Refl
fromDescNodeToSizeSub (R.SubRefl x0) = case fromDescNodeToTy x0 of Refl -> Refl
fromDescNodeToSizeSub (R.SubTrans x0 x1) = case fromDescNodeToSizeSub x0 of Refl -> case fromDescNodeToSizeSub x1 of Refl -> Refl
fromDescNodeToSizeSub (R.SubFun _ x0 x1 x2 x3) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToTy x1 of Refl -> case fromDescNodeToSizeSub x2 of Refl -> case fromDescNodeToSizeSub x3 of Refl -> Refl
fromDescNodeToSizeSub (R.SubDelay _ x0 x1 x2 x3 x4 x5) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToTy x1 of Refl -> case fromDescNodeToTy x2 of Refl -> case fromDescNodeToTy x3 of Refl -> case fromDescNodeToSizeOrd x4 of Refl -> case fromDescNodeToSizeSub x5 of Refl -> Refl

-- | 'fromDescNode' inverts 'toDescE'.
fromDescNodeToE :: foreach (raw :: R.Expr) -> fromDescNode (toDescE raw) :~: NE raw
fromDescNodeToE (R.EVar _) = Refl
fromDescNodeToE (R.EMatch _) = Refl
fromDescNodeToE R.EMultOne = Refl
fromDescNodeToE R.EMultMany = Refl
fromDescNodeToE (R.EMultMul x0 x1) = case fromDescNodeToE x0 of Refl -> case fromDescNodeToE x1 of Refl -> Refl
fromDescNodeToE R.ESize0 = Refl
fromDescNodeToE (R.ESizeUp x0) = case fromDescNodeToE x0 of Refl -> Refl
fromDescNodeToE (R.ESizeMax x0 x1) = case fromDescNodeToE x0 of Refl -> case fromDescNodeToE x1 of Refl -> Refl
fromDescNodeToE (R.ESizeFin x0) = case fromDescNodeToE x0 of Refl -> Refl
fromDescNodeToE R.ESizeInfty = Refl
fromDescNodeToE (R.ELam _ x0 x1 x2) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToTy x1 of Refl -> case fromDescNodeToE x2 of Refl -> Refl
fromDescNodeToE (R.ELamR _ _ x1 x2 x3) = case fromDescNodeToTy x1 of Refl -> case fromDescNodeToTy x2 of Refl -> case fromDescNodeToE x3 of Refl -> Refl
fromDescNodeToE (R.EIntAdd _ a b) = case fromDescNodeToE a of Refl -> case fromDescNodeToE b of Refl -> Refl
fromDescNodeToE (R.ESolo e) = case fromDescNodeToE e of Refl -> Refl
fromDescNodeToE (R.ECaseSolo e arm) = case fromDescNodeToE e of Refl -> case fromDescNodeToE arm of Refl -> Refl
fromDescNodeToE (R.EApp x0 x1) = case fromDescNodeToE x0 of Refl -> case fromDescNodeToE x1 of Refl -> Refl
fromDescNodeToE (R.ETLam _ x0 x1) = case fromDescNodeToK x0 of Refl -> case fromDescNodeToE x1 of Refl -> Refl
fromDescNodeToE (R.ETApp x0 x1) = case fromDescNodeToE x0 of Refl -> case fromDescNodeToTy x1 of Refl -> Refl
fromDescNodeToE (R.ECoLam x0 x1 x2) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToTy x1 of Refl -> case fromDescNodeToE x2 of Refl -> Refl
fromDescNodeToE (R.ECoLamR x0 x1 x2) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToTy x1 of Refl -> case fromDescNodeToE x2 of Refl -> Refl
fromDescNodeToE (R.EPack x0 x1 x2) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToTy x1 of Refl -> case fromDescNodeToE x2 of Refl -> Refl
fromDescNodeToE (R.EUnpack x0 x1 x2 x3 x4) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToTy x1 of Refl -> case fromDescNodeToE x2 of Refl -> case fromDescNodeToTy x3 of Refl -> case fromDescNodeToE x4 of Refl -> Refl
fromDescNodeToE (R.EObservedCase x0 x1 x2 x3 x4) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToE x1 of Refl -> case fromDescNodeToE x2 of Refl -> case fromDescNodeToTy x3 of Refl -> case fromDescNodeToEs x4 of Refl -> Refl
fromDescNodeToE (R.EObservedField x0 x1 x2) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToE x1 of Refl -> case fromDescNodeToE x2 of Refl -> Refl
fromDescNodeToE (R.EPrivateField x0 x1 x2) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToE x1 of Refl -> case fromDescNodeToE x2 of Refl -> Refl
fromDescNodeToE (R.EUnpackNested x0 x1 x2 x3) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToE x1 of Refl -> case fromDescNodeToTy x2 of Refl -> case fromDescNodeToEs x3 of Refl -> Refl
fromDescNodeToE (R.EUnpackCase x0 x1 x2 x3) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToE x1 of Refl -> case fromDescNodeToTy x2 of Refl -> case fromDescNodeToEs x3 of Refl -> Refl
fromDescNodeToE (R.EUnpackPack x0 x1 x2 x3 x4) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToTy x1 of Refl -> case fromDescNodeToTy x2 of Refl -> case fromDescNodeToE x3 of Refl -> case fromDescNodeToE x4 of Refl -> Refl
fromDescNodeToE (R.ECoApp x0 x1) = case fromDescNodeToE x0 of Refl -> case fromDescNodeToCo x1 of Refl -> Refl
fromDescNodeToE (R.ECoAppR x0 x1) = case fromDescNodeToE x0 of Refl -> case fromDescNodeToRCo x1 of Refl -> Refl
fromDescNodeToE (R.ECast x0 x1) = case fromDescNodeToE x0 of Refl -> case fromDescNodeToCo x1 of Refl -> Refl
fromDescNodeToE (R.ECastR x0 x1) = case fromDescNodeToE x0 of Refl -> case fromDescNodeToRCo x1 of Refl -> Refl
fromDescNodeToE (R.ESubMult x0 x1) = case fromDescNodeToE x0 of Refl -> case fromDescNodeToSubMultCo x1 of Refl -> Refl
fromDescNodeToE (R.ESizeOrdLam x0 x1) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToE x1 of Refl -> Refl
fromDescNodeToE (R.ESizeSubLam x0 x1 x2) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToTy x1 of Refl -> case fromDescNodeToE x2 of Refl -> Refl
fromDescNodeToE (R.ESizeOrdApp x0 x1) = case fromDescNodeToE x0 of Refl -> case fromDescNodeToSizeOrd x1 of Refl -> Refl
fromDescNodeToE (R.ESizeSubApp x0 x1) = case fromDescNodeToE x0 of Refl -> case fromDescNodeToSizeSub x1 of Refl -> Refl
fromDescNodeToE (R.EDelay _ x0 x1 x2) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToTy x1 of Refl -> case fromDescNodeToE x2 of Refl -> Refl
fromDescNodeToE (R.EForce x0 x1 x2) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToSizeOrd x1 of Refl -> case fromDescNodeToE x2 of Refl -> Refl
fromDescNodeToE (R.ECoerceSize x0 x1) = case fromDescNodeToE x0 of Refl -> case fromDescNodeToSizeSub x1 of Refl -> Refl
fromDescNodeToE (R.ECon _ _ x2 _ x4 x5 x6) = case fromDescNodeToTys x2 of Refl -> case fromDescNodeToTys x4 of Refl -> case fromDescNodeToRArgs x5 of Refl -> case fromDescNodeToEs x6 of Refl -> Refl
fromDescNodeToE (R.ECaseLit x0 x1 _ x3 x4) = case fromDescNodeToE x0 of Refl -> case fromDescNodeToTy x1 of Refl -> case fromDescNodeToEs x3 of Refl -> case fromDescNodeToE x4 of Refl -> Refl
fromDescNodeToE (R.ECase x0 x1 x2 x3) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToE x1 of Refl -> case fromDescNodeToTy x2 of Refl -> case fromDescNodeToEs x3 of Refl -> Refl
fromDescNodeToE (R.ECaseMatch x0 x1 x2 x3) = case fromDescNodeToE x0 of Refl -> case fromDescNodeToTy x1 of Refl -> case fromDescNodeToE x2 of Refl -> case fromDescNodeToE x3 of Refl -> Refl
fromDescNodeToE (R.ECaseR x0 x1 x2 x3 x4 x5) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToTy x1 of Refl -> case fromDescNodeToE x2 of Refl -> case fromDescNodeToCo x3 of Refl -> case fromDescNodeToTy x4 of Refl -> case fromDescNodeToEs x5 of Refl -> Refl
fromDescNodeToE (R.ELet x0 x1 x2 x3) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToTy x1 of Refl -> case fromDescNodeToE x2 of Refl -> case fromDescNodeToE x3 of Refl -> Refl
fromDescNodeToE (R.EFix x0 x1) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToE x1 of Refl -> Refl
fromDescNodeToE (R.ELit _) = Refl
fromDescNodeToE (R.ETy x0) = case fromDescNodeToTy x0 of Refl -> Refl
fromDescNodeToE (R.EAbsurd x0 x1) = case fromDescNodeToTy x0 of Refl -> case fromDescNodeToCo x1 of Refl -> Refl

-- | 'rawProjTys . fromDescTms4' inverts 'toDescTys'.
fromDescNodeToTys :: foreach (raw :: List R.Ty) -> rawProjTys (fromDescTms4 (toDescTys raw)) :~: raw
fromDescNodeToTys [] = Refl
fromDescNodeToTys (x : xs) = case fromDescNodeToTy x of Refl -> case fromDescNodeToTys xs of Refl -> Refl

-- | 'rawProjCos . fromDescTms4' inverts 'toDescCos'.
fromDescNodeToCos :: foreach (raw :: List R.Co) -> rawProjCos (fromDescTms4 (toDescCos raw)) :~: raw
fromDescNodeToCos [] = Refl
fromDescNodeToCos (x : xs) = case fromDescNodeToCo x of Refl -> case fromDescNodeToCos xs of Refl -> Refl

-- | 'rawProjRArgs . fromDescTms4' inverts 'toDescRArgs'.
fromDescNodeToRArgs :: foreach (raw :: List R.RArg) -> rawProjRArgs (fromDescTms4 (toDescRArgs raw)) :~: raw
fromDescNodeToRArgs [] = Refl
fromDescNodeToRArgs (x : xs) = case fromDescNodeToRArg x of Refl -> case fromDescNodeToRArgs xs of Refl -> Refl

-- | 'rawProjEs . fromDescTms4' inverts 'toDescEs'.
fromDescNodeToEs :: foreach (raw :: List R.Expr) -> rawProjEs (fromDescTms4 (toDescEs raw)) :~: raw
fromDescNodeToEs [] = Refl
fromDescNodeToEs (x : xs) = case fromDescNodeToE x of Refl -> case fromDescNodeToEs xs of Refl -> Refl

-- | Transport a generic finite image into 'ImageK'.
liftImageK :: forall {d :: Nat} {n :: Nat}. foreach (raw :: R.Kind) -> SImage4 (Bounds d n) (toDescK raw) -> ImageK (Bounds d n) raw
liftImageK raw (SImage4 st eq) =
    case forgetFromSDescK st of
        Refl -> case eq of
            Refl -> case fromDescNodeToK raw of
                Refl -> ImageK (Is (fromSDescK st)) Refl

-- | Transport a generic finite image into 'ImageTy'.
liftImageTy :: forall {d :: Nat} {n :: Nat}. foreach (raw :: R.Ty) -> SImage4 (Bounds d n) (toDescTy raw) -> ImageTy (Bounds d n) raw
liftImageTy raw (SImage4 st eq) =
    case forgetFromSDescTy st of
        Refl -> case eq of
            Refl -> case fromDescNodeToTy raw of
                Refl -> ImageTy (Is (fromSDescTy st)) Refl

-- | Transport a generic finite image into 'ImageCo'.
liftImageCo :: forall {d :: Nat} {n :: Nat}. foreach (raw :: R.Co) -> SImage4 (Bounds d n) (toDescCo raw) -> ImageCo (Bounds d n) raw
liftImageCo raw (SImage4 st eq) =
    case forgetFromSDescCo st of
        Refl -> case eq of
            Refl -> case fromDescNodeToCo raw of
                Refl -> ImageCo (Is (fromSDescCo st)) Refl

-- | Transport a generic finite image into 'ImageKCo'.
liftImageKCo :: forall {d :: Nat} {n :: Nat}. foreach (raw :: R.KCo) -> SImage4 (Bounds d n) (toDescKCo raw) -> ImageKCo (Bounds d n) raw
liftImageKCo raw (SImage4 st eq) =
    case forgetFromSDescKCo st of
        Refl -> case eq of
            Refl -> case fromDescNodeToKCo raw of
                Refl -> ImageKCo (Is (fromSDescKCo st)) Refl

-- | Transport a generic finite image into 'ImageRCo'.
liftImageRCo :: forall {d :: Nat} {n :: Nat}. foreach (raw :: R.RCo) -> SImage4 (Bounds d n) (toDescRCo raw) -> ImageRCo (Bounds d n) raw
liftImageRCo raw (SImage4 st eq) =
    case forgetFromSDescRCo st of
        Refl -> case eq of
            Refl -> case fromDescNodeToRCo raw of
                Refl -> ImageRCo (Is (fromSDescRCo st)) Refl

-- | Transport a generic finite image into 'ImageRArg'.
liftImageRArg :: forall {d :: Nat} {n :: Nat}. foreach (raw :: R.RArg) -> SImage4 (Bounds d n) (toDescRArg raw) -> ImageRArg (Bounds d n) raw
liftImageRArg raw (SImage4 st eq) =
    case forgetFromSDescRArg st of
        Refl -> case eq of
            Refl -> case fromDescNodeToRArg raw of
                Refl -> ImageRArg (Is (fromSDescRArg st)) Refl

-- | Transport a generic finite image into 'ImageSubMultCo'.
liftImageSubMultCo :: forall {d :: Nat} {n :: Nat}. foreach (raw :: R.SubMultCo) -> SImage4 (Bounds d n) (toDescSubMultCo raw) -> ImageSubMultCo (Bounds d n) raw
liftImageSubMultCo raw (SImage4 st eq) =
    case forgetFromSDescSubMultCo st of
        Refl -> case eq of
            Refl -> case fromDescNodeToSubMultCo raw of
                Refl -> ImageSubMultCo (Is (fromSDescSubMultCo st)) Refl

-- | Transport a generic finite image into 'ImageSizeOrd'.
liftImageSizeOrd :: forall {d :: Nat} {n :: Nat}. foreach (raw :: R.SizeOrdEv) -> SImage4 (Bounds d n) (toDescSizeOrd raw) -> ImageSizeOrd (Bounds d n) raw
liftImageSizeOrd raw (SImage4 st eq) =
    case forgetFromSDescSizeOrd st of
        Refl -> case eq of
            Refl -> case fromDescNodeToSizeOrd raw of
                Refl -> ImageSizeOrd (Is (fromSDescSizeOrd st)) Refl

-- | Transport a generic finite image into 'ImageSizeSub'.
liftImageSizeSub :: forall {d :: Nat} {n :: Nat}. foreach (raw :: R.SizeSubEv) -> SImage4 (Bounds d n) (toDescSizeSub raw) -> ImageSizeSub (Bounds d n) raw
liftImageSizeSub raw (SImage4 st eq) =
    case forgetFromSDescSizeSub st of
        Refl -> case eq of
            Refl -> case fromDescNodeToSizeSub raw of
                Refl -> ImageSizeSub (Is (fromSDescSizeSub st)) Refl

-- | Transport a generic finite image into 'ImageE'.
liftImageE :: forall {d :: Nat} {n :: Nat}. foreach (raw :: R.Expr) -> SImage4 (Bounds d n) (toDescE raw) -> ImageE (Bounds d n) raw
liftImageE raw (SImage4 st eq) =
    case forgetFromSDescE st of
        Refl -> case eq of
            Refl -> case fromDescNodeToE raw of
                Refl -> ImageE (Is (fromSDescE st)) Refl

-- | Transport a generic finite list image into 'ImageTys'.
liftImageTys :: forall {d :: Nat} {n :: Nat}. foreach (raw :: List R.Ty) -> SImages4 (Bounds d n) (toDescTys raw) -> ImageTys (Bounds d n) raw
liftImageTys raw (SImages4 sts eq) =
    case forgetFromSDescTys sts of
        Refl -> case eq of
            Refl -> case fromDescNodeToTys raw of
                Refl -> ImageTys (Is (fromSDescTys sts)) Refl

-- | Transport a generic finite list image into 'ImageCos'.
liftImageCos :: forall {d :: Nat} {n :: Nat}. foreach (raw :: List R.Co) -> SImages4 (Bounds d n) (toDescCos raw) -> ImageCos (Bounds d n) raw
liftImageCos raw (SImages4 sts eq) =
    case forgetFromSDescCos sts of
        Refl -> case eq of
            Refl -> case fromDescNodeToCos raw of
                Refl -> ImageCos (Is (fromSDescCos sts)) Refl

-- | Transport a generic finite list image into 'ImageRArgs'.
liftImageRArgs :: forall {d :: Nat} {n :: Nat}. foreach (raw :: List R.RArg) -> SImages4 (Bounds d n) (toDescRArgs raw) -> ImageRArgs (Bounds d n) raw
liftImageRArgs raw (SImages4 sts eq) =
    case forgetFromSDescRArgs sts of
        Refl -> case eq of
            Refl -> case fromDescNodeToRArgs raw of
                Refl -> ImageRArgs (Is (fromSDescRArgs sts)) Refl

-- | Transport a generic finite list image into 'ImageEs'.
liftImageEs :: forall {d :: Nat} {n :: Nat}. foreach (raw :: List R.Expr) -> SImages4 (Bounds d n) (toDescEs raw) -> ImageEs (Bounds d n) raw
liftImageEs raw (SImages4 sts eq) =
    case forgetFromSDescEs sts of
        Refl -> case eq of
            Refl -> case fromDescNodeToEs raw of
                Refl -> ImageEs (Is (fromSDescEs sts)) Refl

-- | Shift a bounded K.
shiftK :: forall {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> Kind (Bounds d n) -> Kind (Bounds (Succ d) (Succ n))
shiftK c t v = fromSDescK (sshiftTm4 c t (toSDescK v))

-- | Shift a bounded Ty.
shiftTy :: forall {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> Ty (Bounds d n) -> Ty (Bounds (Succ d) (Succ n))
shiftTy c t v = fromSDescTy (sshiftTm4 c t (toSDescTy v))

-- | Shift a bounded Co.
shiftCo :: forall {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> Co (Bounds d n) -> Co (Bounds (Succ d) (Succ n))
shiftCo c t v = fromSDescCo (sshiftTm4 c t (toSDescCo v))

-- | Shift a bounded KCo.
shiftKCo :: forall {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> KCo (Bounds d n) -> KCo (Bounds (Succ d) (Succ n))
shiftKCo c t v = fromSDescKCo (sshiftTm4 c t (toSDescKCo v))

-- | Shift a bounded RCo.
shiftRCo :: forall {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> RCo (Bounds d n) -> RCo (Bounds (Succ d) (Succ n))
shiftRCo c t v = fromSDescRCo (sshiftTm4 c t (toSDescRCo v))

-- | Shift a bounded RArg.
shiftRArg :: forall {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> RArg (Bounds d n) -> RArg (Bounds (Succ d) (Succ n))
shiftRArg c t v = fromSDescRArg (sshiftTm4 c t (toSDescRArg v))

-- | Shift a bounded SubMultCo.
shiftSubMultCo :: forall {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> SubMultCo (Bounds d n) -> SubMultCo (Bounds (Succ d) (Succ n))
shiftSubMultCo c t v = fromSDescSubMultCo (sshiftTm4 c t (toSDescSubMultCo v))

-- | Shift a bounded SizeOrdEv.
shiftSizeOrd :: forall {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> SizeOrdEv (Bounds d n) -> SizeOrdEv (Bounds (Succ d) (Succ n))
shiftSizeOrd c t v = fromSDescSizeOrd (sshiftTm4 c t (toSDescSizeOrd v))

-- | Shift a bounded SizeSubEv.
shiftSizeSub :: forall {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> SizeSubEv (Bounds d n) -> SizeSubEv (Bounds (Succ d) (Succ n))
shiftSizeSub c t v = fromSDescSizeSub (sshiftTm4 c t (toSDescSizeSub v))

-- | Shift a bounded E.
shiftE :: forall {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> Expr (Bounds d n) -> Expr (Bounds (Succ d) (Succ n))
shiftE c t v = fromSDescE (sshiftTm4 c t (toSDescE v))

-- | Shift a bounded Tys.
shiftTys :: forall {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> List (Ty (Bounds d n)) -> List (Ty (Bounds (Succ d) (Succ n)))
shiftTys c t v = fromSDescTys (sshiftTms4 c t (toSDescTys v))

-- | Shift a bounded Cos.
shiftCos :: forall {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> List (Co (Bounds d n)) -> List (Co (Bounds (Succ d) (Succ n)))
shiftCos c t v = fromSDescCos (sshiftTms4 c t (toSDescCos v))

-- | Shift a bounded RArgs.
shiftRArgs :: forall {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> List (RArg (Bounds d n)) -> List (RArg (Bounds (Succ d) (Succ n)))
shiftRArgs c t v = fromSDescRArgs (sshiftTms4 c t (toSDescRArgs v))

-- | Shift a bounded Es.
shiftEs :: forall {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> List (Expr (Bounds d n)) -> List (Expr (Bounds (Succ d) (Succ n)))
shiftEs c t v = fromSDescEs (sshiftTms4 c t (toSDescEs v))
