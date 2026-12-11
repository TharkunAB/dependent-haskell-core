{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Concrete scope-indexed syntax datatypes and their raw projections.

This module owns the finite-scope AST ('Kind', 'Ty', 'Co', 'RCo', 'RArg',
'Expr'), the 'forgetK'..'forgetEs' projections, and the 'ImageK'..'ImageEs'
witnesses. Keeping 'forgetK'..'forgetEs' independent of "DHCore.Dep.Indexed.Desc"
ensures downstream source tables never pull internal descriptor datatypes into
their transitive closure.
-}
module DHCore.Dep.Indexed.Syntax where

import DHCore.Dep.Sig (Is (..))
import qualified DHCore.Dep.Syntax as R
import Data.Fin.Dependent (Fin (..), finToNat (..))
import Data.Kind (Type)
import Data.Nat.Dependent (LE (..), LTNat, Nat (..))
import Data.Nat.Order.Dependent (ltZeroSucc)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Bounds of declaration syntax]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Bounds d n describes one de Bruijn telescope. Type and term variables
range over n entries. Coercion variables range over its local prefix d.
A declaration parameter can be a free type variable. It cannot be a
free coercion variable. A declaration starts at Bounds Zero n. Under a
local binder both bounds increase by one.
-}
data Scope = Bounds Nat Nat

-- | A finite position that erases to the given raw index.
data Position (n :: Nat) (x :: Nat) where
    Position :: foreach (i :: Fin n) -> Position n (finToNat i)

-- | Elaborate one raw de Bruijn index at a specified bound.
position :: foreach (n :: Nat) (x :: Nat) -> Maybe (Position n x)
position Zero _ = Nothing
position (Succ _) Zero = Just (Position FZ)
position (Succ n) (Succ x) = case position n x of
    Just (Position i) -> Just (Position (FS i))
    Nothing -> Nothing

-- | Recover a numerical bound for a client of raw syntax.
finiteBound :: forall n. foreach (i :: Fin n) -> LTNat (finToNat i) n
finiteBound FZ = ltZeroSucc
finiteBound (FS i) = LESucc (finiteBound i)

-- | The scope-indexed form of 'R.Kind'.
type Kind :: Scope -> Type
data Kind s where
    KType :: Kind (Bounds d n)
    KUnboxed :: R.UnliftedRep -> Kind (Bounds d n)
    KTy :: Ty (Bounds d n) -> Kind (Bounds d n)
    KFun :: Ty (Bounds d n) -> Kind (Bounds d n) -> Kind (Bounds (Succ d) (Succ n)) -> Kind (Bounds d n)
    KCoFun :: Ty (Bounds d n) -> Ty (Bounds d n) -> Kind (Bounds (Succ d) (Succ n)) -> Kind (Bounds d n)

-- | The scope-indexed form of 'R.Ty'.
type Ty :: Scope -> Type
data Ty s where
    TVar :: Fin n -> Ty (Bounds d n)
    TMatchability :: Ty (Bounds d n)
    TMultiplicity :: Ty (Bounds d n)
    TMultOne :: Ty (Bounds d n)
    TMultMany :: Ty (Bounds d n)
    TMultMul :: Ty (Bounds d n) -> Ty (Bounds d n) -> Ty (Bounds d n)
    TSize :: Ty (Bounds d n)
    TExtSize :: Ty (Bounds d n)
    TSize0 :: Ty (Bounds d n)
    TSizeUp :: Ty (Bounds d n) -> Ty (Bounds d n)
    TSolo :: Ty (Bounds d n) -> Ty (Bounds d n)
    TSizeMax :: Ty (Bounds d n) -> Ty (Bounds d n) -> Ty (Bounds d n)
    TSizeFin :: Ty (Bounds d n) -> Ty (Bounds d n)
    TSizeInfty :: Ty (Bounds d n)
    TSizeLt :: R.SizeSort -> Ty (Bounds d n) -> Ty (Bounds d n) -> Ty (Bounds d n)
    TSizeLe :: R.SizeSort -> Ty (Bounds d n) -> Ty (Bounds d n) -> Ty (Bounds d n)
    TSizeSub :: Ty (Bounds d n) -> Ty (Bounds d n) -> Ty (Bounds d n)
    TDelayed :: R.SizeSort -> Ty (Bounds d n) -> Ty (Bounds d n) -> Ty (Bounds d n)
    TSizeArr :: Ty (Bounds d n) -> Ty (Bounds d n) -> Ty (Bounds d n)
    THidden :: Expr (Bounds d n) -> Ty (Bounds d n)
    TArr :: R.TermMode -> Ty (Bounds d n) -> Ty (Bounds d n) -> Ty (Bounds d n) -> Ty (Bounds d n) -> Ty (Bounds d n)
    TAll :: R.TermMode -> Ty (Bounds d n) -> Kind (Bounds d n) -> Ty (Bounds (Succ d) (Succ n)) -> Ty (Bounds d n)
    TExists :: R.ExistsFlag -> Kind (Bounds d n) -> Ty (Bounds (Succ d) (Succ n)) -> Ty (Bounds d n)
    TPi :: R.TermMode -> R.RetVis -> Ty (Bounds d n) -> Ty (Bounds d n) -> Ty (Bounds (Succ d) (Succ n)) -> Ty (Bounds d n)
    TCoArr :: Ty (Bounds d n) -> Ty (Bounds d n) -> Ty (Bounds (Succ d) (Succ n)) -> Ty (Bounds d n)
    TCoArrR :: Ty (Bounds d n) -> Ty (Bounds d n) -> Ty (Bounds (Succ d) (Succ n)) -> Ty (Bounds d n)
    TCon :: Nat -> Ty (Bounds d n)
    TFam :: Nat -> List (Ty (Bounds d n)) -> Ty (Bounds d n)
    TPrim :: R.PrimTy -> Ty (Bounds d n)
    TApp :: Ty (Bounds d n) -> Ty (Bounds d n) -> Ty (Bounds d n)
    TCast :: Ty (Bounds d n) -> KCo (Bounds d n) -> Ty (Bounds d n)
    TCApp :: Ty (Bounds d n) -> Co (Bounds d n) -> Ty (Bounds d n)
    TPro :: Nat -> Nat -> List (Ty (Bounds d n)) -> List (Ty (Bounds d n)) -> Ty (Bounds d n)
    TTm :: Expr (Bounds d n) -> Ty (Bounds d n)

-- | The scope-indexed form of 'R.Co'.
type Co :: Scope -> Type
data Co s where
    CoVar :: Fin d -> Co (Bounds d n)
    CoRefl :: Ty (Bounds d n) -> Co (Bounds d n)
    CoSym :: Co (Bounds d n) -> Co (Bounds d n)
    CoTrans :: Co (Bounds d n) -> Co (Bounds d n) -> Co (Bounds d n)
    CoCon :: Nat -> List (Co (Bounds d n)) -> Co (Bounds d n)
    CoFamily :: Nat -> Nat -> List (Ty (Bounds d n)) -> List (Ty (Bounds d n)) -> Co (Bounds d n)
    CoFamilyCong :: Nat -> List (Co (Bounds d n)) -> Co (Bounds d n)
    CoApp :: Co (Bounds d n) -> Co (Bounds d n) -> Co (Bounds d n)
    CoCApp :: Co (Bounds d n) -> Co (Bounds d n) -> Co (Bounds d n) -> Co (Bounds d n)
    CoAppL :: Co (Bounds d n) -> Co (Bounds d n)
    CoAppR :: Co (Bounds d n) -> Co (Bounds d n)
    CoPro :: Nat -> Nat -> List (Ty (Bounds d n)) -> List (Co (Bounds d n)) -> Co (Bounds d n)
    CoStep :: Expr (Bounds d n) -> Expr (Bounds d n) -> Co (Bounds d n)
    CoNth :: Nat -> Co (Bounds d n) -> Co (Bounds d n)
    CoCall :: Expr (Bounds d n) -> List (Co (Bounds d n)) -> Co (Bounds d n)
    CoFunExt :: Nat -> Ty (Bounds d n) -> Ty (Bounds d n) -> Expr (Bounds d n) -> Co (Bounds d n)
    CoCase :: Ty (Bounds d n) -> Co (Bounds d n) -> Co (Bounds d n) -> List (Co (Bounds d n)) -> Co (Bounds d n)
    CoCaseR :: Ty (Bounds d n) -> Co (Bounds d n) -> Co (Bounds d n) -> Co (Bounds d n) -> Co (Bounds d n) -> Co (Bounds d n) -> List (Co (Bounds d n)) -> Co (Bounds d n)
    CoFieldR :: Nat -> Nat -> List (Ty (Bounds d n)) -> List (RArg (Bounds d n)) -> List (Expr (Bounds d n)) -> RCo (Bounds d n) -> Co (Bounds d n)
    CoCoArrL :: RCo (Bounds d n) -> Co (Bounds d n)
    CoCoArrR :: RCo (Bounds d n) -> Co (Bounds d n)
    CoKindDom :: KCo (Bounds d n) -> Co (Bounds d n)
    CoMultMul :: Co (Bounds d n) -> Co (Bounds d n) -> Co (Bounds d n)
    CoSelMult :: Co (Bounds d n) -> Co (Bounds d n)
    CoSelMultR :: RCo (Bounds d n) -> Co (Bounds d n)
    CoSizeUp :: Co (Bounds d n) -> Co (Bounds d n)
    CoSizeUpDom :: Co (Bounds d n) -> Co (Bounds d n)
    CoSizeMax :: Co (Bounds d n) -> Co (Bounds d n) -> Co (Bounds d n)
    CoSizeFin :: Co (Bounds d n) -> Co (Bounds d n)
    CoSizeFinDom :: Co (Bounds d n) -> Co (Bounds d n)
    CoSizeLt :: R.SizeSort -> Co (Bounds d n) -> Co (Bounds d n) -> Co (Bounds d n)
    CoSizeLe :: R.SizeSort -> Co (Bounds d n) -> Co (Bounds d n) -> Co (Bounds d n)
    CoSizeOrdL :: Co (Bounds d n) -> Co (Bounds d n)
    CoSizeOrdR :: Co (Bounds d n) -> Co (Bounds d n)
    CoSizeSub :: Co (Bounds d n) -> Co (Bounds d n) -> Co (Bounds d n)
    CoSizeSubL :: Co (Bounds d n) -> Co (Bounds d n)
    CoSizeSubR :: Co (Bounds d n) -> Co (Bounds d n)
    CoDelayed :: R.SizeSort -> Co (Bounds d n) -> Co (Bounds d n) -> Co (Bounds d n)
    CoDelayedSize :: RCo (Bounds d n) -> Co (Bounds d n)
    CoDelayedFn :: RCo (Bounds d n) -> Co (Bounds d n)
    CoSizeArr :: Co (Bounds d n) -> Co (Bounds d n) -> Co (Bounds d n)
    CoSizeArrDom :: RCo (Bounds d n) -> Co (Bounds d n)
    CoSizeArrCod :: Co (Bounds d n) -> Co (Bounds d n)
    CoArr :: R.TermMode -> Ty (Bounds d n) -> Co (Bounds d n) -> Co (Bounds d n) -> Co (Bounds d n) -> Co (Bounds d n)
    CoAll :: R.TermMode -> Ty (Bounds d n) -> Kind (Bounds d n) -> Co (Bounds (Succ d) (Succ n)) -> Co (Bounds d n)
    CoAllD :: R.TermMode -> Co (Bounds d n) -> KCo (Bounds d n) -> Co (Bounds (Succ d) (Succ n)) -> Co (Bounds d n)
    CoExists :: R.ExistsFlag -> Co (Bounds d n) -> Co (Bounds d n)
    CoPi :: R.TermMode -> R.RetVis -> R.RetVis -> Ty (Bounds d n) -> Ty (Bounds d n) -> Co (Bounds (Succ d) (Succ n)) -> Co (Bounds d n)
    CoPiD :: R.TermMode -> R.RetVis -> R.RetVis -> Co (Bounds d n) -> Co (Bounds d n) -> Co (Bounds (Succ d) (Succ n)) -> Co (Bounds d n)
    CoCoArr :: Co (Bounds d n) -> Co (Bounds d n) -> Co (Bounds (Succ d) (Succ n)) -> Co (Bounds d n)
    CoPiDom :: Co (Bounds d n) -> Co (Bounds d n)
    CoDom :: Co (Bounds d n) -> Co (Bounds d n)
    CoCod :: Co (Bounds d n) -> Co (Bounds d n)
    CoInst :: Co (Bounds d n) -> Co (Bounds d n) -> Co (Bounds d n)
    CoInstR :: Co (Bounds d n) -> Co (Bounds d n) -> Co (Bounds d n)
    CoCoInst :: Co (Bounds d n) -> Co (Bounds d n) -> Co (Bounds d n) -> Co (Bounds d n)
    CoGRefl :: Ty (Bounds d n) -> Co (Bounds d n) -> Co (Bounds d n)
    CoGReflFun :: Ty (Bounds d n) -> KCo (Bounds d n) -> Co (Bounds d n)
    CoLam :: R.TermMode -> Ty (Bounds d n) -> Co (Bounds d n) -> Co (Bounds (Succ d) (Succ n)) -> Co (Bounds d n)
    CoLamR :: R.TermMode -> R.RetVis -> R.RetVis -> Ty (Bounds d n) -> Co (Bounds d n) -> Co (Bounds (Succ d) (Succ n)) -> Co (Bounds d n)
    CoTLam :: R.TermMode -> KCo (Bounds d n) -> Co (Bounds (Succ d) (Succ n)) -> Co (Bounds d n)
    CoCoLam :: Co (Bounds d n) -> Co (Bounds d n) -> Co (Bounds (Succ d) (Succ n)) -> Co (Bounds d n)
    CoFix :: Co (Bounds d n) -> Co (Bounds (Succ d) (Succ n)) -> Co (Bounds d n)
    CoLet :: Ty (Bounds d n) -> Co (Bounds d n) -> Co (Bounds d n) -> Co (Bounds (Succ d) (Succ n)) -> Co (Bounds d n)
    CoAbsurd :: Co (Bounds d n) -> Co (Bounds d n) -> Co (Bounds d n) -> Co (Bounds d n)

-- | The scope-indexed form of 'R.KCo'.
type KCo :: Scope -> Type
data KCo s where
    KCoRefl :: Kind (Bounds d n) -> KCo (Bounds d n)
    KCoSym :: KCo (Bounds d n) -> KCo (Bounds d n)
    KCoTrans :: KCo (Bounds d n) -> KCo (Bounds d n) -> KCo (Bounds d n)
    KCoTy :: Co (Bounds d n) -> KCo (Bounds d n)
    KCoFunK :: Co (Bounds d n) -> KCo (Bounds d n) -> KCo (Bounds (Succ d) (Succ n)) -> KCo (Bounds d n)
    KCoCoFun :: Co (Bounds d n) -> Co (Bounds d n) -> KCo (Bounds (Succ d) (Succ n)) -> KCo (Bounds d n)
    KCoAllDom :: RCo (Bounds d n) -> KCo (Bounds d n)

-- | The scope-indexed form of 'R.RCo'.
type RCo :: Scope -> Type
data RCo s where
    RCoVar :: Fin d -> RCo (Bounds d n)
    RCoRefl :: Ty (Bounds d n) -> RCo (Bounds d n)
    RCoReplay :: Ty (Bounds d n) -> Ty (Bounds d n) -> Expr (Bounds d n) -> Expr (Bounds d n) -> RCo (Bounds d n)
    RCoPackPush :: Ty (Bounds d n) -> Ty (Bounds d n) -> Expr (Bounds d n) -> RCo (Bounds d n) -> RCo (Bounds d n)
    RCoSym :: RCo (Bounds d n) -> RCo (Bounds d n)
    RCoTrans :: RCo (Bounds d n) -> RCo (Bounds d n) -> RCo (Bounds d n)
    RCoSub :: Co (Bounds d n) -> RCo (Bounds d n)
    RCoNew :: Nat -> List (Ty (Bounds d n)) -> RCo (Bounds d n)
    RCoArr :: R.TermMode -> Ty (Bounds d n) -> Co (Bounds d n) -> RCo (Bounds d n) -> RCo (Bounds d n) -> RCo (Bounds d n)
    RCoAll :: R.TermMode -> Ty (Bounds d n) -> Kind (Bounds d n) -> RCo (Bounds (Succ d) (Succ n)) -> RCo (Bounds d n)
    RCoAllD :: R.TermMode -> Co (Bounds d n) -> KCo (Bounds d n) -> RCo (Bounds (Succ d) (Succ n)) -> RCo (Bounds d n)
    RCoExists :: R.ExistsFlag -> RCo (Bounds d n) -> RCo (Bounds d n)
    RCoPi :: R.TermMode -> R.RetVis -> R.RetVis -> Ty (Bounds d n) -> Ty (Bounds d n) -> RCo (Bounds (Succ d) (Succ n)) -> RCo (Bounds d n)
    RCoPiD :: R.TermMode -> R.RetVis -> R.RetVis -> Co (Bounds d n) -> Co (Bounds d n) -> RCo (Bounds (Succ d) (Succ n)) -> RCo (Bounds d n)
    RCoCon :: Nat -> List (RArg (Bounds d n)) -> RCo (Bounds d n)
    RCoApp :: RCo (Bounds d n) -> Co (Bounds d n) -> RCo (Bounds d n)
    RCoDom :: RCo (Bounds d n) -> RCo (Bounds d n)
    RCoSoloField :: RCo (Bounds d n) -> RCo (Bounds d n)
    RCoCod :: RCo (Bounds d n) -> RCo (Bounds d n)
    RCoInst :: RCo (Bounds d n) -> Ty (Bounds d n) -> RCo (Bounds d n)
    RCoInstK :: RCo (Bounds d n) -> Ty (Bounds d n) -> RCo (Bounds d n)
    RCoInstArr :: RCo (Bounds d n) -> Ty (Bounds d n) -> RCo (Bounds d n)
    RCoFunDom :: RCo (Bounds d n) -> RCo (Bounds d n)
    RCoFunInst :: RCo (Bounds d n) -> Expr (Bounds d n) -> RCo (Bounds d n)
    RCoPiDom :: RCo (Bounds d n) -> RCo (Bounds d n)
    RCoInstR :: RCo (Bounds d n) -> Expr (Bounds d n) -> RCo (Bounds d n)
    RCoCoInst :: RCo (Bounds d n) -> Co (Bounds d n) -> RCo (Bounds d n)
    RCoRCoArrL :: RCo (Bounds d n) -> RCo (Bounds d n)
    RCoRCoArrR :: RCo (Bounds d n) -> RCo (Bounds d n)
    RCoRCoInst :: RCo (Bounds d n) -> RCo (Bounds d n) -> RCo (Bounds d n)
    RCoField :: Nat -> Nat -> List (Ty (Bounds d n)) -> List (RArg (Bounds d n)) -> List (Expr (Bounds d n)) -> RCo (Bounds d n) -> RCo (Bounds d n)
    RCoSizeArr :: Co (Bounds d n) -> RCo (Bounds d n) -> RCo (Bounds d n)
    RCoSizeArrCod :: RCo (Bounds d n) -> RCo (Bounds d n)

-- | The scope-indexed form of 'R.RArg'.
type RArg :: Scope -> Type
data RArg s where
    RANom :: Co (Bounds d n) -> RArg (Bounds d n)
    RARep :: RCo (Bounds d n) -> RArg (Bounds d n)
    RAPhant :: Ty (Bounds d n) -> Ty (Bounds d n) -> RArg (Bounds d n)
    RASizeOrd :: SizeOrdEv (Bounds d n) -> RArg (Bounds d n)
    RASizeSub :: SizeSubEv (Bounds d n) -> RArg (Bounds d n)

-- | The scope-indexed form of 'R.SubMultCo'.
type SubMultCo :: Scope -> Type
data SubMultCo s where
    SMCoRefl :: Ty (Bounds d n) -> SubMultCo (Bounds d n)
    SMCoOne :: R.TermMode -> Ty (Bounds d n) -> Ty (Bounds d n) -> Ty (Bounds d n) -> Ty (Bounds d n) -> SubMultCo (Bounds d n)
    SMCoArr :: R.TermMode -> Ty (Bounds d n) -> Ty (Bounds d n) -> SubMultCo (Bounds d n) -> SubMultCo (Bounds d n) -> SubMultCo (Bounds d n)
    SMCoAll :: R.TermMode -> Ty (Bounds d n) -> Kind (Bounds d n) -> SubMultCo (Bounds (Succ d) (Succ n)) -> SubMultCo (Bounds d n)
    SMCoPi :: R.TermMode -> R.RetVis -> Ty (Bounds d n) -> Ty (Bounds d n) -> SubMultCo (Bounds (Succ d) (Succ n)) -> SubMultCo (Bounds d n)
    SMCoTrans :: SubMultCo (Bounds d n) -> SubMultCo (Bounds d n) -> SubMultCo (Bounds d n)

-- | The scope-indexed form of 'R.SizeOrdEv'.
type SizeOrdEv :: Scope -> Type
data SizeOrdEv s where
    SOrdVar :: Fin d -> SizeOrdEv (Bounds d n)
    SOrdCast :: SizeOrdEv (Bounds d n) -> Co (Bounds d n) -> Co (Bounds d n) -> SizeOrdEv (Bounds d n)
    SOrdReflLe :: R.SizeSort -> Ty (Bounds d n) -> SizeOrdEv (Bounds d n)
    SOrdZeroLe :: Ty (Bounds d n) -> SizeOrdEv (Bounds d n)
    SOrdUpLt :: Ty (Bounds d n) -> SizeOrdEv (Bounds d n)
    SOrdTransLe :: R.SizeSort -> SizeOrdEv (Bounds d n) -> SizeOrdEv (Bounds d n) -> SizeOrdEv (Bounds d n)
    SOrdTransLt :: R.SizeSort -> SizeOrdEv (Bounds d n) -> SizeOrdEv (Bounds d n) -> SizeOrdEv (Bounds d n)
    SOrdTransLtLe :: R.SizeSort -> SizeOrdEv (Bounds d n) -> SizeOrdEv (Bounds d n) -> SizeOrdEv (Bounds d n)
    SOrdTransLeLt :: R.SizeSort -> SizeOrdEv (Bounds d n) -> SizeOrdEv (Bounds d n) -> SizeOrdEv (Bounds d n)
    SOrdLtToLe :: SizeOrdEv (Bounds d n) -> SizeOrdEv (Bounds d n)
    SOrdUpMonoLe :: SizeOrdEv (Bounds d n) -> SizeOrdEv (Bounds d n)
    SOrdUpMonoLt :: SizeOrdEv (Bounds d n) -> SizeOrdEv (Bounds d n)
    SOrdLtUp :: SizeOrdEv (Bounds d n) -> SizeOrdEv (Bounds d n)
    SOrdUpLe :: SizeOrdEv (Bounds d n) -> SizeOrdEv (Bounds d n)
    SOrdMaxL :: Ty (Bounds d n) -> Ty (Bounds d n) -> SizeOrdEv (Bounds d n)
    SOrdMaxR :: Ty (Bounds d n) -> Ty (Bounds d n) -> SizeOrdEv (Bounds d n)
    SOrdMaxLubLe :: SizeOrdEv (Bounds d n) -> SizeOrdEv (Bounds d n) -> SizeOrdEv (Bounds d n)
    SOrdMaxLubLt :: R.SizeSort -> SizeOrdEv (Bounds d n) -> SizeOrdEv (Bounds d n) -> SizeOrdEv (Bounds d n)
    SOrdFinInf :: Ty (Bounds d n) -> SizeOrdEv (Bounds d n)
    SOrdLeInf :: Ty (Bounds d n) -> SizeOrdEv (Bounds d n)
    SOrdExtZeroLe :: Ty (Bounds d n) -> SizeOrdEv (Bounds d n)
    SOrdFinMonoLe :: SizeOrdEv (Bounds d n) -> SizeOrdEv (Bounds d n)
    SOrdFinUnpackLe :: SizeOrdEv (Bounds d n) -> SizeOrdEv (Bounds d n)
    SOrdFinLt :: SizeOrdEv (Bounds d n) -> SizeOrdEv (Bounds d n)
    SOrdFinUnpackLt :: SizeOrdEv (Bounds d n) -> SizeOrdEv (Bounds d n)
    SOrdExtLtToLe :: SizeOrdEv (Bounds d n) -> SizeOrdEv (Bounds d n)
    SOrdExtUpLe :: SizeOrdEv (Bounds d n) -> SizeOrdEv (Bounds d n)
    SOrdExtLtToUpLe :: SizeOrdEv (Bounds d n) -> SizeOrdEv (Bounds d n)
    SOrdExtMaxLubLe :: SizeOrdEv (Bounds d n) -> SizeOrdEv (Bounds d n) -> SizeOrdEv (Bounds d n)

-- | The scope-indexed form of 'R.SizeSubEv'.
type SizeSubEv :: Scope -> Type
data SizeSubEv s where
    SSubVar :: Fin d -> SizeSubEv (Bounds d n)
    SubCast :: SizeSubEv (Bounds d n) -> Co (Bounds d n) -> SizeSubEv (Bounds d n)
    SubRefl :: Ty (Bounds d n) -> SizeSubEv (Bounds d n)
    SubTrans :: SizeSubEv (Bounds d n) -> SizeSubEv (Bounds d n) -> SizeSubEv (Bounds d n)
    SubFun :: R.TermMode -> Ty (Bounds d n) -> Ty (Bounds d n) -> SizeSubEv (Bounds d n) -> SizeSubEv (Bounds d n) -> SizeSubEv (Bounds d n)
    SubDelay :: R.SizeSort -> Ty (Bounds d n) -> Ty (Bounds d n) -> Ty (Bounds d n) -> Ty (Bounds d n) -> SizeOrdEv (Bounds d n) -> SizeSubEv (Bounds (Succ (Succ d)) (Succ (Succ n))) -> SizeSubEv (Bounds d n)

-- | The scope-indexed form of 'R.Expr'.
type Expr :: Scope -> Type
data Expr s where
    EVar :: Fin n -> Expr (Bounds d n)
    EMatch :: R.MatchFlag -> Expr (Bounds d n)
    EMultOne :: Expr (Bounds d n)
    EMultMany :: Expr (Bounds d n)
    EMultMul :: Expr (Bounds d n) -> Expr (Bounds d n) -> Expr (Bounds d n)
    ESize0 :: Expr (Bounds d n)
    ESizeUp :: Expr (Bounds d n) -> Expr (Bounds d n)
    ESizeMax :: Expr (Bounds d n) -> Expr (Bounds d n) -> Expr (Bounds d n)
    ESizeFin :: Expr (Bounds d n) -> Expr (Bounds d n)
    ESizeInfty :: Expr (Bounds d n)
    ELam :: R.TermMode -> Ty (Bounds d n) -> Ty (Bounds d n) -> Expr (Bounds (Succ d) (Succ n)) -> Expr (Bounds d n)
    ELamR :: R.TermMode -> R.RetVis -> Ty (Bounds d n) -> Ty (Bounds d n) -> Expr (Bounds (Succ d) (Succ n)) -> Expr (Bounds d n)
    EIntAdd :: R.IntWidth -> Expr (Bounds d n) -> Expr (Bounds d n) -> Expr (Bounds d n)
    ESolo :: Expr (Bounds d n) -> Expr (Bounds d n)
    ECaseSolo :: Expr (Bounds d n) -> Expr (Bounds d n) -> Expr (Bounds d n)
    EApp :: Expr (Bounds d n) -> Expr (Bounds d n) -> Expr (Bounds d n)
    ETLam :: R.TermMode -> Kind (Bounds d n) -> Expr (Bounds (Succ d) (Succ n)) -> Expr (Bounds d n)
    ETApp :: Expr (Bounds d n) -> Ty (Bounds d n) -> Expr (Bounds d n)
    ECoLam :: Ty (Bounds d n) -> Ty (Bounds d n) -> Expr (Bounds (Succ d) (Succ n)) -> Expr (Bounds d n)
    ECoLamR :: Ty (Bounds d n) -> Ty (Bounds d n) -> Expr (Bounds (Succ d) (Succ n)) -> Expr (Bounds d n)
    EPack :: Ty (Bounds d n) -> Ty (Bounds d n) -> Expr (Bounds d n) -> Expr (Bounds d n)
    EUnpack :: Ty (Bounds d n) -> Ty (Bounds d n) -> Expr (Bounds d n) -> Ty (Bounds d n) -> Expr (Bounds (Succ (Succ d)) (Succ (Succ n))) -> Expr (Bounds d n)
    EObservedCase :: Ty (Bounds d n) -> Expr (Bounds d n) -> Expr (Bounds d n) -> Ty (Bounds d n) -> List (Expr (Bounds (Succ (Succ d)) (Succ (Succ n)))) -> Expr (Bounds d n)
    EObservedField :: Ty (Bounds d n) -> Expr (Bounds d n) -> Expr (Bounds d n) -> Expr (Bounds d n)
    EPrivateField :: Ty (Bounds d n) -> Expr (Bounds d n) -> Expr (Bounds d n) -> Expr (Bounds d n)
    EUnpackNested :: Ty (Bounds d n) -> Expr (Bounds d n) -> Ty (Bounds d n) -> List (Expr (Bounds (Succ (Succ d)) (Succ (Succ n)))) -> Expr (Bounds d n)
    EUnpackCase :: Ty (Bounds d n) -> Expr (Bounds d n) -> Ty (Bounds d n) -> List (Expr (Bounds (Succ d) (Succ n))) -> Expr (Bounds d n)
    EUnpackPack :: Ty (Bounds d n) -> Ty (Bounds d n) -> Ty (Bounds d n) -> Expr (Bounds d n) -> Expr (Bounds (Succ (Succ d)) (Succ (Succ n))) -> Expr (Bounds d n)
    ECoApp :: Expr (Bounds d n) -> Co (Bounds d n) -> Expr (Bounds d n)
    ECoAppR :: Expr (Bounds d n) -> RCo (Bounds d n) -> Expr (Bounds d n)
    ECast :: Expr (Bounds d n) -> Co (Bounds d n) -> Expr (Bounds d n)
    ECastR :: Expr (Bounds d n) -> RCo (Bounds d n) -> Expr (Bounds d n)
    ESubMult :: Expr (Bounds d n) -> SubMultCo (Bounds d n) -> Expr (Bounds d n)
    ESizeOrdLam :: Ty (Bounds d n) -> Expr (Bounds (Succ d) (Succ n)) -> Expr (Bounds d n)
    ESizeSubLam :: Ty (Bounds d n) -> Ty (Bounds d n) -> Expr (Bounds (Succ d) (Succ n)) -> Expr (Bounds d n)
    ESizeOrdApp :: Expr (Bounds d n) -> SizeOrdEv (Bounds d n) -> Expr (Bounds d n)
    ESizeSubApp :: Expr (Bounds d n) -> SizeSubEv (Bounds d n) -> Expr (Bounds d n)
    EDelay :: R.SizeSort -> Ty (Bounds d n) -> Ty (Bounds d n) -> Expr (Bounds d n) -> Expr (Bounds d n)
    EForce :: Ty (Bounds d n) -> SizeOrdEv (Bounds d n) -> Expr (Bounds d n) -> Expr (Bounds d n)
    ECoerceSize :: Expr (Bounds d n) -> SizeSubEv (Bounds d n) -> Expr (Bounds d n)
    ECon :: Nat -> Nat -> List (Ty (Bounds d n)) -> List R.SlotTag -> List (Ty (Bounds d n)) -> List (RArg (Bounds d n)) -> List (Expr (Bounds d n)) -> Expr (Bounds d n)
    ECaseLit :: Expr (Bounds d n) -> Ty (Bounds d n) -> List R.PrimLit -> List (Expr (Bounds (Succ d) (Succ n))) -> Expr (Bounds (Succ d) (Succ n)) -> Expr (Bounds d n)
    ECase :: Ty (Bounds d n) -> Expr (Bounds d n) -> Ty (Bounds d n) -> List (Expr (Bounds d n)) -> Expr (Bounds d n)
    ECaseMatch :: Expr (Bounds d n) -> Ty (Bounds d n) -> Expr (Bounds d n) -> Expr (Bounds d n) -> Expr (Bounds d n)
    ECaseR :: Ty (Bounds d n) -> Ty (Bounds d n) -> Expr (Bounds d n) -> Co (Bounds d n) -> Ty (Bounds d n) -> List (Expr (Bounds d n)) -> Expr (Bounds d n)
    ELet :: Ty (Bounds d n) -> Ty (Bounds d n) -> Expr (Bounds d n) -> Expr (Bounds (Succ d) (Succ n)) -> Expr (Bounds d n)
    EFix :: Ty (Bounds d n) -> Expr (Bounds (Succ d) (Succ n)) -> Expr (Bounds d n)
    ELit :: R.PrimLit -> Expr (Bounds d n)
    ETy :: Ty (Bounds d n) -> Expr (Bounds d n)
    EAbsurd :: Ty (Bounds d n) -> Co (Bounds d n) -> Expr (Bounds d n)

-- | Forget the finite bounds of K.
forgetK :: forall {s :: Scope}. Kind s -> R.Kind
forgetK KType = R.KType
forgetK (KUnboxed x0) = R.KUnboxed x0
forgetK (KTy x0) = R.KTy (forgetTy x0)
forgetK (KFun x0 x1 x2) = R.KFun (forgetTy x0) (forgetK x1) (forgetK x2)
forgetK (KCoFun x0 x1 x2) = R.KCoFun (forgetTy x0) (forgetTy x1) (forgetK x2)

-- | Forget the finite bounds of Ty.
forgetTy :: forall {s :: Scope}. Ty s -> R.Ty
forgetTy (TVar i) = R.TVar (finToNat i)
forgetTy TMatchability = R.TMatchability
forgetTy TMultiplicity = R.TMultiplicity
forgetTy TMultOne = R.TMultOne
forgetTy TMultMany = R.TMultMany
forgetTy (TMultMul x0 x1) = R.TMultMul (forgetTy x0) (forgetTy x1)
forgetTy TSize = R.TSize
forgetTy TExtSize = R.TExtSize
forgetTy TSize0 = R.TSize0
forgetTy (TSizeUp x0) = R.TSizeUp (forgetTy x0)
forgetTy (TSolo x0) = R.TSolo (forgetTy x0)
forgetTy (TSizeMax x0 x1) = R.TSizeMax (forgetTy x0) (forgetTy x1)
forgetTy (TSizeFin x0) = R.TSizeFin (forgetTy x0)
forgetTy TSizeInfty = R.TSizeInfty
forgetTy (TSizeLt s x0 x1) = R.TSizeLt s (forgetTy x0) (forgetTy x1)
forgetTy (TSizeLe s x0 x1) = R.TSizeLe s (forgetTy x0) (forgetTy x1)
forgetTy (TSizeSub x0 x1) = R.TSizeSub (forgetTy x0) (forgetTy x1)
forgetTy (TDelayed s x0 x1) = R.TDelayed s (forgetTy x0) (forgetTy x1)
forgetTy (TSizeArr x0 x1) = R.TSizeArr (forgetTy x0) (forgetTy x1)
forgetTy (THidden x0) = R.THidden (forgetE x0)
forgetTy (TArr tm x0 x1 x2 x3) = R.TArr tm (forgetTy x0) (forgetTy x1) (forgetTy x2) (forgetTy x3)
forgetTy (TAll tm x0 x1 x2) = R.TAll tm (forgetTy x0) (forgetK x1) (forgetTy x2)
forgetTy (TExists x0 x1 x2) = R.TExists x0 (forgetK x1) (forgetTy x2)
forgetTy (TPi tm x0 x1 x2 x3) = R.TPi tm x0 (forgetTy x1) (forgetTy x2) (forgetTy x3)
forgetTy (TCoArr x0 x1 x2) = R.TCoArr (forgetTy x0) (forgetTy x1) (forgetTy x2)
forgetTy (TCoArrR x0 x1 x2) = R.TCoArrR (forgetTy x0) (forgetTy x1) (forgetTy x2)
forgetTy (TCon x0) = R.TCon x0
forgetTy (TFam x0 x1) = R.TFam x0 (forgetTys x1)
forgetTy (TPrim x0) = R.TPrim x0
forgetTy (TApp x0 x1) = R.TApp (forgetTy x0) (forgetTy x1)
forgetTy (TCast x0 x1) = R.TCast (forgetTy x0) (forgetKCo x1)
forgetTy (TCApp x0 x1) = R.TCApp (forgetTy x0) (forgetCo x1)
forgetTy (TPro x0 x1 x2 x3) = R.TPro x0 x1 (forgetTys x2) (forgetTys x3)
forgetTy (TTm x0) = R.TTm (forgetE x0)

-- | Forget the finite bounds of Co.
forgetCo :: forall {s :: Scope}. Co s -> R.Co
forgetCo (CoVar i) = R.CoVar (finToNat i)
forgetCo (CoRefl x0) = R.CoRefl (forgetTy x0)
forgetCo (CoSym x0) = R.CoSym (forgetCo x0)
forgetCo (CoTrans x0 x1) = R.CoTrans (forgetCo x0) (forgetCo x1)
forgetCo (CoCon x0 x1) = R.CoCon x0 (forgetCos x1)
forgetCo (CoFamily x0 x1 x2 x3) = R.CoFamily x0 x1 (forgetTys x2) (forgetTys x3)
forgetCo (CoFamilyCong x0 x1) = R.CoFamilyCong x0 (forgetCos x1)
forgetCo (CoApp x0 x1) = R.CoApp (forgetCo x0) (forgetCo x1)
forgetCo (CoCApp x0 x1 x2) = R.CoCApp (forgetCo x0) (forgetCo x1) (forgetCo x2)
forgetCo (CoAppL x0) = R.CoAppL (forgetCo x0)
forgetCo (CoAppR x0) = R.CoAppR (forgetCo x0)
forgetCo (CoPro x0 x1 x2 x3) = R.CoPro x0 x1 (forgetTys x2) (forgetCos x3)
forgetCo (CoStep x0 x1) = R.CoStep (forgetE x0) (forgetE x1)
forgetCo (CoNth x0 x1) = R.CoNth x0 (forgetCo x1)
forgetCo (CoCall x0 x1) = R.CoCall (forgetE x0) (forgetCos x1)
forgetCo (CoFunExt d f g p) = R.CoFunExt d (forgetTy f) (forgetTy g) (forgetE p)
forgetCo (CoCase x0 x1 x2 x3) = R.CoCase (forgetTy x0) (forgetCo x1) (forgetCo x2) (forgetCos x3)
forgetCo (CoCaseR x0 x1 x2 x3 x4 x5 x6) = R.CoCaseR (forgetTy x0) (forgetCo x1) (forgetCo x2) (forgetCo x3) (forgetCo x4) (forgetCo x5) (forgetCos x6)
forgetCo (CoFieldR x0 x1 x2 x3 x4 x5) = R.CoFieldR x0 x1 (forgetTys x2) (forgetRArgs x3) (forgetEs x4) (forgetRCo x5)
forgetCo (CoCoArrL x0) = R.CoCoArrL (forgetRCo x0)
forgetCo (CoCoArrR x0) = R.CoCoArrR (forgetRCo x0)
forgetCo (CoKindDom x0) = R.CoKindDom (forgetKCo x0)
forgetCo (CoMultMul x0 x1) = R.CoMultMul (forgetCo x0) (forgetCo x1)
forgetCo (CoSelMult x0) = R.CoSelMult (forgetCo x0)
forgetCo (CoSelMultR x0) = R.CoSelMultR (forgetRCo x0)
forgetCo (CoSizeUp x0) = R.CoSizeUp (forgetCo x0)
forgetCo (CoSizeUpDom x0) = R.CoSizeUpDom (forgetCo x0)
forgetCo (CoSizeMax x0 x1) = R.CoSizeMax (forgetCo x0) (forgetCo x1)
forgetCo (CoSizeFin x0) = R.CoSizeFin (forgetCo x0)
forgetCo (CoSizeFinDom x0) = R.CoSizeFinDom (forgetCo x0)
forgetCo (CoSizeLt s x0 x1) = R.CoSizeLt s (forgetCo x0) (forgetCo x1)
forgetCo (CoSizeLe s x0 x1) = R.CoSizeLe s (forgetCo x0) (forgetCo x1)
forgetCo (CoSizeOrdL x0) = R.CoSizeOrdL (forgetCo x0)
forgetCo (CoSizeOrdR x0) = R.CoSizeOrdR (forgetCo x0)
forgetCo (CoSizeSub x0 x1) = R.CoSizeSub (forgetCo x0) (forgetCo x1)
forgetCo (CoSizeSubL x0) = R.CoSizeSubL (forgetCo x0)
forgetCo (CoSizeSubR x0) = R.CoSizeSubR (forgetCo x0)
forgetCo (CoDelayed s x0 x1) = R.CoDelayed s (forgetCo x0) (forgetCo x1)
forgetCo (CoDelayedSize x0) = R.CoDelayedSize (forgetRCo x0)
forgetCo (CoDelayedFn x0) = R.CoDelayedFn (forgetRCo x0)
forgetCo (CoSizeArr x0 x1) = R.CoSizeArr (forgetCo x0) (forgetCo x1)
forgetCo (CoSizeArrDom x0) = R.CoSizeArrDom (forgetRCo x0)
forgetCo (CoSizeArrCod x0) = R.CoSizeArrCod (forgetCo x0)
forgetCo (CoArr tm x0 x1 x2 x3) = R.CoArr tm (forgetTy x0) (forgetCo x1) (forgetCo x2) (forgetCo x3)
forgetCo (CoAll tm x0 x1 x2) = R.CoAll tm (forgetTy x0) (forgetK x1) (forgetCo x2)
forgetCo (CoAllD tm x0 x1 x2) = R.CoAllD tm (forgetCo x0) (forgetKCo x1) (forgetCo x2)
forgetCo (CoExists x0 x1) = R.CoExists x0 (forgetCo x1)
forgetCo (CoPi tm x0 x1 x2 x3 x4) = R.CoPi tm x0 x1 (forgetTy x2) (forgetTy x3) (forgetCo x4)
forgetCo (CoPiD tm x0 x1 x2 x3 x4) = R.CoPiD tm x0 x1 (forgetCo x2) (forgetCo x3) (forgetCo x4)
forgetCo (CoCoArr x0 x1 x2) = R.CoCoArr (forgetCo x0) (forgetCo x1) (forgetCo x2)
forgetCo (CoPiDom x0) = R.CoPiDom (forgetCo x0)
forgetCo (CoDom x0) = R.CoDom (forgetCo x0)
forgetCo (CoCod x0) = R.CoCod (forgetCo x0)
forgetCo (CoInst x0 x1) = R.CoInst (forgetCo x0) (forgetCo x1)
forgetCo (CoInstR x0 x1) = R.CoInstR (forgetCo x0) (forgetCo x1)
forgetCo (CoCoInst x0 x1 x2) = R.CoCoInst (forgetCo x0) (forgetCo x1) (forgetCo x2)
forgetCo (CoGRefl x0 x1) = R.CoGRefl (forgetTy x0) (forgetCo x1)
forgetCo (CoGReflFun x0 x1) = R.CoGReflFun (forgetTy x0) (forgetKCo x1)
forgetCo (CoLam tm x0 x1 x2) = R.CoLam tm (forgetTy x0) (forgetCo x1) (forgetCo x2)
forgetCo (CoLamR tm x0 x1 x2 x3 x4) = R.CoLamR tm x0 x1 (forgetTy x2) (forgetCo x3) (forgetCo x4)
forgetCo (CoTLam tm x0 x1) = R.CoTLam tm (forgetKCo x0) (forgetCo x1)
forgetCo (CoCoLam x0 x1 x2) = R.CoCoLam (forgetCo x0) (forgetCo x1) (forgetCo x2)
forgetCo (CoFix x0 x1) = R.CoFix (forgetCo x0) (forgetCo x1)
forgetCo (CoLet x0 x1 x2 x3) = R.CoLet (forgetTy x0) (forgetCo x1) (forgetCo x2) (forgetCo x3)
forgetCo (CoAbsurd x0 x1 x2) = R.CoAbsurd (forgetCo x0) (forgetCo x1) (forgetCo x2)

-- | Forget the finite bounds of KCo.
forgetKCo :: forall {s :: Scope}. KCo s -> R.KCo
forgetKCo (KCoRefl x0) = R.KCoRefl (forgetK x0)
forgetKCo (KCoSym x0) = R.KCoSym (forgetKCo x0)
forgetKCo (KCoTrans x0 x1) = R.KCoTrans (forgetKCo x0) (forgetKCo x1)
forgetKCo (KCoTy x0) = R.KCoTy (forgetCo x0)
forgetKCo (KCoFunK x0 x1 x2) = R.KCoFunK (forgetCo x0) (forgetKCo x1) (forgetKCo x2)
forgetKCo (KCoCoFun x0 x1 x2) = R.KCoCoFun (forgetCo x0) (forgetCo x1) (forgetKCo x2)
forgetKCo (KCoAllDom x0) = R.KCoAllDom (forgetRCo x0)

-- | Forget the finite bounds of RCo.
forgetRCo :: forall {s :: Scope}. RCo s -> R.RCo
forgetRCo (RCoVar i) = R.RCoVar (finToNat i)
forgetRCo (RCoRefl x0) = R.RCoRefl (forgetTy x0)
forgetRCo (RCoReplay x0 x1 x2 x3) = R.RCoReplay (forgetTy x0) (forgetTy x1) (forgetE x2) (forgetE x3)
forgetRCo (RCoPackPush x0 x1 x2 x3) = R.RCoPackPush (forgetTy x0) (forgetTy x1) (forgetE x2) (forgetRCo x3)
forgetRCo (RCoSym x0) = R.RCoSym (forgetRCo x0)
forgetRCo (RCoTrans x0 x1) = R.RCoTrans (forgetRCo x0) (forgetRCo x1)
forgetRCo (RCoSub x0) = R.RCoSub (forgetCo x0)
forgetRCo (RCoNew x0 x1) = R.RCoNew x0 (forgetTys x1)
forgetRCo (RCoArr tm x0 x1 x2 x3) = R.RCoArr tm (forgetTy x0) (forgetCo x1) (forgetRCo x2) (forgetRCo x3)
forgetRCo (RCoAll tm x0 x1 x2) = R.RCoAll tm (forgetTy x0) (forgetK x1) (forgetRCo x2)
forgetRCo (RCoAllD tm x0 x1 x2) = R.RCoAllD tm (forgetCo x0) (forgetKCo x1) (forgetRCo x2)
forgetRCo (RCoExists x0 x1) = R.RCoExists x0 (forgetRCo x1)
forgetRCo (RCoPi tm x0 x1 x2 x3 x4) = R.RCoPi tm x0 x1 (forgetTy x2) (forgetTy x3) (forgetRCo x4)
forgetRCo (RCoPiD tm x0 x1 x2 x3 x4) = R.RCoPiD tm x0 x1 (forgetCo x2) (forgetCo x3) (forgetRCo x4)
forgetRCo (RCoCon x0 x1) = R.RCoCon x0 (forgetRArgs x1)
forgetRCo (RCoApp x0 x1) = R.RCoApp (forgetRCo x0) (forgetCo x1)
forgetRCo (RCoDom x0) = R.RCoDom (forgetRCo x0)
forgetRCo (RCoSoloField x0) = R.RCoSoloField (forgetRCo x0)
forgetRCo (RCoCod x0) = R.RCoCod (forgetRCo x0)
forgetRCo (RCoInst x0 x1) = R.RCoInst (forgetRCo x0) (forgetTy x1)
forgetRCo (RCoInstK x0 x1) = R.RCoInstK (forgetRCo x0) (forgetTy x1)
forgetRCo (RCoInstArr x0 x1) = R.RCoInstArr (forgetRCo x0) (forgetTy x1)
forgetRCo (RCoFunDom x0) = R.RCoFunDom (forgetRCo x0)
forgetRCo (RCoFunInst x0 x1) = R.RCoFunInst (forgetRCo x0) (forgetE x1)
forgetRCo (RCoPiDom x0) = R.RCoPiDom (forgetRCo x0)
forgetRCo (RCoInstR x0 x1) = R.RCoInstR (forgetRCo x0) (forgetE x1)
forgetRCo (RCoCoInst x0 x1) = R.RCoCoInst (forgetRCo x0) (forgetCo x1)
forgetRCo (RCoRCoArrL x0) = R.RCoRCoArrL (forgetRCo x0)
forgetRCo (RCoRCoArrR x0) = R.RCoRCoArrR (forgetRCo x0)
forgetRCo (RCoRCoInst x0 x1) = R.RCoRCoInst (forgetRCo x0) (forgetRCo x1)
forgetRCo (RCoField x0 x1 x2 x3 x4 x5) = R.RCoField x0 x1 (forgetTys x2) (forgetRArgs x3) (forgetEs x4) (forgetRCo x5)
forgetRCo (RCoSizeArr x0 x1) = R.RCoSizeArr (forgetCo x0) (forgetRCo x1)
forgetRCo (RCoSizeArrCod x0) = R.RCoSizeArrCod (forgetRCo x0)

-- | Forget the finite bounds of RArg.
forgetRArg :: forall {s :: Scope}. RArg s -> R.RArg
forgetRArg (RANom x0) = R.RANom (forgetCo x0)
forgetRArg (RARep x0) = R.RARep (forgetRCo x0)
forgetRArg (RAPhant x0 x1) = R.RAPhant (forgetTy x0) (forgetTy x1)
forgetRArg (RASizeOrd x0) = R.RASizeOrd (forgetSizeOrd x0)
forgetRArg (RASizeSub x0) = R.RASizeSub (forgetSizeSub x0)

-- | Forget the finite bounds of SubMultCo.
forgetSubMultCo :: forall {s :: Scope}. SubMultCo s -> R.SubMultCo
forgetSubMultCo (SMCoRefl x0) = R.SMCoRefl (forgetTy x0)
forgetSubMultCo (SMCoOne tm x0 x1 x2 x3) = R.SMCoOne tm (forgetTy x0) (forgetTy x1) (forgetTy x2) (forgetTy x3)
forgetSubMultCo (SMCoArr tm x0 x1 x2 x3) = R.SMCoArr tm (forgetTy x0) (forgetTy x1) (forgetSubMultCo x2) (forgetSubMultCo x3)
forgetSubMultCo (SMCoAll tm x0 x1 x2) = R.SMCoAll tm (forgetTy x0) (forgetK x1) (forgetSubMultCo x2)
forgetSubMultCo (SMCoPi tm x0 x1 x2 x3) = R.SMCoPi tm x0 (forgetTy x1) (forgetTy x2) (forgetSubMultCo x3)
forgetSubMultCo (SMCoTrans x0 x1) = R.SMCoTrans (forgetSubMultCo x0) (forgetSubMultCo x1)

-- | Forget the finite bounds of SizeOrdEv.
forgetSizeOrd :: forall {s :: Scope}. SizeOrdEv s -> R.SizeOrdEv
forgetSizeOrd (SOrdVar i) = R.SOrdVar (finToNat i)
forgetSizeOrd (SOrdCast x0 x1 x2) = R.SOrdCast (forgetSizeOrd x0) (forgetCo x1) (forgetCo x2)
forgetSizeOrd (SOrdReflLe s x0) = R.SOrdReflLe s (forgetTy x0)
forgetSizeOrd (SOrdZeroLe x0) = R.SOrdZeroLe (forgetTy x0)
forgetSizeOrd (SOrdUpLt x0) = R.SOrdUpLt (forgetTy x0)
forgetSizeOrd (SOrdTransLe s x0 x1) = R.SOrdTransLe s (forgetSizeOrd x0) (forgetSizeOrd x1)
forgetSizeOrd (SOrdTransLt s x0 x1) = R.SOrdTransLt s (forgetSizeOrd x0) (forgetSizeOrd x1)
forgetSizeOrd (SOrdTransLtLe s x0 x1) = R.SOrdTransLtLe s (forgetSizeOrd x0) (forgetSizeOrd x1)
forgetSizeOrd (SOrdTransLeLt s x0 x1) = R.SOrdTransLeLt s (forgetSizeOrd x0) (forgetSizeOrd x1)
forgetSizeOrd (SOrdLtToLe x0) = R.SOrdLtToLe (forgetSizeOrd x0)
forgetSizeOrd (SOrdUpMonoLe x0) = R.SOrdUpMonoLe (forgetSizeOrd x0)
forgetSizeOrd (SOrdUpMonoLt x0) = R.SOrdUpMonoLt (forgetSizeOrd x0)
forgetSizeOrd (SOrdLtUp x0) = R.SOrdLtUp (forgetSizeOrd x0)
forgetSizeOrd (SOrdUpLe x0) = R.SOrdUpLe (forgetSizeOrd x0)
forgetSizeOrd (SOrdMaxL x0 x1) = R.SOrdMaxL (forgetTy x0) (forgetTy x1)
forgetSizeOrd (SOrdMaxR x0 x1) = R.SOrdMaxR (forgetTy x0) (forgetTy x1)
forgetSizeOrd (SOrdMaxLubLe x0 x1) = R.SOrdMaxLubLe (forgetSizeOrd x0) (forgetSizeOrd x1)
forgetSizeOrd (SOrdMaxLubLt s x0 x1) = R.SOrdMaxLubLt s (forgetSizeOrd x0) (forgetSizeOrd x1)
forgetSizeOrd (SOrdFinInf x0) = R.SOrdFinInf (forgetTy x0)
forgetSizeOrd (SOrdLeInf x0) = R.SOrdLeInf (forgetTy x0)
forgetSizeOrd (SOrdExtZeroLe x0) = R.SOrdExtZeroLe (forgetTy x0)
forgetSizeOrd (SOrdFinMonoLe x0) = R.SOrdFinMonoLe (forgetSizeOrd x0)
forgetSizeOrd (SOrdFinUnpackLe x0) = R.SOrdFinUnpackLe (forgetSizeOrd x0)
forgetSizeOrd (SOrdFinLt x0) = R.SOrdFinLt (forgetSizeOrd x0)
forgetSizeOrd (SOrdFinUnpackLt x0) = R.SOrdFinUnpackLt (forgetSizeOrd x0)
forgetSizeOrd (SOrdExtLtToLe x0) = R.SOrdExtLtToLe (forgetSizeOrd x0)
forgetSizeOrd (SOrdExtUpLe x0) = R.SOrdExtUpLe (forgetSizeOrd x0)
forgetSizeOrd (SOrdExtLtToUpLe x0) = R.SOrdExtLtToUpLe (forgetSizeOrd x0)
forgetSizeOrd (SOrdExtMaxLubLe x0 x1) = R.SOrdExtMaxLubLe (forgetSizeOrd x0) (forgetSizeOrd x1)

-- | Forget the finite bounds of SizeSubEv.
forgetSizeSub :: forall {s :: Scope}. SizeSubEv s -> R.SizeSubEv
forgetSizeSub (SSubVar i) = R.SSubVar (finToNat i)
forgetSizeSub (SubCast x0 x1) = R.SubCast (forgetSizeSub x0) (forgetCo x1)
forgetSizeSub (SubRefl x0) = R.SubRefl (forgetTy x0)
forgetSizeSub (SubTrans x0 x1) = R.SubTrans (forgetSizeSub x0) (forgetSizeSub x1)
forgetSizeSub (SubFun tm x0 x1 x2 x3) = R.SubFun tm (forgetTy x0) (forgetTy x1) (forgetSizeSub x2) (forgetSizeSub x3)
forgetSizeSub (SubDelay s x0 x1 x2 x3 x4 x5) = R.SubDelay s (forgetTy x0) (forgetTy x1) (forgetTy x2) (forgetTy x3) (forgetSizeOrd x4) (forgetSizeSub x5)

-- | Forget the finite bounds of E.
forgetE :: forall {s :: Scope}. Expr s -> R.Expr
forgetE (EVar i) = R.EVar (finToNat i)
forgetE (EMatch x0) = R.EMatch x0
forgetE EMultOne = R.EMultOne
forgetE EMultMany = R.EMultMany
forgetE (EMultMul x0 x1) = R.EMultMul (forgetE x0) (forgetE x1)
forgetE ESize0 = R.ESize0
forgetE (ESizeUp x0) = R.ESizeUp (forgetE x0)
forgetE (ESizeMax x0 x1) = R.ESizeMax (forgetE x0) (forgetE x1)
forgetE (ESizeFin x0) = R.ESizeFin (forgetE x0)
forgetE ESizeInfty = R.ESizeInfty
forgetE (ELam tm x0 x1 x2) = R.ELam tm (forgetTy x0) (forgetTy x1) (forgetE x2)
forgetE (ELamR tm x0 x1 x2 x3) = R.ELamR tm x0 (forgetTy x1) (forgetTy x2) (forgetE x3)
forgetE (EIntAdd w a b) = R.EIntAdd w (forgetE a) (forgetE b)
forgetE (ESolo e) = R.ESolo (forgetE e)
forgetE (ECaseSolo e arm) = R.ECaseSolo (forgetE e) (forgetE arm)
forgetE (EApp x0 x1) = R.EApp (forgetE x0) (forgetE x1)
forgetE (ETLam tm x0 x1) = R.ETLam tm (forgetK x0) (forgetE x1)
forgetE (ETApp x0 x1) = R.ETApp (forgetE x0) (forgetTy x1)
forgetE (ECoLam x0 x1 x2) = R.ECoLam (forgetTy x0) (forgetTy x1) (forgetE x2)
forgetE (ECoLamR x0 x1 x2) = R.ECoLamR (forgetTy x0) (forgetTy x1) (forgetE x2)
forgetE (EPack x0 x1 x2) = R.EPack (forgetTy x0) (forgetTy x1) (forgetE x2)
forgetE (EUnpack x0 x1 x2 x3 x4) = R.EUnpack (forgetTy x0) (forgetTy x1) (forgetE x2) (forgetTy x3) (forgetE x4)
forgetE (EObservedCase x0 x1 x2 x3 x4) = R.EObservedCase (forgetTy x0) (forgetE x1) (forgetE x2) (forgetTy x3) (forgetEs x4)
forgetE (EObservedField x0 x1 x2) = R.EObservedField (forgetTy x0) (forgetE x1) (forgetE x2)
forgetE (EPrivateField x0 x1 x2) = R.EPrivateField (forgetTy x0) (forgetE x1) (forgetE x2)
forgetE (EUnpackNested x0 x1 x2 x3) = R.EUnpackNested (forgetTy x0) (forgetE x1) (forgetTy x2) (forgetEs x3)
forgetE (EUnpackCase x0 x1 x2 x3) = R.EUnpackCase (forgetTy x0) (forgetE x1) (forgetTy x2) (forgetEs x3)
forgetE (EUnpackPack x0 x1 x2 x3 x4) = R.EUnpackPack (forgetTy x0) (forgetTy x1) (forgetTy x2) (forgetE x3) (forgetE x4)
forgetE (ECoApp x0 x1) = R.ECoApp (forgetE x0) (forgetCo x1)
forgetE (ECoAppR x0 x1) = R.ECoAppR (forgetE x0) (forgetRCo x1)
forgetE (ECast x0 x1) = R.ECast (forgetE x0) (forgetCo x1)
forgetE (ECastR x0 x1) = R.ECastR (forgetE x0) (forgetRCo x1)
forgetE (ESubMult x0 x1) = R.ESubMult (forgetE x0) (forgetSubMultCo x1)
forgetE (ESizeOrdLam x0 x1) = R.ESizeOrdLam (forgetTy x0) (forgetE x1)
forgetE (ESizeSubLam x0 x1 x2) = R.ESizeSubLam (forgetTy x0) (forgetTy x1) (forgetE x2)
forgetE (ESizeOrdApp x0 x1) = R.ESizeOrdApp (forgetE x0) (forgetSizeOrd x1)
forgetE (ESizeSubApp x0 x1) = R.ESizeSubApp (forgetE x0) (forgetSizeSub x1)
forgetE (EDelay s x0 x1 x2) = R.EDelay s (forgetTy x0) (forgetTy x1) (forgetE x2)
forgetE (EForce x0 x1 x2) = R.EForce (forgetTy x0) (forgetSizeOrd x1) (forgetE x2)
forgetE (ECoerceSize x0 x1) = R.ECoerceSize (forgetE x0) (forgetSizeSub x1)
forgetE (ECon x0 x1 x2 x3 x4 x5 x6) = R.ECon x0 x1 (forgetTys x2) x3 (forgetTys x4) (forgetRArgs x5) (forgetEs x6)
forgetE (ECaseLit x0 x1 x2 x3 x4) = R.ECaseLit (forgetE x0) (forgetTy x1) x2 (forgetEs x3) (forgetE x4)
forgetE (ECase x0 x1 x2 x3) = R.ECase (forgetTy x0) (forgetE x1) (forgetTy x2) (forgetEs x3)
forgetE (ECaseMatch x0 x1 x2 x3) = R.ECaseMatch (forgetE x0) (forgetTy x1) (forgetE x2) (forgetE x3)
forgetE (ECaseR x0 x1 x2 x3 x4 x5) = R.ECaseR (forgetTy x0) (forgetTy x1) (forgetE x2) (forgetCo x3) (forgetTy x4) (forgetEs x5)
forgetE (ELet x0 x1 x2 x3) = R.ELet (forgetTy x0) (forgetTy x1) (forgetE x2) (forgetE x3)
forgetE (EFix x0 x1) = R.EFix (forgetTy x0) (forgetE x1)
forgetE (ELit x0) = R.ELit x0
forgetE (ETy x0) = R.ETy (forgetTy x0)
forgetE (EAbsurd x0 x1) = R.EAbsurd (forgetTy x0) (forgetCo x1)

-- | Forget the finite bounds of Tys.
forgetTys :: forall {s :: Scope}. List (Ty s) -> List R.Ty
forgetTys [] = []
forgetTys (x : xs) = forgetTy x : forgetTys xs

-- | Forget the finite bounds of Cos.
forgetCos :: forall {s :: Scope}. List (Co s) -> List R.Co
forgetCos [] = []
forgetCos (x : xs) = forgetCo x : forgetCos xs

-- | Forget the finite bounds of RArgs.
forgetRArgs :: forall {s :: Scope}. List (RArg s) -> List R.RArg
forgetRArgs [] = []
forgetRArgs (x : xs) = forgetRArg x : forgetRArgs xs

-- | Forget the finite bounds of Es.
forgetEs :: forall {s :: Scope}. List (Expr s) -> List R.Expr
forgetEs [] = []
forgetEs (x : xs) = forgetE x : forgetEs xs

-- | A scoped value that forgets to the given raw K.
type ImageK :: Scope -> R.Kind -> Type
data ImageK s raw where
    ImageK :: Is (v :: Kind s) -> forgetK v :~: raw -> ImageK s raw

-- | A scoped value that forgets to the given raw Ty.
type ImageTy :: Scope -> R.Ty -> Type
data ImageTy s raw where
    ImageTy :: Is (v :: Ty s) -> forgetTy v :~: raw -> ImageTy s raw

-- | A scoped value that forgets to the given raw Co.
type ImageCo :: Scope -> R.Co -> Type
data ImageCo s raw where
    ImageCo :: Is (v :: Co s) -> forgetCo v :~: raw -> ImageCo s raw

-- | A scoped value that forgets to the given raw KCo.
type ImageKCo :: Scope -> R.KCo -> Type
data ImageKCo s raw where
    ImageKCo :: Is (v :: KCo s) -> forgetKCo v :~: raw -> ImageKCo s raw

-- | A scoped value that forgets to the given raw RCo.
type ImageRCo :: Scope -> R.RCo -> Type
data ImageRCo s raw where
    ImageRCo :: Is (v :: RCo s) -> forgetRCo v :~: raw -> ImageRCo s raw

-- | A scoped value that forgets to the given raw RArg.
type ImageRArg :: Scope -> R.RArg -> Type
data ImageRArg s raw where
    ImageRArg :: Is (v :: RArg s) -> forgetRArg v :~: raw -> ImageRArg s raw

-- | A scoped value that forgets to the given raw SubMultCo.
type ImageSubMultCo :: Scope -> R.SubMultCo -> Type
data ImageSubMultCo s raw where
    ImageSubMultCo :: Is (v :: SubMultCo s) -> forgetSubMultCo v :~: raw -> ImageSubMultCo s raw

-- | A scoped value that forgets to the given raw SizeOrdEv.
type ImageSizeOrd :: Scope -> R.SizeOrdEv -> Type
data ImageSizeOrd s raw where
    ImageSizeOrd :: Is (v :: SizeOrdEv s) -> forgetSizeOrd v :~: raw -> ImageSizeOrd s raw

-- | A scoped value that forgets to the given raw SizeSubEv.
type ImageSizeSub :: Scope -> R.SizeSubEv -> Type
data ImageSizeSub s raw where
    ImageSizeSub :: Is (v :: SizeSubEv s) -> forgetSizeSub v :~: raw -> ImageSizeSub s raw

-- | A scoped value that forgets to the given raw E.
type ImageE :: Scope -> R.Expr -> Type
data ImageE s raw where
    ImageE :: Is (v :: Expr s) -> forgetE v :~: raw -> ImageE s raw

-- | A scoped value that forgets to the given raw Tys.
type ImageTys :: Scope -> List R.Ty -> Type
data ImageTys s raw where
    ImageTys :: Is (v :: List (Ty s)) -> forgetTys v :~: raw -> ImageTys s raw

-- | A scoped value that forgets to the given raw Cos.
type ImageCos :: Scope -> List R.Co -> Type
data ImageCos s raw where
    ImageCos :: Is (v :: List (Co s)) -> forgetCos v :~: raw -> ImageCos s raw

-- | A scoped value that forgets to the given raw RArgs.
type ImageRArgs :: Scope -> List R.RArg -> Type
data ImageRArgs s raw where
    ImageRArgs :: Is (v :: List (RArg s)) -> forgetRArgs v :~: raw -> ImageRArgs s raw

-- | A scoped value that forgets to the given raw Es.
type ImageEs :: Scope -> List R.Expr -> Type
data ImageEs s raw where
    ImageEs :: Is (v :: List (Expr s)) -> forgetEs v :~: raw -> ImageEs s raw

-- | Compatibility name for a finite kind and its raw equation.
type ScopedK d n = ImageK (Bounds d n)

-- | Compatibility name for a finite type and its raw equation.
type ScopedTy d n = ImageTy (Bounds d n)

-- | Select the bounded type carried by an index kind.
indexTypeScope :: ImageK (Bounds d n) (R.KTy t) -> ImageTy (Bounds d n) t
indexTypeScope (ImageK (Is k) eq) = scopedIndex k eq

-- | Extract the type carried by a bounded index kind.
scopedIndex :: foreach (k :: Kind (Bounds d n)) -> forgetK k :~: R.KTy t -> ImageTy (Bounds d n) t
scopedIndex (KTy t) Refl = ImageTy (Is t) Refl
scopedIndex KType eq = case eq of {}
scopedIndex (KUnboxed _) eq = case eq of {}
scopedIndex (KFun _ _ _) eq = case eq of {}
scopedIndex (KCoFun _ _ _) eq = case eq of {}
