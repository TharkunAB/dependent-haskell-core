{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Bridge between elevated Dependent Core sized types ('TSize', 'TExtSize',
'SizeOrdHas', 'MkCoDecl') and the U7 'NatInf' ordinal model plus polarized
size variance inference ("DHCore.Dep.Sized.Variance").

See Note [Ordinal soundness for Core SizeOrdHas] and
Note [In-kernel SizeVariance inference on Core Sig].
-}
module DHCore.Dep.Sized.CoreBridge (
    -- * Ordinal interpretation into U7 NatInf
    evalCoreSize (..),
    evalCoreExtSize (..),
    PureSize (..),
    PureExtSize (..),
    decPureSize,
    decPureExtSize,
    pureSizeJoinEq,
    pureExtSizeJoinEq,
    pureSizeCoEq,
    pureExtSizeCoEq,

    -- * Soundness of Core SizeOrdHas in NatInf
    SizeOrdHolds (..),
    CastFreeSizeOrd (..),
    sizeOrdSound,
    checkSizeOrdSound,
    size0NotLtSize0,
    inftyNotLeFin,

    -- * In-kernel SizeVariance inference on Core Sig
    isSizeParamKind (..),
    tySizePolarity (..),
    slotSizePolarity (..),
    conSizePolarity (..),
    consSizePolarity (..),
    declSizeVariances (..),
) where

import DHCore.Arith (LE (..), LTNat, invLESucc, leRefl, leToLtSucc, leTrans, ltLeTrans, ltSuccR, maxNatLeL, maxNatLeR)
import DHCore.Dep.Complete (completeN)
import DHCore.Dep.Context (Is2 (..), NoCoer (..), coEnds)
import DHCore.Dep.Erase (eraseTy (..))
import DHCore.Dep.Par (All2 (..), JoinNom, NodeJoinNom (..), nodeJoinNom, nomJoinNom)
import DHCore.Dep.Roles (LeastRoles)
import DHCore.Dep.Sig (Con (..), Decl (..), Eqn (..), RoleTable, Sig, Slot (..))
import DHCore.Dep.Sized.Variance (Polarity (..), flipPol (..), joinPol (..))
import DHCore.Dep.Syntax (Co, Kind (..), SizeOrdEv (..), SizeSort (..), Ty (..))
import DHCore.Dep.Typing (CoHas, SizeOrdHas (..), WfSig)
import DHCore.Dep.Untyped (U (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), eqNat (..), maxNat (..))
import Data.Nat.Order.Dependent (
    NatInf (..),
    NatInfLE (..),
    NatInfLT (..),
    ltSuccToLe,
    natInfLELTTrans,
    natInfLERefl,
    natInfLETrans,
    natInfLTLETrans,
    natInfLTToLE,
    natInfLTTrans,
    notLtZero,
 )
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import GHC.List (List)

{- Note [Ordinal soundness for Core SizeOrdHas]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Every closed pure Dependent Core size expression ('TSize0', 'TSizeUp',
'TSizeMax') denotes a finite ordinal in 'Nat' ('evalCoreSize'), and every
extended size expression ('TSizeFin', 'TSizeInfty') denotes an ordinal in
@dependent-math@'s U7 'NatInf' ('evalCoreExtSize').

Every non-cast rule of Core 'SizeOrdHas' (all 27 wired-in rules from
@GHC.Builtin.WiredIn.Size@) holds unconditionally under this interpretation
('sizeOrdSound'). Nominal coercions between closed pure size expressions
('SO_CastLt', 'SO_CastLe') preserve the interpretation via 'completeN' and
'nodeJoinNom' ('pureSizeCoEq', 'pureExtSizeCoEq'), checked automatically by
'checkSizeOrdSound' (an arbitrary 'WfSig' may contain a non-terminating
@type family Bad :: Size; Bad = SizeUp Bad@, so 'checkSizeOrdSound' verifies
pure endpoints at each cast).

Immediate corollaries prove uninhabitedness of @Size0 <# Size0@
('size0NotLtSize0') and @Infty <=# Fin i@ ('inftyNotLeFin').
-}

{- Note [In-kernel SizeVariance inference on Core Sig]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'declSizeVariances' computes the 'Polarity' ('Irr', 'Pos', 'Neg', 'Inv') of
every size parameter (@KTy TSize@ or @KTy TExtSize@) across all constructor
slots of a Core 'MkDecl' or 'MkCoDecl'.

  * 'TDelayed s i f' is contravariant in its size index @i@ (matching
    'SSubDelay': @k <=# i@ implies @Delayed i f <: Delayed k f@) and
    covariant in @f@.
  * 'SSizeOrd _ _ l r' (for example @j <# i@ on @SCons@) is contravariant in
    @l@ and covariant in @r@, so inductive sized containers such as @SList@
    and @ExtList@ infer 'Pos', while coinductive containers such as @Stream@,
    @ExtStream@, and @Bisim@ (which place @i@ in @Delayed i ...@) infer 'Neg'.
-}

-- | Interpret a Core bounded size type into 'Nat'.
evalCoreSize :: Ty -> Nat
evalCoreSize TSize0 = Zero
evalCoreSize (TSizeUp i) = Succ (evalCoreSize i)
evalCoreSize (TSizeMax i j) = maxNat (evalCoreSize i) (evalCoreSize j)
evalCoreSize _ = Zero

-- | Interpret a Core extended size type into U7 'NatInf'.
evalCoreExtSize :: Ty -> NatInf
evalCoreExtSize (TSizeFin i) = FinNat (evalCoreSize i)
evalCoreExtSize TSizeInfty = Infty
evalCoreExtSize _ = Infty

-- | Witness that a Core type is a closed pure bounded size expression.
type PureSize :: Ty -> Type
data PureSize t where
    PS_Zero :: PureSize TSize0
    PS_Up :: PureSize i -> PureSize (TSizeUp i)
    PS_Max :: PureSize i -> PureSize j -> PureSize (TSizeMax i j)

-- | Witness that a Core type is a closed pure extended size expression.
type PureExtSize :: Ty -> Type
data PureExtSize x where
    PES_Fin :: PureSize i -> PureExtSize (TSizeFin i)
    PES_Infty :: PureExtSize TSizeInfty

-- | Decide whether a Core type is a closed pure bounded size expression.
decPureSize :: foreach (t :: Ty) -> Maybe (PureSize t)
decPureSize TSize0 = Just PS_Zero
decPureSize (TSizeUp i) = case decPureSize i of
    Nothing -> Nothing
    Just pi' -> Just (PS_Up pi')
decPureSize (TSizeMax i j) = case decPureSize i of
    Nothing -> Nothing
    Just pi' -> case decPureSize j of
        Nothing -> Nothing
        Just pj' -> Just (PS_Max pi' pj')
decPureSize _ = Nothing

-- | Decide whether a Core type is a closed pure extended size expression.
decPureExtSize :: foreach (x :: Ty) -> Maybe (PureExtSize x)
decPureExtSize TSizeInfty = Just PES_Infty
decPureExtSize (TSizeFin i) = case decPureSize i of
    Nothing -> Nothing
    Just pi' -> Just (PES_Fin pi')
decPureExtSize _ = Nothing

-- | Two 'ParNom'-joinable closed pure bounded sizes are syntactically equal.
pureSizeJoinEq ::
    foreach (sig :: Sig) (t1 :: Ty) (t2 :: Ty) ->
    PureSize t1 ->
    PureSize t2 ->
    JoinNom sig (eraseTy t1) (eraseTy t2) ->
    t1 :~: t2
pureSizeJoinEq _ TSize0 TSize0 PS_Zero PS_Zero _ = Refl
pureSizeJoinEq _ TSize0 (TSizeUp i2) PS_Zero (PS_Up _) j =
    case nodeJoinNom [] [UNom (eraseTy i2)] j of {}
pureSizeJoinEq _ TSize0 (TSizeMax i2 j2) PS_Zero (PS_Max _ _) j =
    case nodeJoinNom [] [UNom (eraseTy i2), UNom (eraseTy j2)] j of {}
pureSizeJoinEq _ (TSizeUp i1) TSize0 (PS_Up _) PS_Zero j =
    case nodeJoinNom [UNom (eraseTy i1)] [] j of {}
pureSizeJoinEq sig (TSizeUp i1) (TSizeUp i2) (PS_Up p1) (PS_Up p2) j =
    case nodeJoinNom [UNom (eraseTy i1)] [UNom (eraseTy i2)] j of
        NodeJoinNom (ACons2 ji ANil2) ->
            case pureSizeJoinEq sig i1 i2 p1 p2 (nomJoinNom ji) of
                Refl -> Refl
pureSizeJoinEq _ (TSizeUp i1) (TSizeMax i2 j2) (PS_Up _) (PS_Max _ _) j =
    case nodeJoinNom [UNom (eraseTy i1)] [UNom (eraseTy i2), UNom (eraseTy j2)] j of {}
pureSizeJoinEq _ (TSizeMax i1 j1) TSize0 (PS_Max _ _) PS_Zero j =
    case nodeJoinNom [UNom (eraseTy i1), UNom (eraseTy j1)] [] j of {}
pureSizeJoinEq _ (TSizeMax i1 j1) (TSizeUp i2) (PS_Max _ _) (PS_Up _) j =
    case nodeJoinNom [UNom (eraseTy i1), UNom (eraseTy j1)] [UNom (eraseTy i2)] j of {}
pureSizeJoinEq sig (TSizeMax i1 j1) (TSizeMax i2 j2) (PS_Max pi1 pj1) (PS_Max pi2 pj2) j =
    case nodeJoinNom [UNom (eraseTy i1), UNom (eraseTy j1)] [UNom (eraseTy i2), UNom (eraseTy j2)] j of
        NodeJoinNom (ACons2 ji (ACons2 jj ANil2)) ->
            case pureSizeJoinEq sig i1 i2 pi1 pi2 (nomJoinNom ji) of
                Refl -> case pureSizeJoinEq sig j1 j2 pj1 pj2 (nomJoinNom jj) of
                    Refl -> Refl

-- | Two 'ParNom'-joinable closed pure extended sizes are syntactically equal.
pureExtSizeJoinEq ::
    foreach (sig :: Sig) (x1 :: Ty) (x2 :: Ty) ->
    PureExtSize x1 ->
    PureExtSize x2 ->
    JoinNom sig (eraseTy x1) (eraseTy x2) ->
    x1 :~: x2
pureExtSizeJoinEq _ TSizeInfty TSizeInfty PES_Infty PES_Infty _ = Refl
pureExtSizeJoinEq _ TSizeInfty (TSizeFin i2) PES_Infty (PES_Fin _) j =
    case nodeJoinNom [] [UNom (eraseTy i2)] j of {}
pureExtSizeJoinEq _ (TSizeFin i1) TSizeInfty (PES_Fin _) PES_Infty j =
    case nodeJoinNom [UNom (eraseTy i1)] [] j of {}
pureExtSizeJoinEq sig (TSizeFin i1) (TSizeFin i2) (PES_Fin p1) (PES_Fin p2) j =
    case nodeJoinNom [UNom (eraseTy i1)] [UNom (eraseTy i2)] j of
        NodeJoinNom (ACons2 ji ANil2) ->
            case pureSizeJoinEq sig i1 i2 p1 p2 (nomJoinNom ji) of
                Refl -> Refl

-- | Closed nominal coercion between pure bounded sizes forces syntactic equality.
pureSizeCoEq ::
    foreach (sig :: Sig) (rt :: RoleTable) (co :: Co) (t1 :: Ty) (t2 :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    PureSize t1 ->
    PureSize t2 ->
    CoHas sig [] co t1 t2 ->
    t1 :~: t2
pureSizeCoEq sig rt co t1 t2 ws lr p1 p2 dco =
    pureSizeJoinEq sig t1 t2 p1 p2 (completeN sig rt [] co ws lr NCNil dco)

-- | Closed nominal coercion between pure extended sizes forces syntactic equality.
pureExtSizeCoEq ::
    foreach (sig :: Sig) (rt :: RoleTable) (co :: Co) (x1 :: Ty) (x2 :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    PureExtSize x1 ->
    PureExtSize x2 ->
    CoHas sig [] co x1 x2 ->
    x1 :~: x2
pureExtSizeCoEq sig rt co x1 x2 ws lr p1 p2 dco =
    pureExtSizeJoinEq sig x1 x2 p1 p2 (completeN sig rt [] co ws lr NCNil dco)

-- | Semantic truth of a Core size-ordering predicate in U7 'NatInf'.
type SizeOrdHolds :: Ty -> Type
data SizeOrdHolds p where
    HoldsSizeLt :: LTNat (evalCoreSize i) (evalCoreSize j) -> SizeOrdHolds (TSizeLt SortSize i j)
    HoldsSizeLe :: LE (evalCoreSize i) (evalCoreSize j) -> SizeOrdHolds (TSizeLe SortSize i j)
    HoldsExtLt :: NatInfLT (evalCoreSize i) (evalCoreExtSize x) -> SizeOrdHolds (TSizeLt SortExtSize i x)
    HoldsExtLe :: NatInfLE (evalCoreExtSize x) (evalCoreExtSize y) -> SizeOrdHolds (TSizeLe SortExtSize x y)

-- | Witness that a 'SizeOrdEv' contains no 'SOrdCast' nodes.
type CastFreeSizeOrd :: SizeOrdEv -> Type
data CastFreeSizeOrd ev where
    CF_Var :: CastFreeSizeOrd (SOrdVar x)
    CF_ReflLe :: CastFreeSizeOrd (SOrdReflLe s i)
    CF_ZeroLe :: CastFreeSizeOrd (SOrdZeroLe i)
    CF_UpLt :: CastFreeSizeOrd (SOrdUpLt i)
    CF_TransLe :: CastFreeSizeOrd e1 -> CastFreeSizeOrd e2 -> CastFreeSizeOrd (SOrdTransLe s e1 e2)
    CF_TransLt :: CastFreeSizeOrd e1 -> CastFreeSizeOrd e2 -> CastFreeSizeOrd (SOrdTransLt s e1 e2)
    CF_TransLtLe :: CastFreeSizeOrd e1 -> CastFreeSizeOrd e2 -> CastFreeSizeOrd (SOrdTransLtLe s e1 e2)
    CF_TransLeLt :: CastFreeSizeOrd e1 -> CastFreeSizeOrd e2 -> CastFreeSizeOrd (SOrdTransLeLt s e1 e2)
    CF_LtToLe :: CastFreeSizeOrd e -> CastFreeSizeOrd (SOrdLtToLe e)
    CF_UpMonoLe :: CastFreeSizeOrd e -> CastFreeSizeOrd (SOrdUpMonoLe e)
    CF_UpMonoLt :: CastFreeSizeOrd e -> CastFreeSizeOrd (SOrdUpMonoLt e)
    CF_LtUp :: CastFreeSizeOrd e -> CastFreeSizeOrd (SOrdLtUp e)
    CF_UpLe :: CastFreeSizeOrd e -> CastFreeSizeOrd (SOrdUpLe e)
    CF_MaxL :: CastFreeSizeOrd (SOrdMaxL i j)
    CF_MaxR :: CastFreeSizeOrd (SOrdMaxR i j)
    CF_MaxLubLe :: CastFreeSizeOrd e1 -> CastFreeSizeOrd e2 -> CastFreeSizeOrd (SOrdMaxLubLe e1 e2)
    CF_MaxLubLt :: CastFreeSizeOrd e1 -> CastFreeSizeOrd e2 -> CastFreeSizeOrd (SOrdMaxLubLt s e1 e2)
    CF_FinInf :: CastFreeSizeOrd (SOrdFinInf i)
    CF_LeInf :: CastFreeSizeOrd (SOrdLeInf x)
    CF_ExtZeroLe :: CastFreeSizeOrd (SOrdExtZeroLe x)
    CF_FinMonoLe :: CastFreeSizeOrd e -> CastFreeSizeOrd (SOrdFinMonoLe e)
    CF_FinUnpackLe :: CastFreeSizeOrd e -> CastFreeSizeOrd (SOrdFinUnpackLe e)
    CF_FinLt :: CastFreeSizeOrd e -> CastFreeSizeOrd (SOrdFinLt e)
    CF_FinUnpackLt :: CastFreeSizeOrd e -> CastFreeSizeOrd (SOrdFinUnpackLt e)
    CF_ExtLtToLe :: CastFreeSizeOrd e -> CastFreeSizeOrd (SOrdExtLtToLe e)
    CF_ExtUpLe :: CastFreeSizeOrd e -> CastFreeSizeOrd (SOrdExtUpLe e)
    CF_ExtLtToUpLe :: CastFreeSizeOrd e -> CastFreeSizeOrd (SOrdExtLtToUpLe e)
    CF_ExtMaxLubLe :: CastFreeSizeOrd e1 -> CastFreeSizeOrd e2 -> CastFreeSizeOrd (SOrdExtMaxLubLe e1 e2)

maxNatLub :: forall {a :: Nat} {b :: Nat} {m :: Nat}. LE a m -> LE b m -> LE (maxNat a b) m
maxNatLub LEZero hb = hb
maxNatLub ha@(LESucc _) LEZero = ha
maxNatLub (LESucc ha) (LESucc hb) = LESucc (maxNatLub ha hb)

maxNatLtLub :: forall {a :: Nat} {b :: Nat} {m :: Nat}. LTNat a m -> LTNat b m -> LTNat (maxNat a b) m
maxNatLtLub (LESucc LEZero) hb = hb
maxNatLtLub ha@(LESucc (LESucc _)) (LESucc LEZero) = ha
maxNatLtLub (LESucc ha@(LESucc _)) (LESucc hb@(LESucc _)) = LESucc (maxNatLtLub ha hb)

extMaxLub ::
    forall {a :: Nat} {b :: Nat} {x :: NatInf}.
    NatInfLE (FinNat a) x ->
    NatInfLE (FinNat b) x ->
    NatInfLE (FinNat (maxNat a b)) x
extMaxLub NatInfLEInfty _ = NatInfLEInfty
extMaxLub (NatInfLEFin ha) (NatInfLEFin hb) = NatInfLEFin (maxNatLub ha hb)

extMaxLtLub ::
    forall {a :: Nat} {b :: Nat} {x :: NatInf}.
    NatInfLT a x ->
    NatInfLT b x ->
    NatInfLT (maxNat a b) x
extMaxLtLub NatInfLTInfty _ = NatInfLTInfty
extMaxLtLub (NatInfLTFin ha) (NatInfLTFin hb) = NatInfLTFin (maxNatLtLub ha hb)

extZeroLe :: foreach (o :: NatInf) -> NatInfLE (FinNat Zero) o
extZeroLe (FinNat _) = NatInfLEFin LEZero
extZeroLe Infty = NatInfLEInfty

-- | Unconditional ordinal soundness in U7 'NatInf' for every closed cast-free 'SizeOrdHas'.
sizeOrdSound ::
    forall sig p.
    foreach (ev :: SizeOrdEv) ->
    SizeOrdHas sig [] ev p ->
    CastFreeSizeOrd ev ->
    SizeOrdHolds p
sizeOrdSound ev d cf = case d of
    SO_Var l -> case l of {}
    SO_CastLt{} -> case cf of {}
    SO_CastLe{} -> case cf of {}
    SO_ReflLe _ -> case ev of
        SOrdReflLe SortSize i -> HoldsSizeLe (leRefl (evalCoreSize i))
        SOrdReflLe SortExtSize x -> HoldsExtLe (natInfLERefl (evalCoreExtSize x))
    SO_ZeroLe _ -> HoldsSizeLe LEZero
    SO_UpLt _ -> case ev of
        SOrdUpLt i -> HoldsSizeLt (leToLtSucc (leRefl (evalCoreSize i)))
    SO_TransLe d1 d2 -> case ev of
        SOrdTransLe s e1 e2 -> case cf of
            CF_TransLe cf1 cf2 -> case s of
                SortSize -> case sizeOrdSound e1 d1 cf1 of
                    HoldsSizeLe h1 -> case sizeOrdSound e2 d2 cf2 of
                        HoldsSizeLe h2 -> HoldsSizeLe (leTrans h1 h2)
                SortExtSize -> case sizeOrdSound e1 d1 cf1 of
                    HoldsExtLe h1 -> case sizeOrdSound e2 d2 cf2 of
                        HoldsExtLe h2 -> HoldsExtLe (natInfLETrans h1 h2)
    SO_TransLt d1 d2 -> case ev of
        SOrdTransLt s e1 e2 -> case cf of
            CF_TransLt cf1 cf2 -> case s of
                SortSize -> case sizeOrdSound e1 d1 cf1 of
                    HoldsSizeLt h1 -> case sizeOrdSound e2 d2 cf2 of
                        HoldsSizeLt h2 -> HoldsSizeLt (ltLeTrans h1 (ltSuccToLe (ltSuccR h2)))
                SortExtSize -> case sizeOrdSound e1 d1 cf1 of
                    HoldsSizeLt h1 -> case sizeOrdSound e2 d2 cf2 of
                        HoldsExtLt h2 -> HoldsExtLt (natInfLTTrans h1 h2)
    SO_TransLtLe d1 d2 -> case ev of
        SOrdTransLtLe s e1 e2 -> case cf of
            CF_TransLtLe cf1 cf2 -> case s of
                SortSize -> case sizeOrdSound e1 d1 cf1 of
                    HoldsSizeLt h1 -> case sizeOrdSound e2 d2 cf2 of
                        HoldsSizeLe h2 -> HoldsSizeLt (ltLeTrans h1 h2)
                SortExtSize -> case sizeOrdSound e1 d1 cf1 of
                    HoldsExtLt h1 -> case sizeOrdSound e2 d2 cf2 of
                        HoldsExtLe h2 -> HoldsExtLt (natInfLTLETrans h1 h2)
    SO_TransLeLt d1 d2 -> case ev of
        SOrdTransLeLt s e1 e2 -> case cf of
            CF_TransLeLt cf1 cf2 -> case s of
                SortSize -> case sizeOrdSound e1 d1 cf1 of
                    HoldsSizeLe h1 -> case sizeOrdSound e2 d2 cf2 of
                        HoldsSizeLt h2 -> HoldsSizeLt (leTrans (LESucc h1) h2)
                SortExtSize -> case sizeOrdSound e1 d1 cf1 of
                    HoldsSizeLe h1 -> case sizeOrdSound e2 d2 cf2 of
                        HoldsExtLt h2 -> HoldsExtLt (natInfLELTTrans h1 h2)
    SO_LtToLe d0 -> case ev of
        SOrdLtToLe e -> case cf of
            CF_LtToLe cf0 -> case sizeOrdSound e d0 cf0 of
                HoldsSizeLt h -> HoldsSizeLe (ltSuccToLe (ltSuccR h))
    SO_UpMonoLe d0 -> case ev of
        SOrdUpMonoLe e -> case cf of
            CF_UpMonoLe cf0 -> case sizeOrdSound e d0 cf0 of
                HoldsSizeLe h -> HoldsSizeLe (LESucc h)
    SO_UpMonoLt d0 -> case ev of
        SOrdUpMonoLt e -> case cf of
            CF_UpMonoLt cf0 -> case sizeOrdSound e d0 cf0 of
                HoldsSizeLt h -> HoldsSizeLt (LESucc h)
    SO_LtUp d0 -> case ev of
        SOrdLtUp e -> case cf of
            CF_LtUp cf0 -> case sizeOrdSound e d0 cf0 of
                HoldsSizeLt h -> HoldsSizeLe (invLESucc h)
    SO_UpLe d0 -> case ev of
        SOrdUpLe e -> case cf of
            CF_UpLe cf0 -> case sizeOrdSound e d0 cf0 of
                HoldsSizeLe h -> HoldsSizeLt h
    SO_MaxL _ _ -> case ev of
        SOrdMaxL i j -> HoldsSizeLe (maxNatLeL (evalCoreSize i) (evalCoreSize j))
    SO_MaxR _ _ -> case ev of
        SOrdMaxR i j -> HoldsSizeLe (maxNatLeR (evalCoreSize i) (evalCoreSize j))
    SO_MaxLubLe d1 d2 -> case ev of
        SOrdMaxLubLe e1 e2 -> case cf of
            CF_MaxLubLe cf1 cf2 -> case sizeOrdSound e1 d1 cf1 of
                HoldsSizeLe h1 -> case sizeOrdSound e2 d2 cf2 of
                    HoldsSizeLe h2 -> HoldsSizeLe (maxNatLub h1 h2)
    SO_MaxLubLt d1 d2 -> case ev of
        SOrdMaxLubLt s e1 e2 -> case cf of
            CF_MaxLubLt cf1 cf2 -> case s of
                SortSize -> case sizeOrdSound e1 d1 cf1 of
                    HoldsSizeLt h1 -> case sizeOrdSound e2 d2 cf2 of
                        HoldsSizeLt h2 -> HoldsSizeLt (maxNatLtLub h1 h2)
                SortExtSize -> case sizeOrdSound e1 d1 cf1 of
                    HoldsExtLt h1 -> case sizeOrdSound e2 d2 cf2 of
                        HoldsExtLt h2 -> HoldsExtLt (extMaxLtLub h1 h2)
    SO_FinInf _ -> HoldsExtLt NatInfLTInfty
    SO_LeInf _ -> HoldsExtLe NatInfLEInfty
    SO_ExtZeroLe _ -> case ev of
        SOrdExtZeroLe x -> HoldsExtLe (extZeroLe (evalCoreExtSize x))
    SO_FinMonoLe d0 -> case ev of
        SOrdFinMonoLe e -> case cf of
            CF_FinMonoLe cf0 -> case sizeOrdSound e d0 cf0 of
                HoldsSizeLe h -> HoldsExtLe (NatInfLEFin h)
    SO_FinUnpackLe d0 -> case ev of
        SOrdFinUnpackLe e -> case cf of
            CF_FinUnpackLe cf0 -> case sizeOrdSound e d0 cf0 of
                HoldsExtLe (NatInfLEFin h) -> HoldsSizeLe h
    SO_FinLt d0 -> case ev of
        SOrdFinLt e -> case cf of
            CF_FinLt cf0 -> case sizeOrdSound e d0 cf0 of
                HoldsSizeLt h -> HoldsExtLt (NatInfLTFin h)
    SO_FinUnpackLt d0 -> case ev of
        SOrdFinUnpackLt e -> case cf of
            CF_FinUnpackLt cf0 -> case sizeOrdSound e d0 cf0 of
                HoldsExtLt (NatInfLTFin h) -> HoldsSizeLt h
    SO_ExtLtToLe d0 -> case ev of
        SOrdExtLtToLe e -> case cf of
            CF_ExtLtToLe cf0 -> case sizeOrdSound e d0 cf0 of
                HoldsExtLt h -> HoldsExtLe (natInfLTToLE h)
    SO_ExtUpLe d0 -> case ev of
        SOrdExtUpLe e -> case cf of
            CF_ExtUpLe cf0 -> case sizeOrdSound e d0 cf0 of
                HoldsExtLe h -> case h of
                    NatInfLEFin h' -> HoldsExtLt (NatInfLTFin h')
                    NatInfLEInfty -> HoldsExtLt NatInfLTInfty
    SO_ExtLtToUpLe d0 -> case ev of
        SOrdExtLtToUpLe e -> case cf of
            CF_ExtLtToUpLe cf0 -> case sizeOrdSound e d0 cf0 of
                HoldsExtLt h -> case h of
                    NatInfLTFin h' -> HoldsExtLe (NatInfLEFin h')
                    NatInfLTInfty -> HoldsExtLe NatInfLEInfty
    SO_ExtMaxLubLe d1 d2 -> case ev of
        SOrdExtMaxLubLe e1 e2 -> case cf of
            CF_ExtMaxLubLe cf1 cf2 -> case sizeOrdSound e1 d1 cf1 of
                HoldsExtLe h1 -> case sizeOrdSound e2 d2 cf2 of
                    HoldsExtLe h2 -> HoldsExtLe (extMaxLub h1 h2)

-- | Certified ordinal soundness checker handling 'SO_CastLt'/'SO_CastLe' across pure closed sizes.
checkSizeOrdSound ::
    forall p.
    foreach (sig :: Sig) (rt :: RoleTable) (ev :: SizeOrdEv) ->
    WfSig sig ->
    LeastRoles sig rt ->
    SizeOrdHas sig [] ev p ->
    Maybe (SizeOrdHolds p)
checkSizeOrdSound sig rt ev ws lr d = case d of
    SO_Var l -> case l of {}
    SO_CastLt d0 dc1 dc2 _ _ -> case ev of
        SOrdCast ev0 c1 c2 -> case checkSizeOrdSound sig rt ev0 ws lr d0 of
            Nothing -> Nothing
            Just h0 -> case coEnds sig [] c1 dc1 of
                Is2 i1 i2 -> case coEnds sig [] c2 dc2 of
                    Is2 j1 j2 -> case decPureSize i1 of
                        Nothing -> Nothing
                        Just pi1 -> case decPureSize i2 of
                            Nothing -> Nothing
                            Just pi2 -> case pureSizeCoEq sig rt c1 i1 i2 ws lr pi1 pi2 dc1 of
                                Refl -> case h0 of
                                    HoldsSizeLt h -> case decPureSize j1 of
                                        Nothing -> Nothing
                                        Just pj1 -> case decPureSize j2 of
                                            Nothing -> Nothing
                                            Just pj2 -> case pureSizeCoEq sig rt c2 j1 j2 ws lr pj1 pj2 dc2 of
                                                Refl -> Just (HoldsSizeLt h)
                                    HoldsExtLt h -> case decPureExtSize j1 of
                                        Nothing -> Nothing
                                        Just px1 -> case decPureExtSize j2 of
                                            Nothing -> Nothing
                                            Just px2 -> case pureExtSizeCoEq sig rt c2 j1 j2 ws lr px1 px2 dc2 of
                                                Refl -> Just (HoldsExtLt h)
    SO_CastLe d0 dc1 dc2 _ _ -> case ev of
        SOrdCast ev0 c1 c2 -> case checkSizeOrdSound sig rt ev0 ws lr d0 of
            Nothing -> Nothing
            Just h0 -> case coEnds sig [] c1 dc1 of
                Is2 i1 i2 -> case coEnds sig [] c2 dc2 of
                    Is2 j1 j2 -> case h0 of
                        HoldsSizeLe h -> case decPureSize i1 of
                            Nothing -> Nothing
                            Just pi1 -> case decPureSize i2 of
                                Nothing -> Nothing
                                Just pi2 -> case decPureSize j1 of
                                    Nothing -> Nothing
                                    Just pj1 -> case decPureSize j2 of
                                        Nothing -> Nothing
                                        Just pj2 -> case pureSizeCoEq sig rt c1 i1 i2 ws lr pi1 pi2 dc1 of
                                            Refl -> case pureSizeCoEq sig rt c2 j1 j2 ws lr pj1 pj2 dc2 of
                                                Refl -> Just (HoldsSizeLe h)
                        HoldsExtLe h -> case decPureExtSize i1 of
                            Nothing -> Nothing
                            Just px1 -> case decPureExtSize i2 of
                                Nothing -> Nothing
                                Just px2 -> case decPureExtSize j1 of
                                    Nothing -> Nothing
                                    Just py1 -> case decPureExtSize j2 of
                                        Nothing -> Nothing
                                        Just py2 -> case pureExtSizeCoEq sig rt c1 i1 i2 ws lr px1 px2 dc1 of
                                            Refl -> case pureExtSizeCoEq sig rt c2 j1 j2 ws lr py1 py2 dc2 of
                                                Refl -> Just (HoldsExtLe h)
    SO_ReflLe _ -> case ev of
        SOrdReflLe SortSize i -> Just (HoldsSizeLe (leRefl (evalCoreSize i)))
        SOrdReflLe SortExtSize x -> Just (HoldsExtLe (natInfLERefl (evalCoreExtSize x)))
    SO_ZeroLe _ -> Just (HoldsSizeLe LEZero)
    SO_UpLt _ -> case ev of
        SOrdUpLt i -> Just (HoldsSizeLt (leToLtSucc (leRefl (evalCoreSize i))))
    SO_TransLe d1 d2 -> case ev of
        SOrdTransLe s e1 e2 -> case checkSizeOrdSound sig rt e1 ws lr d1 of
            Nothing -> Nothing
            Just h1' -> case checkSizeOrdSound sig rt e2 ws lr d2 of
                Nothing -> Nothing
                Just h2' -> case s of
                    SortSize -> case h1' of
                        HoldsSizeLe h1 -> case h2' of
                            HoldsSizeLe h2 -> Just (HoldsSizeLe (leTrans h1 h2))
                    SortExtSize -> case h1' of
                        HoldsExtLe h1 -> case h2' of
                            HoldsExtLe h2 -> Just (HoldsExtLe (natInfLETrans h1 h2))
    SO_TransLt d1 d2 -> case ev of
        SOrdTransLt s e1 e2 -> case checkSizeOrdSound sig rt e1 ws lr d1 of
            Nothing -> Nothing
            Just (HoldsSizeLt h1) -> case checkSizeOrdSound sig rt e2 ws lr d2 of
                Nothing -> Nothing
                Just h2' -> case s of
                    SortSize -> case h2' of
                        HoldsSizeLt h2 -> Just (HoldsSizeLt (ltLeTrans h1 (ltSuccToLe (ltSuccR h2))))
                    SortExtSize -> case h2' of
                        HoldsExtLt h2 -> Just (HoldsExtLt (natInfLTTrans h1 h2))
    SO_TransLtLe d1 d2 -> case ev of
        SOrdTransLtLe s e1 e2 -> case checkSizeOrdSound sig rt e1 ws lr d1 of
            Nothing -> Nothing
            Just h1' -> case checkSizeOrdSound sig rt e2 ws lr d2 of
                Nothing -> Nothing
                Just h2' -> case s of
                    SortSize -> case h1' of
                        HoldsSizeLt h1 -> case h2' of
                            HoldsSizeLe h2 -> Just (HoldsSizeLt (ltLeTrans h1 h2))
                    SortExtSize -> case h1' of
                        HoldsExtLt h1 -> case h2' of
                            HoldsExtLe h2 -> Just (HoldsExtLt (natInfLTLETrans h1 h2))
    SO_TransLeLt d1 d2 -> case ev of
        SOrdTransLeLt s e1 e2 -> case checkSizeOrdSound sig rt e1 ws lr d1 of
            Nothing -> Nothing
            Just (HoldsSizeLe h1) -> case checkSizeOrdSound sig rt e2 ws lr d2 of
                Nothing -> Nothing
                Just h2' -> case s of
                    SortSize -> case h2' of
                        HoldsSizeLt h2 -> Just (HoldsSizeLt (leTrans (LESucc h1) h2))
                    SortExtSize -> case h2' of
                        HoldsExtLt h2 -> Just (HoldsExtLt (natInfLELTTrans h1 h2))
    SO_LtToLe d0 -> case ev of
        SOrdLtToLe e -> case checkSizeOrdSound sig rt e ws lr d0 of
            Nothing -> Nothing
            Just (HoldsSizeLt h) -> Just (HoldsSizeLe (ltSuccToLe (ltSuccR h)))
    SO_UpMonoLe d0 -> case ev of
        SOrdUpMonoLe e -> case checkSizeOrdSound sig rt e ws lr d0 of
            Nothing -> Nothing
            Just (HoldsSizeLe h) -> Just (HoldsSizeLe (LESucc h))
    SO_UpMonoLt d0 -> case ev of
        SOrdUpMonoLt e -> case checkSizeOrdSound sig rt e ws lr d0 of
            Nothing -> Nothing
            Just (HoldsSizeLt h) -> Just (HoldsSizeLt (LESucc h))
    SO_LtUp d0 -> case ev of
        SOrdLtUp e -> case checkSizeOrdSound sig rt e ws lr d0 of
            Nothing -> Nothing
            Just (HoldsSizeLt h) -> Just (HoldsSizeLe (invLESucc h))
    SO_UpLe d0 -> case ev of
        SOrdUpLe e -> case checkSizeOrdSound sig rt e ws lr d0 of
            Nothing -> Nothing
            Just (HoldsSizeLe h) -> Just (HoldsSizeLt h)
    SO_MaxL _ _ -> case ev of
        SOrdMaxL i j -> Just (HoldsSizeLe (maxNatLeL (evalCoreSize i) (evalCoreSize j)))
    SO_MaxR _ _ -> case ev of
        SOrdMaxR i j -> Just (HoldsSizeLe (maxNatLeR (evalCoreSize i) (evalCoreSize j)))
    SO_MaxLubLe d1 d2 -> case ev of
        SOrdMaxLubLe e1 e2 -> case checkSizeOrdSound sig rt e1 ws lr d1 of
            Nothing -> Nothing
            Just (HoldsSizeLe h1) -> case checkSizeOrdSound sig rt e2 ws lr d2 of
                Nothing -> Nothing
                Just (HoldsSizeLe h2) -> Just (HoldsSizeLe (maxNatLub h1 h2))
    SO_MaxLubLt d1 d2 -> case ev of
        SOrdMaxLubLt s e1 e2 -> case checkSizeOrdSound sig rt e1 ws lr d1 of
            Nothing -> Nothing
            Just h1' -> case checkSizeOrdSound sig rt e2 ws lr d2 of
                Nothing -> Nothing
                Just h2' -> case s of
                    SortSize -> case h1' of
                        HoldsSizeLt h1 -> case h2' of
                            HoldsSizeLt h2 -> Just (HoldsSizeLt (maxNatLtLub h1 h2))
                    SortExtSize -> case h1' of
                        HoldsExtLt h1 -> case h2' of
                            HoldsExtLt h2 -> Just (HoldsExtLt (extMaxLtLub h1 h2))
    SO_FinInf _ -> Just (HoldsExtLt NatInfLTInfty)
    SO_LeInf _ -> Just (HoldsExtLe NatInfLEInfty)
    SO_ExtZeroLe _ -> case ev of
        SOrdExtZeroLe x -> Just (HoldsExtLe (extZeroLe (evalCoreExtSize x)))
    SO_FinMonoLe d0 -> case ev of
        SOrdFinMonoLe e -> case checkSizeOrdSound sig rt e ws lr d0 of
            Nothing -> Nothing
            Just (HoldsSizeLe h) -> Just (HoldsExtLe (NatInfLEFin h))
    SO_FinUnpackLe d0 -> case ev of
        SOrdFinUnpackLe e -> case checkSizeOrdSound sig rt e ws lr d0 of
            Nothing -> Nothing
            Just (HoldsExtLe (NatInfLEFin h)) -> Just (HoldsSizeLe h)
    SO_FinLt d0 -> case ev of
        SOrdFinLt e -> case checkSizeOrdSound sig rt e ws lr d0 of
            Nothing -> Nothing
            Just (HoldsSizeLt h) -> Just (HoldsExtLt (NatInfLTFin h))
    SO_FinUnpackLt d0 -> case ev of
        SOrdFinUnpackLt e -> case checkSizeOrdSound sig rt e ws lr d0 of
            Nothing -> Nothing
            Just (HoldsExtLt (NatInfLTFin h)) -> Just (HoldsSizeLt h)
    SO_ExtLtToLe d0 -> case ev of
        SOrdExtLtToLe e -> case checkSizeOrdSound sig rt e ws lr d0 of
            Nothing -> Nothing
            Just (HoldsExtLt h) -> Just (HoldsExtLe (natInfLTToLE h))
    SO_ExtUpLe d0 -> case ev of
        SOrdExtUpLe e -> case checkSizeOrdSound sig rt e ws lr d0 of
            Nothing -> Nothing
            Just (HoldsExtLe h) -> case h of
                NatInfLEFin h' -> Just (HoldsExtLt (NatInfLTFin h'))
                NatInfLEInfty -> Just (HoldsExtLt NatInfLTInfty)
    SO_ExtLtToUpLe d0 -> case ev of
        SOrdExtLtToUpLe e -> case checkSizeOrdSound sig rt e ws lr d0 of
            Nothing -> Nothing
            Just (HoldsExtLt h) -> case h of
                NatInfLTFin h' -> Just (HoldsExtLe (NatInfLEFin h'))
                NatInfLTInfty -> Just (HoldsExtLe NatInfLEInfty)
    SO_ExtMaxLubLe d1 d2 -> case ev of
        SOrdExtMaxLubLe e1 e2 -> case checkSizeOrdSound sig rt e1 ws lr d1 of
            Nothing -> Nothing
            Just (HoldsExtLe h1) -> case checkSizeOrdSound sig rt e2 ws lr d2 of
                Nothing -> Nothing
                Just (HoldsExtLe h2) -> Just (HoldsExtLe (extMaxLub h1 h2))

-- | Corollary: @Size0 <# Size0@ is uninhabited.
size0NotLtSize0 ::
    forall sig.
    foreach (ev :: SizeOrdEv) ->
    SizeOrdHas sig [] ev (TSizeLt SortSize TSize0 TSize0) ->
    CastFreeSizeOrd ev ->
    Void
size0NotLtSize0 ev d cf =
    case sizeOrdSound ev d cf of
        HoldsSizeLt h -> notLtZero h

-- | Corollary: @Infty <=# Fin i@ is uninhabited.
inftyNotLeFin ::
    forall sig i.
    foreach (ev :: SizeOrdEv) ->
    SizeOrdHas sig [] ev (TSizeLe SortExtSize TSizeInfty (TSizeFin i)) ->
    CastFreeSizeOrd ev ->
    Void
inftyNotLeFin ev d cf =
    case sizeOrdSound ev d cf of
        HoldsExtLe h -> case h of {}

--------------------------------------------------------------------------------
-- In-kernel SizeVariance inference on Core Sig
--------------------------------------------------------------------------------

-- | Whether a Core parameter kind is a size parameter (@KTy TSize@ or @KTy TExtSize@).
isSizeParamKind :: Kind -> Bool
isSizeParamKind (KTy TSize) = True
isSizeParamKind (KTy TExtSize) = True
isSizeParamKind _ = False

-- | Compute the 'Polarity' of a size variable @x@ inside a Core type.
tySizePolarity :: Nat -> Ty -> Polarity
tySizePolarity x (TVar y) = case eqNat x y of
    True -> Pos
    False -> Irr
tySizePolarity _ (TCon _) = Irr
tySizePolarity _ (TPrim _) = Irr
tySizePolarity x (TSolo a) = tySizePolarity x a
tySizePolarity _ TMatchability = Irr
tySizePolarity _ TMultiplicity = Irr
tySizePolarity _ TMultOne = Irr
tySizePolarity _ TMultMany = Irr
tySizePolarity _ (TMultMul _ _) = Irr
tySizePolarity _ TSize = Irr
tySizePolarity _ TExtSize = Irr
tySizePolarity _ TSize0 = Irr
tySizePolarity x (TSizeUp i) = tySizePolarity x i
tySizePolarity x (TSizeMax i j) = joinPol (tySizePolarity x i) (tySizePolarity x j)
tySizePolarity x (TSizeFin i) = tySizePolarity x i
tySizePolarity _ TSizeInfty = Irr
tySizePolarity x (TSizeLt _ l r) = joinPol (flipPol (tySizePolarity x l)) (tySizePolarity x r)
tySizePolarity x (TSizeLe _ l r) = joinPol (flipPol (tySizePolarity x l)) (tySizePolarity x r)
tySizePolarity x (TSizeSub a b) = joinPol (flipPol (tySizePolarity x a)) (tySizePolarity x b)
tySizePolarity x (TDelayed _ i f) = joinPol (flipPol (tySizePolarity x i)) (tySizePolarity x f)
tySizePolarity x (TSizeArr p b) = joinPol (flipPol (tySizePolarity x p)) (tySizePolarity x b)
tySizePolarity x (TArr _ _ _ a b) = joinPol (flipPol (tySizePolarity x a)) (tySizePolarity x b)
tySizePolarity x (TPi _ _ _ a b) = joinPol (flipPol (tySizePolarity x a)) (tySizePolarity (Succ x) b)
tySizePolarity x (TAll _ _ _ b) = tySizePolarity (Succ x) b
tySizePolarity x (TCoArr t1 t2 b) = joinPol (invarIfUsed (joinPol (tySizePolarity x t1) (tySizePolarity x t2))) (tySizePolarity (Succ x) b)
tySizePolarity x (TCoArrR t1 t2 b) = joinPol (invarIfUsed (joinPol (tySizePolarity x t1) (tySizePolarity x t2))) (tySizePolarity (Succ x) b)
tySizePolarity x (TExists _ _ b) = tySizePolarity (Succ x) b
tySizePolarity x (TApp f a) = joinPol (tySizePolarity x f) (invarIfUsed (tySizePolarity x a))
tySizePolarity x (TCApp f _) = tySizePolarity x f
tySizePolarity _ (TPro _ _ _ _) = Irr
tySizePolarity x (TCast t _) = tySizePolarity x t
tySizePolarity _ (TTm _) = Irr
tySizePolarity _ (THidden _) = Irr
tySizePolarity x (TFam _ ts) = invarIfUsed (tysSizePolarity x ts)

invarIfUsed :: Polarity -> Polarity
invarIfUsed Irr = Irr
invarIfUsed _ = Inv

tysSizePolarity :: Nat -> List Ty -> Polarity
tysSizePolarity _ [] = Irr
tysSizePolarity x (t : ts) = joinPol (tySizePolarity x t) (tysSizePolarity x ts)

-- | Compute the polarity contribution of a constructor slot list for size parameter @x@.
slotSizePolarity :: Nat -> List Slot -> Polarity
slotSizePolarity _ [] = Irr
slotSizePolarity x (SEx _ : slots) = slotSizePolarity (Succ x) slots
slotSizePolarity x (SEq (MkEqn l r) : slots) =
    joinPol (invarIfUsed (joinPol (tySizePolarity x l) (tySizePolarity x r))) (slotSizePolarity (Succ x) slots)
slotSizePolarity x (SEqR (MkEqn l r) : slots) =
    joinPol (invarIfUsed (joinPol (tySizePolarity x l) (tySizePolarity x r))) (slotSizePolarity (Succ x) slots)
slotSizePolarity x (SPrimField _ : slots) = slotSizePolarity x slots
slotSizePolarity x (SSizeOrd _ _ l r : slots) =
    joinPol (joinPol (flipPol (tySizePolarity x l)) (tySizePolarity x r)) (slotSizePolarity (Succ x) slots)
slotSizePolarity x (SField _ f : slots) =
    joinPol (tySizePolarity x f) (slotSizePolarity (Succ x) slots)

-- | Polarity of parameter @x@ in a single constructor.
conSizePolarity :: Nat -> Con -> Polarity
conSizePolarity x (MkCon slots) = slotSizePolarity x slots

-- | Polarity of parameter @x@ across all constructors of a declaration.
consSizePolarity :: Nat -> List Con -> Polarity
consSizePolarity _ [] = Irr
consSizePolarity x (c : cs) = joinPol (conSizePolarity x c) (consSizePolarity x cs)

-- | Infer the 'Polarity' of each parameter of a Core 'Decl' ('MkDecl' or 'MkCoDecl').
declSizeVariances :: Decl -> List Polarity
declSizeVariances (MkDecl ks cs) = paramVariances ks (lenKinds ks) cs
declSizeVariances (MkCoDecl ks cs) = paramVariances ks (lenKinds ks) cs
declSizeVariances (MkNewDecl ks _) = unusedFor ks
declSizeVariances (MkFamilyDecl ks _ _) = unusedFor ks

lenKinds :: List Kind -> Nat
lenKinds [] = Zero
lenKinds (_ : ks) = Succ (lenKinds ks)

unusedFor :: List Kind -> List Polarity
unusedFor [] = []
unusedFor (_ : ks) = Irr : unusedFor ks

paramVariances :: List Kind -> Nat -> List Con -> List Polarity
paramVariances [] _ _ = []
paramVariances (k : ks) (Succ n) cs =
    let p = case isSizeParamKind k of
            True -> consSizePolarity n cs
            False -> Irr
     in p : paramVariances ks n cs
paramVariances (_ : _) Zero _ = []
