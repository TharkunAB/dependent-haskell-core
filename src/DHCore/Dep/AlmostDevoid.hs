{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The syntactic "almost devoid" predicate for nominal and representational
coercions, indexed by a Boolean mask of forbidden coercion variable indices.

See Note [Almost-devoid coercion predicate].
-}
module DHCore.Dep.AlmostDevoid (
    lookupMask (..),
    orBool (..),
    orMask (..),
    insertMask (..),
    insertMaskWith (..),
    deleteMask (..),
    DevoidCo (..),
    DevoidCos (..),
    DevoidKCo (..),
    DevoidRCo (..),
    DevoidRArg (..),
    DevoidRArgs (..),
    AlmostDevoidZero,
    AlmostDevoidKZero,
    AllFalseMask (..),
    devoidAllFalse,
    devoidKAllFalse,
    devoidRAllFalse,
    devoidEmpty,
    devoidCosEmpty,
    devoidKEmpty,
    devoidREmpty,
    devoidRArgEmpty,
    devoidRArgsEmpty,
    devoidUnion,
    devoidCosUnion,
    devoidKUnion,
    devoidRUnion,
    devoidRArgUnion,
    devoidRArgsUnion,
    devoidShift,
    devoidCosShift,
    devoidKShift,
    devoidRShift,
    devoidRArgShift,
    devoidRArgsShift,
    devoidShiftWith,
    devoidCosShiftWith,
    devoidKShiftWith,
    devoidRShiftWith,
    devoidRArgShiftWith,
    devoidRArgsShiftWith,
    devoidUnshift,
    devoidCosUnshift,
    devoidKUnshift,
    devoidRUnshift,
    devoidRArgUnshift,
    devoidRArgsUnshift,
    replCoShift,
    replRCoShift,
    devoidSubst,
    devoidCosSubst,
    devoidKSubst,
    devoidRSubst,
    devoidRArgSubst,
    devoidRArgsSubst,
    devoidDec,
    devoidCosDec,
    devoidKDec,
    devoidRDec,
    devoidRArgDec,
    devoidRArgsDec,
) where

import Control.Monad.Chain.Dependent ((>>=?))
import DHCore.Dep.Syntax (
    Co (..),
    KCo (..),
    RArg (..),
    RCo (..),
    Repl (..),
    replCo (..),
    replRCo (..),
    shiftCo (..),
    shiftCos (..),
    shiftKCo (..),
    shiftRArg (..),
    shiftRArgs (..),
    shiftRCo (..),
    shiftRepl (..),
    substCo (..),
    substCoVar (..),
    substCos (..),
    substKCo (..),
    substRArg (..),
    substRArgs (..),
    substRCo (..),
    substRCoVar (..),
 )
import DHCore.Type (shiftVar (..), thick (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Almost-devoid coercion predicate]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Pico's rule Co_PiCo (Eisenberg's thesis, Figure 5.9, page 109) requires its
body coercion @b@ to be almost devoid of the bound coercion variable @c@
(@c #̃ b@, Section 5.8.5.2, page 110). A coercion is almost devoid of @c@ when
@c@ does not occur in any coercion position of @b@, including inside the
coercion argument of 'CoGRefl' or 'CoGReflFun' (Section 5.10.5.2, page 128).
Occurrences of @c@ inside types and expressions embedded in @b@ (for example
the type argument of 'CoRefl' or 'CoGRefl') are permitted, because erasure
replaces coercion arguments in types with a constant bullet and drops casts in
expressions.

We index the predicate by a Boolean mask @m :: List Bool@ of forbidden de
Bruijn coercion variable indices (@True@ forbids index @x@; indices past the
end of the mask are allowed). This single first-order predicate serves both:

  * 'AlmostDevoidZero' (@DevoidCo (True : []) b@), the syntactic premise of
    'CCoArr' (Pico's @c #̃ b@ at de Bruijn index 0); and
  * 'AllAlmostDevoid' (@DevoidCo (coerMask g) co@ in "DHCore.Dep.Context"),
    the generalized hypothesis of 'completeN' and 'completeR' in
    "DHCore.Dep.Complete".

Under 'CCoArr', combining @DevoidCo (True : []) b@ with
@DevoidCo (False : coerMask g) b@ via 'devoidUnion' produces
@DevoidCo (True : coerMask g) b = DevoidCo (coerMask (ECoer t1 s1 : g)) b@
definitionally, so completeness enters 'CCoArr' bodies without weakening
consistency.
-}

-- | Read whether de Bruijn index @x@ is forbidden by the mask @m@.
lookupMask :: List Bool -> Nat -> Bool
lookupMask [] _ = False
lookupMask (b : _) Zero = b
lookupMask (_ : m) (Succ x) = lookupMask m x

-- | Boolean disjunction for combining two masks.
orBool :: Bool -> Bool -> Bool
orBool True _ = True
orBool False b = b

-- | Pointwise union of two masks.
orMask :: List Bool -> List Bool -> List Bool
orMask [] m = m
orMask m [] = m
orMask (b1 : m1) (b2 : m2) = orBool b1 b2 : orMask m1 m2

{- | Insert an allowed (@False@) slot at position @c@ into a non-empty mask.
An empty mask stays empty, so @insertMask (Succ c) [True] = [True]@
definitionally.
-}
insertMask :: Nat -> List Bool -> List Bool
insertMask _ [] = []
insertMask Zero m = False : m
insertMask (Succ c) (b : m) = b : insertMask c m

{- | Insert a chosen flag @b@ at position @c@ into a mask. At @Zero@,
@insertMaskWith b Zero m = b : m@ even when @m@ is empty.
-}
insertMaskWith :: Bool -> Nat -> List Bool -> List Bool
insertMaskWith b Zero m = b : m
insertMaskWith _ (Succ _) [] = []
insertMaskWith b (Succ c) (h : m) = h : insertMaskWith b c m

-- | Remove position @c@ from a mask.
deleteMask :: Nat -> List Bool -> List Bool
deleteMask _ [] = []
deleteMask Zero (_ : m) = m
deleteMask (Succ c) (b : m) = b : deleteMask c m

-- | Witness that a nominal coercion uses no coercion variable marked @True@ in @m@.
type DevoidCo :: List Bool -> Co -> Type
data DevoidCo m co where
    DCVar :: lookupMask m x :~: False -> DevoidCo m (CoVar x)
    DCRefl :: DevoidCo m (CoRefl t)
    DCSym :: DevoidCo m co -> DevoidCo m (CoSym co)
    DCTrans :: DevoidCo m c1 -> DevoidCo m c2 -> DevoidCo m (CoTrans c1 c2)
    DCCon :: DevoidCos m cs -> DevoidCo m (CoCon d cs)
    DCFamily :: DevoidCo m (CoFamily f i ts as)
    DCFamilyCong :: DevoidCos m cs -> DevoidCo m (CoFamilyCong f cs)
    DCApp :: DevoidCo m c1 -> DevoidCo m c2 -> DevoidCo m (CoApp c1 c2)
    DCCApp :: DevoidCo m c0 -> DevoidCo m c1 -> DevoidCo m c2 -> DevoidCo m (CoCApp c0 c1 c2)
    DCAppL :: DevoidCo m co -> DevoidCo m (CoAppL co)
    DCAppR :: DevoidCo m co -> DevoidCo m (CoAppR co)
    DCPro :: DevoidCos m cs -> DevoidCo m (CoPro d i ts cs)
    DCStep :: DevoidCo m (CoStep e e')
    DCNth :: DevoidCo m co -> DevoidCo m (CoNth k co)
    DCCall :: DevoidCos m cs -> DevoidCo m (CoCall f cs)
    DCCase :: DevoidCo m r -> DevoidCo m s -> DevoidCos m ks -> DevoidCo m (CoCase q r s ks)
    DCCaseR :: DevoidCo m i -> DevoidCo m k1 -> DevoidCo m k2 -> DevoidCo m r -> DevoidCo m s -> DevoidCos m ks -> DevoidCo m (CoCaseR q i k1 k2 r s ks)
    DCFieldR :: DevoidRArgs m kos -> DevoidRCo m rco -> DevoidCo m (CoFieldR j k xs kos es rco)
    DCCoArrL :: DevoidRCo m rco -> DevoidCo m (CoCoArrL rco)
    DCCoArrR :: DevoidRCo m rco -> DevoidCo m (CoCoArrR rco)
    DCKindDom :: DevoidKCo m kco -> DevoidCo m (CoKindDom kco)
    DCMultMul :: DevoidCo m c1 -> DevoidCo m c2 -> DevoidCo m (CoMultMul c1 c2)
    DCSelMult :: DevoidCo m co -> DevoidCo m (CoSelMult co)
    DCSelMultR :: DevoidRCo m rco -> DevoidCo m (CoSelMultR rco)
    DCArr :: DevoidCo m cpi -> DevoidCo m c1 -> DevoidCo m c2 -> DevoidCo m (CoArr tm mf cpi c1 c2)
    DCAll :: DevoidCo (False : m) c -> DevoidCo m (CoAll tm mf k c)
    DCAllD :: DevoidCo m cm -> DevoidKCo m kco -> DevoidCo (False : m) cb -> DevoidCo m (CoAllD tm cm kco cb)
    DCExists :: DevoidCo m c -> DevoidCo m (CoExists flag c)
    DCPi :: DevoidCo (False : m) c -> DevoidCo m (CoPi tm vl vr mp a c)
    DCPiD :: DevoidCo m cpi -> DevoidCo m c1 -> DevoidCo (False : m) c2 -> DevoidCo m (CoPiD tm vl vr cpi c1 c2)
    DCCoArr :: DevoidCo m e1 -> DevoidCo m e2 -> DevoidCo (False : m) b -> DevoidCo m (CoCoArr e1 e2 b)
    DCPiDom :: DevoidCo m co -> DevoidCo m (CoPiDom co)
    DCDom :: DevoidCo m co -> DevoidCo m (CoDom co)
    DCCod :: DevoidCo m co -> DevoidCo m (CoCod co)
    DCInst :: DevoidCo m co -> DevoidCo m arg -> DevoidCo m (CoInst co arg)
    DCInstR :: DevoidCo m co -> DevoidCo m arg -> DevoidCo m (CoInstR co arg)
    DCCoInst :: DevoidCo m co -> DevoidCo m c1 -> DevoidCo m c2 -> DevoidCo m (CoCoInst co c1 c2)
    DCGRefl :: DevoidCo m co -> DevoidCo m (CoGRefl t co)
    DCGReflFun :: DevoidKCo m kco -> DevoidCo m (CoGReflFun h kco)
    DCLam :: DevoidCo m ca -> DevoidCo (False : m) cb -> DevoidCo m (CoLam tm mp ca cb)
    DCLamR :: DevoidCo m ca -> DevoidCo (False : m) cb -> DevoidCo m (CoLamR tm vl vr mp ca cb)
    DCTLam :: DevoidKCo m kco -> DevoidCo (False : m) cb -> DevoidCo m (CoTLam tm kco cb)
    DCCoLam :: DevoidCo m e1 -> DevoidCo m e2 -> DevoidCo (False : m) cb -> DevoidCo m (CoCoLam e1 e2 cb)
    DCFix :: DevoidCo m ca -> DevoidCo (False : m) cb -> DevoidCo m (CoFix ca cb)
    DCLet :: DevoidCo m ca -> DevoidCo m ce -> DevoidCo (False : m) cb -> DevoidCo m (CoLet mp ca ce cb)
    DCAbsurd :: DevoidCo m r -> DevoidCo m c1 -> DevoidCo m c2 -> DevoidCo m (CoAbsurd r c1 c2)
    DCSizeUp :: DevoidCo m co -> DevoidCo m (CoSizeUp co)
    DCSizeUpDom :: DevoidCo m co -> DevoidCo m (CoSizeUpDom co)
    DCSizeMax :: DevoidCo m c1 -> DevoidCo m c2 -> DevoidCo m (CoSizeMax c1 c2)
    DCSizeFin :: DevoidCo m co -> DevoidCo m (CoSizeFin co)
    DCSizeFinDom :: DevoidCo m co -> DevoidCo m (CoSizeFinDom co)
    DCSizeLt :: DevoidCo m c1 -> DevoidCo m c2 -> DevoidCo m (CoSizeLt s c1 c2)
    DCSizeLe :: DevoidCo m c1 -> DevoidCo m c2 -> DevoidCo m (CoSizeLe s c1 c2)
    DCSizeOrdL :: DevoidCo m co -> DevoidCo m (CoSizeOrdL co)
    DCSizeOrdR :: DevoidCo m co -> DevoidCo m (CoSizeOrdR co)
    DCSizeSub :: DevoidCo m c1 -> DevoidCo m c2 -> DevoidCo m (CoSizeSub c1 c2)
    DCSizeSubL :: DevoidCo m co -> DevoidCo m (CoSizeSubL co)
    DCSizeSubR :: DevoidCo m co -> DevoidCo m (CoSizeSubR co)
    DCDelayed :: DevoidCo m c1 -> DevoidCo m c2 -> DevoidCo m (CoDelayed s c1 c2)
    DCDelayedSize :: DevoidRCo m rco -> DevoidCo m (CoDelayedSize rco)
    DCDelayedFn :: DevoidRCo m rco -> DevoidCo m (CoDelayedFn rco)
    DCSizeArr :: DevoidCo m c1 -> DevoidCo m c2 -> DevoidCo m (CoSizeArr c1 c2)
    DCSizeArrDom :: DevoidRCo m rco -> DevoidCo m (CoSizeArrDom rco)
    DCSizeArrCod :: DevoidCo m co -> DevoidCo m (CoSizeArrCod co)

-- | 'DevoidCo' on each coercion of a list.
type DevoidCos :: List Bool -> List Co -> Type
data DevoidCos m cs where
    DCsNil :: DevoidCos m []
    DCsCons :: DevoidCo m co -> DevoidCos m cs -> DevoidCos m (co : cs)

-- | Witness that a kind coercion uses no coercion variable marked @True@ in @m@.
type DevoidKCo :: List Bool -> KCo -> Type
data DevoidKCo m kco where
    DKCRefl :: DevoidKCo m (KCoRefl k)
    DKCSym :: DevoidKCo m kc -> DevoidKCo m (KCoSym kc)
    DKCTrans :: DevoidKCo m kc1 -> DevoidKCo m kc2 -> DevoidKCo m (KCoTrans kc1 kc2)
    DKCTy :: DevoidCo m co -> DevoidKCo m (KCoTy co)
    DKCFun :: DevoidCo m cm -> DevoidKCo m kc1 -> DevoidKCo (False : m) kc2 -> DevoidKCo m (KCoFunK cm kc1 kc2)
    DKCCoFun :: DevoidCo m e1 -> DevoidCo m e2 -> DevoidKCo (False : m) kc -> DevoidKCo m (KCoCoFun e1 e2 kc)
    DKCAllDom :: DevoidRCo m rco -> DevoidKCo m (KCoAllDom rco)

-- | Witness that a representational coercion uses no coercion variable marked @True@ in @m@.
type DevoidRCo :: List Bool -> RCo -> Type
data DevoidRCo m rco where
    DRCVar :: lookupMask m x :~: False -> DevoidRCo m (RCoVar x)
    DRCRefl :: DevoidRCo m (RCoRefl t)
    DRCPackPush :: DevoidRCo m rco -> DevoidRCo m (RCoPackPush t1 t2 e rco)
    DRCReplay :: DevoidRCo m (RCoReplay t1 t2 e1 e2)
    DRCSym :: DevoidRCo m rco -> DevoidRCo m (RCoSym rco)
    DRCTrans :: DevoidRCo m r1 -> DevoidRCo m r2 -> DevoidRCo m (RCoTrans r1 r2)
    DRCSub :: DevoidCo m co -> DevoidRCo m (RCoSub co)
    DRCNew :: DevoidRCo m (RCoNew d ts)
    DRCArr :: DevoidCo m cpi -> DevoidRCo m r1 -> DevoidRCo m r2 -> DevoidRCo m (RCoArr tm mf cpi r1 r2)
    DRCAll :: DevoidRCo (False : m) r -> DevoidRCo m (RCoAll tm mf k r)
    DRCAllD :: DevoidCo m cm -> DevoidKCo m kco -> DevoidRCo (False : m) r -> DevoidRCo m (RCoAllD tm cm kco r)
    DRCExists :: DevoidRCo m r -> DevoidRCo m (RCoExists flag r)
    DRCPi :: DevoidRCo (False : m) r -> DevoidRCo m (RCoPi tm vl vr mp a r)
    DRCPiD :: DevoidCo m cpi -> DevoidCo m c1 -> DevoidRCo (False : m) r2 -> DevoidRCo m (RCoPiD tm vl vr cpi c1 r2)
    DRCCon :: DevoidRArgs m rargs -> DevoidRCo m (RCoCon d rargs)
    DRCApp :: DevoidRCo m rco -> DevoidCo m co -> DevoidRCo m (RCoApp rco co)
    DRCDom :: DevoidRCo m rco -> DevoidRCo m (RCoDom rco)
    DRCCod :: DevoidRCo m rco -> DevoidRCo m (RCoCod rco)
    DRCInst :: DevoidRCo m rco -> DevoidRCo m (RCoInst rco t)
    DRCInstK :: DevoidRCo m rco -> DevoidRCo m (RCoInstK rco t)
    DRCInstArr :: DevoidRCo m rco -> DevoidRCo m (RCoInstArr rco t)
    DRCPiDom :: DevoidRCo m rco -> DevoidRCo m (RCoPiDom rco)
    DRCFunDom :: DevoidRCo m rco -> DevoidRCo m (RCoFunDom rco)
    DRCFunInst :: DevoidRCo m rco -> DevoidRCo m (RCoFunInst rco e)
    DRCInstR :: DevoidRCo m rco -> DevoidRCo m (RCoInstR rco e)
    DRCCoInst :: DevoidRCo m rco -> DevoidCo m co -> DevoidRCo m (RCoCoInst rco co)
    DRCRCoArrL :: DevoidRCo m rco -> DevoidRCo m (RCoRCoArrL rco)
    DRCRCoArrR :: DevoidRCo m rco -> DevoidRCo m (RCoRCoArrR rco)
    DRCRCoInst :: DevoidRCo m rco -> DevoidRCo m r2 -> DevoidRCo m (RCoRCoInst rco r2)
    DRCField :: DevoidRArgs m kos -> DevoidRCo m rco -> DevoidRCo m (RCoField j k xs kos es rco)
    DRCSizeArr :: DevoidCo m c1 -> DevoidRCo m r2 -> DevoidRCo m (RCoSizeArr c1 r2)
    DRCSizeArrCod :: DevoidRCo m rco -> DevoidRCo m (RCoSizeArrCod rco)

-- | 'DevoidCo' / 'DevoidRCo' on one role-tagged argument.
type DevoidRArg :: List Bool -> RArg -> Type
data DevoidRArg m rarg where
    DRANom :: DevoidCo m co -> DevoidRArg m (RANom co)
    DRARep :: DevoidRCo m rco -> DevoidRArg m (RARep rco)
    DRAPhant :: DevoidRArg m (RAPhant t1 t2)
    DRASizeOrd :: DevoidRArg m (RASizeOrd ev)
    DRASizeSub :: DevoidRArg m (RASizeSub ev)

-- | 'DevoidRArg' on each argument of a list.
type DevoidRArgs :: List Bool -> List RArg -> Type
data DevoidRArgs m rargs where
    DRAsNil :: DevoidRArgs m []
    DRAsCons :: DevoidRArg m rarg -> DevoidRArgs m rargs -> DevoidRArgs m (rarg : rargs)

-- | Pico's @c #̃ co@ at de Bruijn index 0.
type AlmostDevoidZero co = DevoidCo (True : []) co

-- | Pico's @c #̃ kco@ at de Bruijn index 0.
type AlmostDevoidKZero kco = DevoidKCo (True : []) kco

-- | A lookup in an all-false mask is 'False'.
lookupMaskAllFalse :: foreach (m :: List Bool) (x :: Nat) -> AllFalseMask m -> lookupMask m x :~: False
lookupMaskAllFalse [] _ AFNil = Refl
lookupMaskAllFalse (False : _) Zero (AFCons _) = Refl
lookupMaskAllFalse (False : m) (Succ x) (AFCons af) = lookupMaskAllFalse m x af

-- | Witness that every entry of a mask is 'False'.
type AllFalseMask :: List Bool -> Type
data AllFalseMask m where
    AFNil :: AllFalseMask []
    AFCons :: AllFalseMask m -> AllFalseMask (False : m)

-- | Every nominal coercion is devoid of an all-false mask.
devoidAllFalse :: foreach (m :: List Bool) (co :: Co) -> AllFalseMask m -> DevoidCo m co
devoidAllFalse m (CoVar x) af = DCVar (lookupMaskAllFalse m x af)
devoidAllFalse _ (CoRefl _) _ = DCRefl
devoidAllFalse m (CoSym co) af = DCSym (devoidAllFalse m co af)
devoidAllFalse m (CoTrans c1 c2) af = DCTrans (devoidAllFalse m c1 af) (devoidAllFalse m c2 af)
devoidAllFalse m (CoCon _ cs) af = DCCon (devoidCosAllFalse m cs af)
devoidAllFalse _ (CoFamily _ _ _ _) _ = DCFamily
devoidAllFalse m (CoFamilyCong _ cs) af = DCFamilyCong (devoidCosAllFalse m cs af)
devoidAllFalse m (CoApp c1 c2) af = DCApp (devoidAllFalse m c1 af) (devoidAllFalse m c2 af)
devoidAllFalse m (CoCApp c0 c1 c2) af = DCCApp (devoidAllFalse m c0 af) (devoidAllFalse m c1 af) (devoidAllFalse m c2 af)
devoidAllFalse m (CoAppL co) af = DCAppL (devoidAllFalse m co af)
devoidAllFalse m (CoAppR co) af = DCAppR (devoidAllFalse m co af)
devoidAllFalse m (CoPro _ _ _ cs) af = DCPro (devoidCosAllFalse m cs af)
devoidAllFalse _ (CoStep _ _) _ = DCStep
devoidAllFalse m (CoNth _ co) af = DCNth (devoidAllFalse m co af)
devoidAllFalse m (CoCall _ cs) af = DCCall (devoidCosAllFalse m cs af)
devoidAllFalse m (CoCase _ r s ks) af = DCCase (devoidAllFalse m r af) (devoidAllFalse m s af) (devoidCosAllFalse m ks af)
devoidAllFalse m (CoCaseR _ i k1 k2 r s ks) af =
    DCCaseR
        (devoidAllFalse m i af)
        (devoidAllFalse m k1 af)
        (devoidAllFalse m k2 af)
        (devoidAllFalse m r af)
        (devoidAllFalse m s af)
        (devoidCosAllFalse m ks af)
devoidAllFalse m (CoFieldR _ _ _ kos _ rco) af = DCFieldR (devoidRArgsAllFalse m kos af) (devoidRAllFalse m rco af)
devoidAllFalse m (CoCoArrL rco) af = DCCoArrL (devoidRAllFalse m rco af)
devoidAllFalse m (CoCoArrR rco) af = DCCoArrR (devoidRAllFalse m rco af)
devoidAllFalse m (CoKindDom kco) af = DCKindDom (devoidKAllFalse m kco af)
devoidAllFalse m (CoMultMul c1 c2) af = DCMultMul (devoidAllFalse m c1 af) (devoidAllFalse m c2 af)
devoidAllFalse m (CoSelMult co) af = DCSelMult (devoidAllFalse m co af)
devoidAllFalse m (CoSelMultR rco) af = DCSelMultR (devoidRAllFalse m rco af)
devoidAllFalse m (CoArr _ _ cpi c1 c2) af = DCArr (devoidAllFalse m cpi af) (devoidAllFalse m c1 af) (devoidAllFalse m c2 af)
devoidAllFalse m (CoAll _ _ _ c) af = DCAll (devoidAllFalse (False : m) c (AFCons af))
devoidAllFalse m (CoAllD _ cm kco cb) af =
    DCAllD (devoidAllFalse m cm af) (devoidKAllFalse m kco af) (devoidAllFalse (False : m) cb (AFCons af))
devoidAllFalse m (CoExists _ c) af = DCExists (devoidAllFalse m c af)
devoidAllFalse m (CoPi _ _ _ _ _ c) af = DCPi (devoidAllFalse (False : m) c (AFCons af))
devoidAllFalse m (CoPiD _ _ _ cpi c1 c2) af = DCPiD (devoidAllFalse m cpi af) (devoidAllFalse m c1 af) (devoidAllFalse (False : m) c2 (AFCons af))
devoidAllFalse m (CoCoArr e1 e2 b) af = DCCoArr (devoidAllFalse m e1 af) (devoidAllFalse m e2 af) (devoidAllFalse (False : m) b (AFCons af))
devoidAllFalse m (CoPiDom co) af = DCPiDom (devoidAllFalse m co af)
devoidAllFalse m (CoDom co) af = DCDom (devoidAllFalse m co af)
devoidAllFalse m (CoCod co) af = DCCod (devoidAllFalse m co af)
devoidAllFalse m (CoInst co arg) af = DCInst (devoidAllFalse m co af) (devoidAllFalse m arg af)
devoidAllFalse m (CoInstR co arg) af = DCInstR (devoidAllFalse m co af) (devoidAllFalse m arg af)
devoidAllFalse m (CoCoInst co c1 c2) af = DCCoInst (devoidAllFalse m co af) (devoidAllFalse m c1 af) (devoidAllFalse m c2 af)
devoidAllFalse m (CoGRefl _ co) af = DCGRefl (devoidAllFalse m co af)
devoidAllFalse m (CoGReflFun _ kco) af = DCGReflFun (devoidKAllFalse m kco af)
devoidAllFalse m (CoLam _ _ ca cb) af = DCLam (devoidAllFalse m ca af) (devoidAllFalse (False : m) cb (AFCons af))
devoidAllFalse m (CoLamR _ _ _ _ ca cb) af = DCLamR (devoidAllFalse m ca af) (devoidAllFalse (False : m) cb (AFCons af))
devoidAllFalse m (CoTLam _ kco cb) af = DCTLam (devoidKAllFalse m kco af) (devoidAllFalse (False : m) cb (AFCons af))
devoidAllFalse m (CoCoLam e1 e2 cb) af = DCCoLam (devoidAllFalse m e1 af) (devoidAllFalse m e2 af) (devoidAllFalse (False : m) cb (AFCons af))
devoidAllFalse m (CoFix ca cb) af = DCFix (devoidAllFalse m ca af) (devoidAllFalse (False : m) cb (AFCons af))
devoidAllFalse m (CoLet _ ca ce cb) af = DCLet (devoidAllFalse m ca af) (devoidAllFalse m ce af) (devoidAllFalse (False : m) cb (AFCons af))
devoidAllFalse m (CoAbsurd r c1 c2) af = DCAbsurd (devoidAllFalse m r af) (devoidAllFalse m c1 af) (devoidAllFalse m c2 af)
devoidAllFalse m (CoSizeUp co) af = DCSizeUp (devoidAllFalse m co af)
devoidAllFalse m (CoSizeUpDom co) af = DCSizeUpDom (devoidAllFalse m co af)
devoidAllFalse m (CoSizeMax c1 c2) af = DCSizeMax (devoidAllFalse m c1 af) (devoidAllFalse m c2 af)
devoidAllFalse m (CoSizeFin co) af = DCSizeFin (devoidAllFalse m co af)
devoidAllFalse m (CoSizeFinDom co) af = DCSizeFinDom (devoidAllFalse m co af)
devoidAllFalse m (CoSizeLt _ c1 c2) af = DCSizeLt (devoidAllFalse m c1 af) (devoidAllFalse m c2 af)
devoidAllFalse m (CoSizeLe _ c1 c2) af = DCSizeLe (devoidAllFalse m c1 af) (devoidAllFalse m c2 af)
devoidAllFalse m (CoSizeOrdL co) af = DCSizeOrdL (devoidAllFalse m co af)
devoidAllFalse m (CoSizeOrdR co) af = DCSizeOrdR (devoidAllFalse m co af)
devoidAllFalse m (CoSizeSub c1 c2) af = DCSizeSub (devoidAllFalse m c1 af) (devoidAllFalse m c2 af)
devoidAllFalse m (CoSizeSubL co) af = DCSizeSubL (devoidAllFalse m co af)
devoidAllFalse m (CoSizeSubR co) af = DCSizeSubR (devoidAllFalse m co af)
devoidAllFalse m (CoDelayed _ c1 c2) af = DCDelayed (devoidAllFalse m c1 af) (devoidAllFalse m c2 af)
devoidAllFalse m (CoDelayedSize rco) af = DCDelayedSize (devoidRAllFalse m rco af)
devoidAllFalse m (CoDelayedFn rco) af = DCDelayedFn (devoidRAllFalse m rco af)
devoidAllFalse m (CoSizeArr c1 c2) af = DCSizeArr (devoidAllFalse m c1 af) (devoidAllFalse m c2 af)
devoidAllFalse m (CoSizeArrDom rco) af = DCSizeArrDom (devoidRAllFalse m rco af)
devoidAllFalse m (CoSizeArrCod co) af = DCSizeArrCod (devoidAllFalse m co af)

-- | Every coercion list is devoid of an all-false mask.
devoidCosAllFalse :: foreach (m :: List Bool) (cs :: List Co) -> AllFalseMask m -> DevoidCos m cs
devoidCosAllFalse _ [] _ = DCsNil
devoidCosAllFalse m (co : cs) af = DCsCons (devoidAllFalse m co af) (devoidCosAllFalse m cs af)

-- | Every kind coercion is devoid of an all-false mask.
devoidKAllFalse :: foreach (m :: List Bool) (kco :: KCo) -> AllFalseMask m -> DevoidKCo m kco
devoidKAllFalse _ (KCoRefl _) _ = DKCRefl
devoidKAllFalse m (KCoSym kc) af = DKCSym (devoidKAllFalse m kc af)
devoidKAllFalse m (KCoTrans kc1 kc2) af = DKCTrans (devoidKAllFalse m kc1 af) (devoidKAllFalse m kc2 af)
devoidKAllFalse m (KCoTy co) af = DKCTy (devoidAllFalse m co af)
devoidKAllFalse m (KCoFunK cm kc1 kc2) af =
    DKCFun (devoidAllFalse m cm af) (devoidKAllFalse m kc1 af) (devoidKAllFalse (False : m) kc2 (AFCons af))
devoidKAllFalse m (KCoCoFun e1 e2 kc) af =
    DKCCoFun (devoidAllFalse m e1 af) (devoidAllFalse m e2 af) (devoidKAllFalse (False : m) kc (AFCons af))
devoidKAllFalse m (KCoAllDom rco) af = DKCAllDom (devoidRAllFalse m rco af)

-- | Every representational coercion is devoid of an all-false mask.
devoidRAllFalse :: foreach (m :: List Bool) (rco :: RCo) -> AllFalseMask m -> DevoidRCo m rco
devoidRAllFalse m (RCoVar x) af = DRCVar (lookupMaskAllFalse m x af)
devoidRAllFalse _ (RCoRefl _) _ = DRCRefl
devoidRAllFalse m (RCoPackPush _ _ _ rco) af = DRCPackPush (devoidRAllFalse m rco af)
devoidRAllFalse _ (RCoReplay _ _ _ _) _ = DRCReplay
devoidRAllFalse m (RCoSym rco) af = DRCSym (devoidRAllFalse m rco af)
devoidRAllFalse m (RCoTrans r1 r2) af = DRCTrans (devoidRAllFalse m r1 af) (devoidRAllFalse m r2 af)
devoidRAllFalse m (RCoSub co) af = DRCSub (devoidAllFalse m co af)
devoidRAllFalse _ (RCoNew _ _) _ = DRCNew
devoidRAllFalse m (RCoArr _ _ cpi r1 r2) af = DRCArr (devoidAllFalse m cpi af) (devoidRAllFalse m r1 af) (devoidRAllFalse m r2 af)
devoidRAllFalse m (RCoAll _ _ _ r) af = DRCAll (devoidRAllFalse (False : m) r (AFCons af))
devoidRAllFalse m (RCoAllD _ cm kco r) af =
    DRCAllD (devoidAllFalse m cm af) (devoidKAllFalse m kco af) (devoidRAllFalse (False : m) r (AFCons af))
devoidRAllFalse m (RCoExists _ r) af = DRCExists (devoidRAllFalse m r af)
devoidRAllFalse m (RCoPi _ _ _ _ _ r) af = DRCPi (devoidRAllFalse (False : m) r (AFCons af))
devoidRAllFalse m (RCoPiD _ _ _ cpi c1 r2) af = DRCPiD (devoidAllFalse m cpi af) (devoidAllFalse m c1 af) (devoidRAllFalse (False : m) r2 (AFCons af))
devoidRAllFalse m (RCoCon _ rargs) af = DRCCon (devoidRArgsAllFalse m rargs af)
devoidRAllFalse m (RCoApp rco co) af = DRCApp (devoidRAllFalse m rco af) (devoidAllFalse m co af)
devoidRAllFalse m (RCoDom rco) af = DRCDom (devoidRAllFalse m rco af)
devoidRAllFalse m (RCoCod rco) af = DRCCod (devoidRAllFalse m rco af)
devoidRAllFalse m (RCoInst rco _) af = DRCInst (devoidRAllFalse m rco af)
devoidRAllFalse m (RCoInstK rco _) af = DRCInstK (devoidRAllFalse m rco af)
devoidRAllFalse m (RCoInstArr rco _) af = DRCInstArr (devoidRAllFalse m rco af)
devoidRAllFalse m (RCoPiDom rco) af = DRCPiDom (devoidRAllFalse m rco af)
devoidRAllFalse m (RCoFunDom rco) af = DRCFunDom (devoidRAllFalse m rco af)
devoidRAllFalse m (RCoFunInst rco _) af = DRCFunInst (devoidRAllFalse m rco af)
devoidRAllFalse m (RCoInstR rco _) af = DRCInstR (devoidRAllFalse m rco af)
devoidRAllFalse m (RCoCoInst rco co) af = DRCCoInst (devoidRAllFalse m rco af) (devoidAllFalse m co af)
devoidRAllFalse m (RCoRCoArrL rco) af = DRCRCoArrL (devoidRAllFalse m rco af)
devoidRAllFalse m (RCoRCoArrR rco) af = DRCRCoArrR (devoidRAllFalse m rco af)
devoidRAllFalse m (RCoRCoInst rco r2) af = DRCRCoInst (devoidRAllFalse m rco af) (devoidRAllFalse m r2 af)
devoidRAllFalse m (RCoField _ _ _ kos _ rco) af = DRCField (devoidRArgsAllFalse m kos af) (devoidRAllFalse m rco af)
devoidRAllFalse m (RCoSizeArr c1 r2) af = DRCSizeArr (devoidAllFalse m c1 af) (devoidRAllFalse m r2 af)
devoidRAllFalse m (RCoSizeArrCod rco) af = DRCSizeArrCod (devoidRAllFalse m rco af)

-- | Every role-tagged argument is devoid of an all-false mask.
devoidRArgAllFalse :: foreach (m :: List Bool) (rarg :: RArg) -> AllFalseMask m -> DevoidRArg m rarg
devoidRArgAllFalse m (RANom co) af = DRANom (devoidAllFalse m co af)
devoidRArgAllFalse m (RARep rco) af = DRARep (devoidRAllFalse m rco af)
devoidRArgAllFalse _ (RAPhant _ _) _ = DRAPhant
devoidRArgAllFalse _ (RASizeOrd _) _ = DRASizeOrd
devoidRArgAllFalse _ (RASizeSub _) _ = DRASizeSub

-- | Every role-tagged argument list is devoid of an all-false mask.
devoidRArgsAllFalse :: foreach (m :: List Bool) (rargs :: List RArg) -> AllFalseMask m -> DevoidRArgs m rargs
devoidRArgsAllFalse _ [] _ = DRAsNil
devoidRArgsAllFalse m (rarg : rargs) af = DRAsCons (devoidRArgAllFalse m rarg af) (devoidRArgsAllFalse m rargs af)

-- | Every nominal coercion is devoid of the empty mask.
devoidEmpty :: foreach (co :: Co) -> DevoidCo [] co
devoidEmpty co = devoidAllFalse [] co AFNil

-- | Every coercion list is devoid of the empty mask.
devoidCosEmpty :: foreach (cs :: List Co) -> DevoidCos [] cs
devoidCosEmpty cs = devoidCosAllFalse [] cs AFNil

-- | Every kind coercion is devoid of the empty mask.
devoidKEmpty :: foreach (kco :: KCo) -> DevoidKCo [] kco
devoidKEmpty kco = devoidKAllFalse [] kco AFNil

-- | Every representational coercion is devoid of the empty mask.
devoidREmpty :: foreach (rco :: RCo) -> DevoidRCo [] rco
devoidREmpty rco = devoidRAllFalse [] rco AFNil

-- | Every role-tagged argument is devoid of the empty mask.
devoidRArgEmpty :: foreach (rarg :: RArg) -> DevoidRArg [] rarg
devoidRArgEmpty rarg = devoidRArgAllFalse [] rarg AFNil

-- | Every role-tagged argument list is devoid of the empty mask.
devoidRArgsEmpty :: foreach (rargs :: List RArg) -> DevoidRArgs [] rargs
devoidRArgsEmpty rargs = devoidRArgsAllFalse [] rargs AFNil

-- | Lookup in the union of two masks is 'False' when both lookups are 'False'.
lookupOrMask ::
    foreach (m1 :: List Bool) (m2 :: List Bool) (x :: Nat) ->
    lookupMask m1 x :~: False ->
    lookupMask m2 x :~: False ->
    lookupMask (orMask m1 m2) x :~: False
lookupOrMask [] _ _ _ eq2 = eq2
lookupOrMask (_ : _) [] _ eq1 _ = eq1
lookupOrMask (False : _) (False : _) Zero _ _ = Refl
lookupOrMask (False : _) (True : _) Zero _ eq2 = case eq2 of {}
lookupOrMask (True : _) (_ : _) Zero eq1 _ = case eq1 of {}
lookupOrMask (_ : m1) (_ : m2) (Succ x) eq1 eq2 = lookupOrMask m1 m2 x eq1 eq2

-- | Combine two almost-devoid proofs on the same nominal coercion.
devoidUnion ::
    foreach (m1 :: List Bool) (m2 :: List Bool) (co :: Co) ->
    DevoidCo m1 co ->
    DevoidCo m2 co ->
    DevoidCo (orMask m1 m2) co
devoidUnion m1 m2 (CoVar x) (DCVar e1) (DCVar e2) = DCVar (lookupOrMask m1 m2 x e1 e2)
devoidUnion _ _ (CoRefl _) DCRefl DCRefl = DCRefl
devoidUnion m1 m2 (CoSym co) (DCSym d1) (DCSym d2) = DCSym (devoidUnion m1 m2 co d1 d2)
devoidUnion m1 m2 (CoTrans c1 c2) (DCTrans d1a d1b) (DCTrans d2a d2b) =
    DCTrans (devoidUnion m1 m2 c1 d1a d2a) (devoidUnion m1 m2 c2 d1b d2b)
devoidUnion m1 m2 (CoCon _ cs) (DCCon d1) (DCCon d2) = DCCon (devoidCosUnion m1 m2 cs d1 d2)
devoidUnion _ _ (CoFamily _ _ _ _) DCFamily DCFamily = DCFamily
devoidUnion m1 m2 (CoFamilyCong _ cs) (DCFamilyCong d1) (DCFamilyCong d2) = DCFamilyCong (devoidCosUnion m1 m2 cs d1 d2)
devoidUnion m1 m2 (CoApp c1 c2) (DCApp d1a d1b) (DCApp d2a d2b) =
    DCApp (devoidUnion m1 m2 c1 d1a d2a) (devoidUnion m1 m2 c2 d1b d2b)
devoidUnion m1 m2 (CoCApp c0 c1 c2) (DCCApp d10 d11 d12) (DCCApp d20 d21 d22) =
    DCCApp (devoidUnion m1 m2 c0 d10 d20) (devoidUnion m1 m2 c1 d11 d21) (devoidUnion m1 m2 c2 d12 d22)
devoidUnion m1 m2 (CoAppL co) (DCAppL d1) (DCAppL d2) = DCAppL (devoidUnion m1 m2 co d1 d2)
devoidUnion m1 m2 (CoAppR co) (DCAppR d1) (DCAppR d2) = DCAppR (devoidUnion m1 m2 co d1 d2)
devoidUnion m1 m2 (CoPro _ _ _ cs) (DCPro d1) (DCPro d2) = DCPro (devoidCosUnion m1 m2 cs d1 d2)
devoidUnion _ _ (CoStep _ _) DCStep DCStep = DCStep
devoidUnion m1 m2 (CoNth _ co) (DCNth d1) (DCNth d2) = DCNth (devoidUnion m1 m2 co d1 d2)
devoidUnion m1 m2 (CoCall _ cs) (DCCall d1) (DCCall d2) = DCCall (devoidCosUnion m1 m2 cs d1 d2)
devoidUnion m1 m2 (CoCase _ r s ks) (DCCase r1 s1 k1) (DCCase r2 s2 k2) =
    DCCase (devoidUnion m1 m2 r r1 r2) (devoidUnion m1 m2 s s1 s2) (devoidCosUnion m1 m2 ks k1 k2)
devoidUnion m1 m2 (CoCaseR _ i k1 k2 r s ks) (DCCaseR i1 a1 b1 r1 s1 ks1) (DCCaseR i2 a2 b2 r2 s2 ks2) =
    DCCaseR
        (devoidUnion m1 m2 i i1 i2)
        (devoidUnion m1 m2 k1 a1 a2)
        (devoidUnion m1 m2 k2 b1 b2)
        (devoidUnion m1 m2 r r1 r2)
        (devoidUnion m1 m2 s s1 s2)
        (devoidCosUnion m1 m2 ks ks1 ks2)
devoidUnion m1 m2 (CoFieldR _ _ _ kos _ rco) (DCFieldR k1 r1) (DCFieldR k2 r2) =
    DCFieldR (devoidRArgsUnion m1 m2 kos k1 k2) (devoidRUnion m1 m2 rco r1 r2)
devoidUnion m1 m2 (CoCoArrL rco) (DCCoArrL d1) (DCCoArrL d2) = DCCoArrL (devoidRUnion m1 m2 rco d1 d2)
devoidUnion m1 m2 (CoCoArrR rco) (DCCoArrR d1) (DCCoArrR d2) = DCCoArrR (devoidRUnion m1 m2 rco d1 d2)
devoidUnion m1 m2 (CoKindDom kco) (DCKindDom d1) (DCKindDom d2) = DCKindDom (devoidKUnion m1 m2 kco d1 d2)
devoidUnion m1 m2 (CoMultMul c1 c2) (DCMultMul d1a d1b) (DCMultMul d2a d2b) =
    DCMultMul (devoidUnion m1 m2 c1 d1a d2a) (devoidUnion m1 m2 c2 d1b d2b)
devoidUnion m1 m2 (CoSelMult co) (DCSelMult d1) (DCSelMult d2) = DCSelMult (devoidUnion m1 m2 co d1 d2)
devoidUnion m1 m2 (CoSelMultR rco) (DCSelMultR d1) (DCSelMultR d2) = DCSelMultR (devoidRUnion m1 m2 rco d1 d2)
devoidUnion m1 m2 (CoArr _ _ cpi c1 c2) (DCArr d1p d1a d1b) (DCArr d2p d2a d2b) =
    DCArr (devoidUnion m1 m2 cpi d1p d2p) (devoidUnion m1 m2 c1 d1a d2a) (devoidUnion m1 m2 c2 d1b d2b)
devoidUnion m1 m2 (CoAll _ _ _ c) (DCAll d1) (DCAll d2) = DCAll (devoidUnion (False : m1) (False : m2) c d1 d2)
devoidUnion m1 m2 (CoAllD _ cm kco cb) (DCAllD m1d k1d b1d) (DCAllD m2d k2d b2d) =
    DCAllD (devoidUnion m1 m2 cm m1d m2d) (devoidKUnion m1 m2 kco k1d k2d) (devoidUnion (False : m1) (False : m2) cb b1d b2d)
devoidUnion m1 m2 (CoExists _ c) (DCExists d1) (DCExists d2) = DCExists (devoidUnion m1 m2 c d1 d2)
devoidUnion m1 m2 (CoPi _ _ _ _ _ c) (DCPi d1) (DCPi d2) = DCPi (devoidUnion (False : m1) (False : m2) c d1 d2)
devoidUnion m1 m2 (CoPiD _ _ _ cpi c1 c2) (DCPiD d1p d1a d1b) (DCPiD d2p d2a d2b) =
    DCPiD (devoidUnion m1 m2 cpi d1p d2p) (devoidUnion m1 m2 c1 d1a d2a) (devoidUnion (False : m1) (False : m2) c2 d1b d2b)
devoidUnion m1 m2 (CoCoArr e1 e2 b) (DCCoArr a1 b1 c1) (DCCoArr a2 b2 c2) =
    DCCoArr (devoidUnion m1 m2 e1 a1 a2) (devoidUnion m1 m2 e2 b1 b2) (devoidUnion (False : m1) (False : m2) b c1 c2)
devoidUnion m1 m2 (CoPiDom co) (DCPiDom d1) (DCPiDom d2) = DCPiDom (devoidUnion m1 m2 co d1 d2)
devoidUnion m1 m2 (CoDom co) (DCDom d1) (DCDom d2) = DCDom (devoidUnion m1 m2 co d1 d2)
devoidUnion m1 m2 (CoCod co) (DCCod d1) (DCCod d2) = DCCod (devoidUnion m1 m2 co d1 d2)
devoidUnion m1 m2 (CoInst co arg) (DCInst d1a d1b) (DCInst d2a d2b) =
    DCInst (devoidUnion m1 m2 co d1a d2a) (devoidUnion m1 m2 arg d1b d2b)
devoidUnion m1 m2 (CoInstR co arg) (DCInstR d1a d1b) (DCInstR d2a d2b) =
    DCInstR (devoidUnion m1 m2 co d1a d2a) (devoidUnion m1 m2 arg d1b d2b)
devoidUnion m1 m2 (CoCoInst co c1 c2) (DCCoInst d10 d11 d12) (DCCoInst d20 d21 d22) =
    DCCoInst (devoidUnion m1 m2 co d10 d20) (devoidUnion m1 m2 c1 d11 d21) (devoidUnion m1 m2 c2 d12 d22)
devoidUnion m1 m2 (CoGRefl _ co) (DCGRefl d1) (DCGRefl d2) = DCGRefl (devoidUnion m1 m2 co d1 d2)
devoidUnion m1 m2 (CoGReflFun _ kco) (DCGReflFun d1) (DCGReflFun d2) = DCGReflFun (devoidKUnion m1 m2 kco d1 d2)
devoidUnion m1 m2 (CoLam _ _ ca cb) (DCLam a1 b1) (DCLam a2 b2) = DCLam (devoidUnion m1 m2 ca a1 a2) (devoidUnion (False : m1) (False : m2) cb b1 b2)
devoidUnion m1 m2 (CoLamR _ _ _ _ ca cb) (DCLamR a1 b1) (DCLamR a2 b2) = DCLamR (devoidUnion m1 m2 ca a1 a2) (devoidUnion (False : m1) (False : m2) cb b1 b2)
devoidUnion m1 m2 (CoTLam _ kco cb) (DCTLam k1 b1) (DCTLam k2 b2) = DCTLam (devoidKUnion m1 m2 kco k1 k2) (devoidUnion (False : m1) (False : m2) cb b1 b2)
devoidUnion m1 m2 (CoCoLam e1 e2 cb) (DCCoLam a1 b1 c1) (DCCoLam a2 b2 c2) = DCCoLam (devoidUnion m1 m2 e1 a1 a2) (devoidUnion m1 m2 e2 b1 b2) (devoidUnion (False : m1) (False : m2) cb c1 c2)
devoidUnion m1 m2 (CoFix ca cb) (DCFix a1 b1) (DCFix a2 b2) = DCFix (devoidUnion m1 m2 ca a1 a2) (devoidUnion (False : m1) (False : m2) cb b1 b2)
devoidUnion m1 m2 (CoLet _ ca ce cb) (DCLet a1 e1 b1) (DCLet a2 e2 b2) = DCLet (devoidUnion m1 m2 ca a1 a2) (devoidUnion m1 m2 ce e1 e2) (devoidUnion (False : m1) (False : m2) cb b1 b2)
devoidUnion m1 m2 (CoAbsurd r c1 c2) (DCAbsurd r1 a1 b1) (DCAbsurd r2 a2 b2) = DCAbsurd (devoidUnion m1 m2 r r1 r2) (devoidUnion m1 m2 c1 a1 a2) (devoidUnion m1 m2 c2 b1 b2)
devoidUnion m1 m2 (CoSizeUp co) (DCSizeUp d1) (DCSizeUp d2) = DCSizeUp (devoidUnion m1 m2 co d1 d2)
devoidUnion m1 m2 (CoSizeUpDom co) (DCSizeUpDom d1) (DCSizeUpDom d2) = DCSizeUpDom (devoidUnion m1 m2 co d1 d2)
devoidUnion m1 m2 (CoSizeMax c1 c2) (DCSizeMax a1 b1) (DCSizeMax a2 b2) = DCSizeMax (devoidUnion m1 m2 c1 a1 a2) (devoidUnion m1 m2 c2 b1 b2)
devoidUnion m1 m2 (CoSizeFin co) (DCSizeFin d1) (DCSizeFin d2) = DCSizeFin (devoidUnion m1 m2 co d1 d2)
devoidUnion m1 m2 (CoSizeFinDom co) (DCSizeFinDom d1) (DCSizeFinDom d2) = DCSizeFinDom (devoidUnion m1 m2 co d1 d2)
devoidUnion m1 m2 (CoSizeLt _ c1 c2) (DCSizeLt a1 b1) (DCSizeLt a2 b2) = DCSizeLt (devoidUnion m1 m2 c1 a1 a2) (devoidUnion m1 m2 c2 b1 b2)
devoidUnion m1 m2 (CoSizeLe _ c1 c2) (DCSizeLe a1 b1) (DCSizeLe a2 b2) = DCSizeLe (devoidUnion m1 m2 c1 a1 a2) (devoidUnion m1 m2 c2 b1 b2)
devoidUnion m1 m2 (CoSizeOrdL co) (DCSizeOrdL d1) (DCSizeOrdL d2) = DCSizeOrdL (devoidUnion m1 m2 co d1 d2)
devoidUnion m1 m2 (CoSizeOrdR co) (DCSizeOrdR d1) (DCSizeOrdR d2) = DCSizeOrdR (devoidUnion m1 m2 co d1 d2)
devoidUnion m1 m2 (CoSizeSub c1 c2) (DCSizeSub a1 b1) (DCSizeSub a2 b2) = DCSizeSub (devoidUnion m1 m2 c1 a1 a2) (devoidUnion m1 m2 c2 b1 b2)
devoidUnion m1 m2 (CoSizeSubL co) (DCSizeSubL d1) (DCSizeSubL d2) = DCSizeSubL (devoidUnion m1 m2 co d1 d2)
devoidUnion m1 m2 (CoSizeSubR co) (DCSizeSubR d1) (DCSizeSubR d2) = DCSizeSubR (devoidUnion m1 m2 co d1 d2)
devoidUnion m1 m2 (CoDelayed _ c1 c2) (DCDelayed a1 b1) (DCDelayed a2 b2) = DCDelayed (devoidUnion m1 m2 c1 a1 a2) (devoidUnion m1 m2 c2 b1 b2)
devoidUnion m1 m2 (CoDelayedSize rco) (DCDelayedSize d1) (DCDelayedSize d2) = DCDelayedSize (devoidRUnion m1 m2 rco d1 d2)
devoidUnion m1 m2 (CoDelayedFn rco) (DCDelayedFn d1) (DCDelayedFn d2) = DCDelayedFn (devoidRUnion m1 m2 rco d1 d2)
devoidUnion m1 m2 (CoSizeArr c1 c2) (DCSizeArr a1 b1) (DCSizeArr a2 b2) = DCSizeArr (devoidUnion m1 m2 c1 a1 a2) (devoidUnion m1 m2 c2 b1 b2)
devoidUnion m1 m2 (CoSizeArrDom rco) (DCSizeArrDom d1) (DCSizeArrDom d2) = DCSizeArrDom (devoidRUnion m1 m2 rco d1 d2)
devoidUnion m1 m2 (CoSizeArrCod co) (DCSizeArrCod d1) (DCSizeArrCod d2) = DCSizeArrCod (devoidUnion m1 m2 co d1 d2)

-- | Combine two almost-devoid proofs on a coercion list.
devoidCosUnion ::
    foreach (m1 :: List Bool) (m2 :: List Bool) (cs :: List Co) ->
    DevoidCos m1 cs ->
    DevoidCos m2 cs ->
    DevoidCos (orMask m1 m2) cs
devoidCosUnion _ _ [] DCsNil DCsNil = DCsNil
devoidCosUnion m1 m2 (co : cs) (DCsCons d1 ds1) (DCsCons d2 ds2) =
    DCsCons (devoidUnion m1 m2 co d1 d2) (devoidCosUnion m1 m2 cs ds1 ds2)

-- | Combine two almost-devoid proofs on a kind coercion.
devoidKUnion ::
    foreach (m1 :: List Bool) (m2 :: List Bool) (kco :: KCo) ->
    DevoidKCo m1 kco ->
    DevoidKCo m2 kco ->
    DevoidKCo (orMask m1 m2) kco
devoidKUnion _ _ (KCoRefl _) DKCRefl DKCRefl = DKCRefl
devoidKUnion m1 m2 (KCoSym kc) (DKCSym d1) (DKCSym d2) = DKCSym (devoidKUnion m1 m2 kc d1 d2)
devoidKUnion m1 m2 (KCoTrans kc1 kc2) (DKCTrans d1a d1b) (DKCTrans d2a d2b) =
    DKCTrans (devoidKUnion m1 m2 kc1 d1a d2a) (devoidKUnion m1 m2 kc2 d1b d2b)
devoidKUnion m1 m2 (KCoTy co) (DKCTy d1) (DKCTy d2) = DKCTy (devoidUnion m1 m2 co d1 d2)
devoidKUnion m1 m2 (KCoFunK cm kc1 kc2) (DKCFun m1d a1 b1) (DKCFun m2d a2 b2) =
    DKCFun (devoidUnion m1 m2 cm m1d m2d) (devoidKUnion m1 m2 kc1 a1 a2) (devoidKUnion (False : m1) (False : m2) kc2 b1 b2)
devoidKUnion m1 m2 (KCoCoFun e1 e2 kc) (DKCCoFun a1 b1 c1) (DKCCoFun a2 b2 c2) =
    DKCCoFun (devoidUnion m1 m2 e1 a1 a2) (devoidUnion m1 m2 e2 b1 b2) (devoidKUnion (False : m1) (False : m2) kc c1 c2)
devoidKUnion m1 m2 (KCoAllDom rco) (DKCAllDom d1) (DKCAllDom d2) = DKCAllDom (devoidRUnion m1 m2 rco d1 d2)

-- | Combine two almost-devoid proofs on a representational coercion.
devoidRUnion ::
    foreach (m1 :: List Bool) (m2 :: List Bool) (rco :: RCo) ->
    DevoidRCo m1 rco ->
    DevoidRCo m2 rco ->
    DevoidRCo (orMask m1 m2) rco
devoidRUnion m1 m2 (RCoVar x) (DRCVar e1) (DRCVar e2) = DRCVar (lookupOrMask m1 m2 x e1 e2)
devoidRUnion _ _ (RCoRefl _) DRCRefl DRCRefl = DRCRefl
devoidRUnion m1 m2 (RCoPackPush _ _ _ rco) (DRCPackPush d1) (DRCPackPush d2) = DRCPackPush (devoidRUnion m1 m2 rco d1 d2)
devoidRUnion _ _ (RCoReplay _ _ _ _) DRCReplay DRCReplay = DRCReplay
devoidRUnion m1 m2 (RCoSym rco) (DRCSym d1) (DRCSym d2) = DRCSym (devoidRUnion m1 m2 rco d1 d2)
devoidRUnion m1 m2 (RCoTrans r1 r2) (DRCTrans d1a d1b) (DRCTrans d2a d2b) =
    DRCTrans (devoidRUnion m1 m2 r1 d1a d2a) (devoidRUnion m1 m2 r2 d1b d2b)
devoidRUnion m1 m2 (RCoSub co) (DRCSub d1) (DRCSub d2) = DRCSub (devoidUnion m1 m2 co d1 d2)
devoidRUnion _ _ (RCoNew _ _) DRCNew DRCNew = DRCNew
devoidRUnion m1 m2 (RCoArr _ _ cpi r1 r2) (DRCArr d1p d1a d1b) (DRCArr d2p d2a d2b) =
    DRCArr (devoidUnion m1 m2 cpi d1p d2p) (devoidRUnion m1 m2 r1 d1a d2a) (devoidRUnion m1 m2 r2 d1b d2b)
devoidRUnion m1 m2 (RCoAll _ _ _ r) (DRCAll d1) (DRCAll d2) = DRCAll (devoidRUnion (False : m1) (False : m2) r d1 d2)
devoidRUnion m1 m2 (RCoAllD _ cm kco r) (DRCAllD m1d k1d r1d) (DRCAllD m2d k2d r2d) =
    DRCAllD (devoidUnion m1 m2 cm m1d m2d) (devoidKUnion m1 m2 kco k1d k2d) (devoidRUnion (False : m1) (False : m2) r r1d r2d)
devoidRUnion m1 m2 (RCoExists _ r) (DRCExists d1) (DRCExists d2) = DRCExists (devoidRUnion m1 m2 r d1 d2)
devoidRUnion m1 m2 (RCoPi _ _ _ _ _ r) (DRCPi d1) (DRCPi d2) = DRCPi (devoidRUnion (False : m1) (False : m2) r d1 d2)
devoidRUnion m1 m2 (RCoPiD _ _ _ cpi c1 r2) (DRCPiD d1p d1a d1b) (DRCPiD d2p d2a d2b) =
    DRCPiD (devoidUnion m1 m2 cpi d1p d2p) (devoidUnion m1 m2 c1 d1a d2a) (devoidRUnion (False : m1) (False : m2) r2 d1b d2b)
devoidRUnion m1 m2 (RCoCon _ rargs) (DRCCon d1) (DRCCon d2) = DRCCon (devoidRArgsUnion m1 m2 rargs d1 d2)
devoidRUnion m1 m2 (RCoApp rco co) (DRCApp d1a d1b) (DRCApp d2a d2b) =
    DRCApp (devoidRUnion m1 m2 rco d1a d2a) (devoidUnion m1 m2 co d1b d2b)
devoidRUnion m1 m2 (RCoDom rco) (DRCDom d1) (DRCDom d2) = DRCDom (devoidRUnion m1 m2 rco d1 d2)
devoidRUnion m1 m2 (RCoCod rco) (DRCCod d1) (DRCCod d2) = DRCCod (devoidRUnion m1 m2 rco d1 d2)
devoidRUnion m1 m2 (RCoInst rco _) (DRCInst d1) (DRCInst d2) = DRCInst (devoidRUnion m1 m2 rco d1 d2)
devoidRUnion m1 m2 (RCoInstK rco _) (DRCInstK d1) (DRCInstK d2) = DRCInstK (devoidRUnion m1 m2 rco d1 d2)
devoidRUnion m1 m2 (RCoInstArr rco _) (DRCInstArr d1) (DRCInstArr d2) = DRCInstArr (devoidRUnion m1 m2 rco d1 d2)
devoidRUnion m1 m2 (RCoPiDom rco) (DRCPiDom d1) (DRCPiDom d2) = DRCPiDom (devoidRUnion m1 m2 rco d1 d2)
devoidRUnion m1 m2 (RCoFunDom rco) (DRCFunDom d1) (DRCFunDom d2) = DRCFunDom (devoidRUnion m1 m2 rco d1 d2)
devoidRUnion m1 m2 (RCoFunInst rco _) (DRCFunInst d1) (DRCFunInst d2) = DRCFunInst (devoidRUnion m1 m2 rco d1 d2)
devoidRUnion m1 m2 (RCoInstR rco _) (DRCInstR d1) (DRCInstR d2) = DRCInstR (devoidRUnion m1 m2 rco d1 d2)
devoidRUnion m1 m2 (RCoCoInst rco co) (DRCCoInst d1a d1b) (DRCCoInst d2a d2b) =
    DRCCoInst (devoidRUnion m1 m2 rco d1a d2a) (devoidUnion m1 m2 co d1b d2b)
devoidRUnion m1 m2 (RCoRCoArrL rco) (DRCRCoArrL d1) (DRCRCoArrL d2) = DRCRCoArrL (devoidRUnion m1 m2 rco d1 d2)
devoidRUnion m1 m2 (RCoRCoArrR rco) (DRCRCoArrR d1) (DRCRCoArrR d2) = DRCRCoArrR (devoidRUnion m1 m2 rco d1 d2)
devoidRUnion m1 m2 (RCoRCoInst rco r2) (DRCRCoInst d1a d1b) (DRCRCoInst d2a d2b) =
    DRCRCoInst (devoidRUnion m1 m2 rco d1a d2a) (devoidRUnion m1 m2 r2 d1b d2b)
devoidRUnion m1 m2 (RCoField _ _ _ kos _ rco) (DRCField k1 r1) (DRCField k2 r2) =
    DRCField (devoidRArgsUnion m1 m2 kos k1 k2) (devoidRUnion m1 m2 rco r1 r2)
devoidRUnion m1 m2 (RCoSizeArr c1 r2) (DRCSizeArr a1 b1) (DRCSizeArr a2 b2) =
    DRCSizeArr (devoidUnion m1 m2 c1 a1 a2) (devoidRUnion m1 m2 r2 b1 b2)
devoidRUnion m1 m2 (RCoSizeArrCod rco) (DRCSizeArrCod d1) (DRCSizeArrCod d2) =
    DRCSizeArrCod (devoidRUnion m1 m2 rco d1 d2)

-- | Combine two almost-devoid proofs on a role-tagged argument.
devoidRArgUnion ::
    foreach (m1 :: List Bool) (m2 :: List Bool) (rarg :: RArg) ->
    DevoidRArg m1 rarg ->
    DevoidRArg m2 rarg ->
    DevoidRArg (orMask m1 m2) rarg
devoidRArgUnion m1 m2 (RANom co) (DRANom d1) (DRANom d2) = DRANom (devoidUnion m1 m2 co d1 d2)
devoidRArgUnion m1 m2 (RARep rco) (DRARep d1) (DRARep d2) = DRARep (devoidRUnion m1 m2 rco d1 d2)
devoidRArgUnion _ _ (RAPhant _ _) DRAPhant DRAPhant = DRAPhant
devoidRArgUnion _ _ (RASizeOrd _) DRASizeOrd DRASizeOrd = DRASizeOrd
devoidRArgUnion _ _ (RASizeSub _) DRASizeSub DRASizeSub = DRASizeSub

-- | Combine two almost-devoid proofs on a role-tagged argument list.
devoidRArgsUnion ::
    foreach (m1 :: List Bool) (m2 :: List Bool) (rargs :: List RArg) ->
    DevoidRArgs m1 rargs ->
    DevoidRArgs m2 rargs ->
    DevoidRArgs (orMask m1 m2) rargs
devoidRArgsUnion _ _ [] DRAsNil DRAsNil = DRAsNil
devoidRArgsUnion m1 m2 (rarg : rargs) (DRAsCons d1 ds1) (DRAsCons d2 ds2) =
    DRAsCons (devoidRArgUnion m1 m2 rarg d1 d2) (devoidRArgsUnion m1 m2 rargs ds1 ds2)

-- | Lookup in an 'insertMask'-shifted mask agrees with the original lookup.
lookupInsertMask ::
    foreach (c :: Nat) (m :: List Bool) (x :: Nat) ->
    lookupMask (insertMask c m) (shiftVar c x) :~: lookupMask m x
lookupInsertMask _ [] _ = Refl
lookupInsertMask Zero (_ : _) _ = Refl
lookupInsertMask (Succ _) (_ : _) Zero = Refl
lookupInsertMask (Succ c) (_ : m) (Succ x) = lookupInsertMask c m x

-- | Lookup in an 'insertMaskWith'-shifted mask agrees with the original lookup.
lookupInsertMaskWith ::
    foreach (b :: Bool) (c :: Nat) (m :: List Bool) (x :: Nat) ->
    lookupMask (insertMaskWith b c m) (shiftVar c x) :~: lookupMask m x
lookupInsertMaskWith _ Zero _ _ = Refl
lookupInsertMaskWith _ (Succ _) [] _ = Refl
lookupInsertMaskWith _ (Succ _) (_ : _) Zero = Refl
lookupInsertMaskWith b (Succ c) (_ : m) (Succ x) = lookupInsertMaskWith b c m x

-- | Shifting preserves 'DevoidCo' with 'insertMask'.
devoidShift ::
    foreach (c :: Nat) (m :: List Bool) (co :: Co) ->
    DevoidCo m co ->
    DevoidCo (insertMask c m) (shiftCo c co)
devoidShift c m (CoVar x) (DCVar eq) = case lookupInsertMask c m x of Refl -> DCVar eq
devoidShift _ _ (CoRefl _) DCRefl = DCRefl
devoidShift c m (CoSym co) (DCSym d) = DCSym (devoidShift c m co d)
devoidShift c m (CoTrans c1 c2) (DCTrans d1 d2) = DCTrans (devoidShift c m c1 d1) (devoidShift c m c2 d2)
devoidShift c m (CoCon _ cs) (DCCon d) = DCCon (devoidCosShift c m cs d)
devoidShift _ _ (CoFamily _ _ _ _) DCFamily = DCFamily
devoidShift c m (CoFamilyCong _ cs) (DCFamilyCong d) = DCFamilyCong (devoidCosShift c m cs d)
devoidShift c m (CoApp c1 c2) (DCApp d1 d2) = DCApp (devoidShift c m c1 d1) (devoidShift c m c2 d2)
devoidShift c m (CoCApp c0 c1 c2) (DCCApp d0 d1 d2) = DCCApp (devoidShift c m c0 d0) (devoidShift c m c1 d1) (devoidShift c m c2 d2)
devoidShift c m (CoAppL co) (DCAppL d) = DCAppL (devoidShift c m co d)
devoidShift c m (CoAppR co) (DCAppR d) = DCAppR (devoidShift c m co d)
devoidShift c m (CoPro _ _ _ cs) (DCPro d) = DCPro (devoidCosShift c m cs d)
devoidShift _ _ (CoStep _ _) DCStep = DCStep
devoidShift c m (CoNth _ co) (DCNth d) = DCNth (devoidShift c m co d)
devoidShift c m (CoCall _ cs) (DCCall d) = DCCall (devoidCosShift c m cs d)
devoidShift c m (CoCase _ r s ks) (DCCase dr ds dks) = DCCase (devoidShift c m r dr) (devoidShift c m s ds) (devoidCosShift c m ks dks)
devoidShift c m (CoCaseR _ i k1 k2 r s ks) (DCCaseR di dk1 dk2 dr ds dks) =
    DCCaseR
        (devoidShift c m i di)
        (devoidShift c m k1 dk1)
        (devoidShift c m k2 dk2)
        (devoidShift c m r dr)
        (devoidShift c m s ds)
        (devoidCosShift c m ks dks)
devoidShift c m (CoFieldR _ _ _ kos _ rco) (DCFieldR dkos drco) =
    DCFieldR (devoidRArgsShift c m kos dkos) (devoidRShift c m rco drco)
devoidShift c m (CoCoArrL rco) (DCCoArrL d) = DCCoArrL (devoidRShift c m rco d)
devoidShift c m (CoCoArrR rco) (DCCoArrR d) = DCCoArrR (devoidRShift c m rco d)
devoidShift c m (CoKindDom kco) (DCKindDom d) = DCKindDom (devoidKShift c m kco d)
devoidShift c m (CoMultMul c1 c2) (DCMultMul d1 d2) = DCMultMul (devoidShift c m c1 d1) (devoidShift c m c2 d2)
devoidShift c m (CoSelMult co) (DCSelMult d) = DCSelMult (devoidShift c m co d)
devoidShift c m (CoSelMultR rco) (DCSelMultR d) = DCSelMultR (devoidRShift c m rco d)
devoidShift c m (CoArr _ _ cpi c1 c2) (DCArr dp d1 d2) = DCArr (devoidShift c m cpi dp) (devoidShift c m c1 d1) (devoidShift c m c2 d2)
devoidShift c m (CoAll _ _ _ co) (DCAll d) = DCAll (devoidShift (Succ c) (False : m) co d)
devoidShift c m (CoAllD _ cm kco cb) (DCAllD dm dk db) =
    DCAllD (devoidShift c m cm dm) (devoidKShift c m kco dk) (devoidShift (Succ c) (False : m) cb db)
devoidShift c m (CoExists _ co) (DCExists d) = DCExists (devoidShift c m co d)
devoidShift c m (CoPi _ _ _ _ _ co) (DCPi d) = DCPi (devoidShift (Succ c) (False : m) co d)
devoidShift c m (CoPiD _ _ _ cpi c1 c2) (DCPiD dp d1 d2) = DCPiD (devoidShift c m cpi dp) (devoidShift c m c1 d1) (devoidShift (Succ c) (False : m) c2 d2)
devoidShift c m (CoCoArr e1 e2 b) (DCCoArr d1 d2 db) =
    DCCoArr (devoidShift c m e1 d1) (devoidShift c m e2 d2) (devoidShift (Succ c) (False : m) b db)
devoidShift c m (CoPiDom co) (DCPiDom d) = DCPiDom (devoidShift c m co d)
devoidShift c m (CoDom co) (DCDom d) = DCDom (devoidShift c m co d)
devoidShift c m (CoCod co) (DCCod d) = DCCod (devoidShift c m co d)
devoidShift c m (CoInst co arg) (DCInst d1 d2) = DCInst (devoidShift c m co d1) (devoidShift c m arg d2)
devoidShift c m (CoInstR co arg) (DCInstR d1 d2) = DCInstR (devoidShift c m co d1) (devoidShift c m arg d2)
devoidShift c m (CoCoInst co c1 c2) (DCCoInst d0 d1 d2) = DCCoInst (devoidShift c m co d0) (devoidShift c m c1 d1) (devoidShift c m c2 d2)
devoidShift c m (CoGRefl _ co) (DCGRefl d) = DCGRefl (devoidShift c m co d)
devoidShift c m (CoGReflFun _ kco) (DCGReflFun d) = DCGReflFun (devoidKShift c m kco d)
devoidShift c m (CoLam _ _ ca cb) (DCLam da db) = DCLam (devoidShift c m ca da) (devoidShift (Succ c) (False : m) cb db)
devoidShift c m (CoLamR _ _ _ _ ca cb) (DCLamR da db) = DCLamR (devoidShift c m ca da) (devoidShift (Succ c) (False : m) cb db)
devoidShift c m (CoTLam _ kco cb) (DCTLam dk db) = DCTLam (devoidKShift c m kco dk) (devoidShift (Succ c) (False : m) cb db)
devoidShift c m (CoCoLam e1 e2 cb) (DCCoLam d1 d2 db) = DCCoLam (devoidShift c m e1 d1) (devoidShift c m e2 d2) (devoidShift (Succ c) (False : m) cb db)
devoidShift c m (CoFix ca cb) (DCFix da db) = DCFix (devoidShift c m ca da) (devoidShift (Succ c) (False : m) cb db)
devoidShift c m (CoLet _ ca ce cb) (DCLet da de db) = DCLet (devoidShift c m ca da) (devoidShift c m ce de) (devoidShift (Succ c) (False : m) cb db)
devoidShift c m (CoAbsurd r c1 c2) (DCAbsurd dr d1 d2) = DCAbsurd (devoidShift c m r dr) (devoidShift c m c1 d1) (devoidShift c m c2 d2)
devoidShift c m (CoSizeUp co) (DCSizeUp d) = DCSizeUp (devoidShift c m co d)
devoidShift c m (CoSizeUpDom co) (DCSizeUpDom d) = DCSizeUpDom (devoidShift c m co d)
devoidShift c m (CoSizeMax c1 c2) (DCSizeMax d1 d2) = DCSizeMax (devoidShift c m c1 d1) (devoidShift c m c2 d2)
devoidShift c m (CoSizeFin co) (DCSizeFin d) = DCSizeFin (devoidShift c m co d)
devoidShift c m (CoSizeFinDom co) (DCSizeFinDom d) = DCSizeFinDom (devoidShift c m co d)
devoidShift c m (CoSizeLt _ c1 c2) (DCSizeLt d1 d2) = DCSizeLt (devoidShift c m c1 d1) (devoidShift c m c2 d2)
devoidShift c m (CoSizeLe _ c1 c2) (DCSizeLe d1 d2) = DCSizeLe (devoidShift c m c1 d1) (devoidShift c m c2 d2)
devoidShift c m (CoSizeOrdL co) (DCSizeOrdL d) = DCSizeOrdL (devoidShift c m co d)
devoidShift c m (CoSizeOrdR co) (DCSizeOrdR d) = DCSizeOrdR (devoidShift c m co d)
devoidShift c m (CoSizeSub c1 c2) (DCSizeSub d1 d2) = DCSizeSub (devoidShift c m c1 d1) (devoidShift c m c2 d2)
devoidShift c m (CoSizeSubL co) (DCSizeSubL d) = DCSizeSubL (devoidShift c m co d)
devoidShift c m (CoSizeSubR co) (DCSizeSubR d) = DCSizeSubR (devoidShift c m co d)
devoidShift c m (CoDelayed _ c1 c2) (DCDelayed d1 d2) = DCDelayed (devoidShift c m c1 d1) (devoidShift c m c2 d2)
devoidShift c m (CoDelayedSize rco) (DCDelayedSize d) = DCDelayedSize (devoidRShift c m rco d)
devoidShift c m (CoDelayedFn rco) (DCDelayedFn d) = DCDelayedFn (devoidRShift c m rco d)
devoidShift c m (CoSizeArr c1 c2) (DCSizeArr d1 d2) = DCSizeArr (devoidShift c m c1 d1) (devoidShift c m c2 d2)
devoidShift c m (CoSizeArrDom rco) (DCSizeArrDom d) = DCSizeArrDom (devoidRShift c m rco d)
devoidShift c m (CoSizeArrCod co) (DCSizeArrCod d) = DCSizeArrCod (devoidShift c m co d)

-- | Shifting preserves 'DevoidCos' with 'insertMask'.
devoidCosShift ::
    foreach (c :: Nat) (m :: List Bool) (cs :: List Co) ->
    DevoidCos m cs ->
    DevoidCos (insertMask c m) (shiftCos c cs)
devoidCosShift _ _ [] DCsNil = DCsNil
devoidCosShift c m (co : cs) (DCsCons d ds) = DCsCons (devoidShift c m co d) (devoidCosShift c m cs ds)

-- | Shifting preserves 'DevoidKCo' with 'insertMask'.
devoidKShift ::
    foreach (c :: Nat) (m :: List Bool) (kco :: KCo) ->
    DevoidKCo m kco ->
    DevoidKCo (insertMask c m) (shiftKCo c kco)
devoidKShift _ _ (KCoRefl _) DKCRefl = DKCRefl
devoidKShift c m (KCoSym kc) (DKCSym d) = DKCSym (devoidKShift c m kc d)
devoidKShift c m (KCoTrans kc1 kc2) (DKCTrans d1 d2) = DKCTrans (devoidKShift c m kc1 d1) (devoidKShift c m kc2 d2)
devoidKShift c m (KCoTy co) (DKCTy d) = DKCTy (devoidShift c m co d)
devoidKShift c m (KCoFunK cm kc1 kc2) (DKCFun dm d1 d2) =
    DKCFun (devoidShift c m cm dm) (devoidKShift c m kc1 d1) (devoidKShift (Succ c) (False : m) kc2 d2)
devoidKShift c m (KCoCoFun e1 e2 kc) (DKCCoFun d1 d2 dk) =
    DKCCoFun (devoidShift c m e1 d1) (devoidShift c m e2 d2) (devoidKShift (Succ c) (False : m) kc dk)
devoidKShift c m (KCoAllDom rco) (DKCAllDom d) = DKCAllDom (devoidRShift c m rco d)

-- | Shifting preserves 'DevoidRCo' with 'insertMask'.
devoidRShift ::
    foreach (c :: Nat) (m :: List Bool) (rco :: RCo) ->
    DevoidRCo m rco ->
    DevoidRCo (insertMask c m) (shiftRCo c rco)
devoidRShift c m (RCoVar x) (DRCVar eq) = case lookupInsertMask c m x of Refl -> DRCVar eq
devoidRShift _ _ (RCoRefl _) DRCRefl = DRCRefl
devoidRShift c m (RCoPackPush _ _ _ rco) (DRCPackPush d) = DRCPackPush (devoidRShift c m rco d)
devoidRShift _ _ (RCoReplay _ _ _ _) DRCReplay = DRCReplay
devoidRShift c m (RCoSym rco) (DRCSym d) = DRCSym (devoidRShift c m rco d)
devoidRShift c m (RCoTrans r1 r2) (DRCTrans d1 d2) = DRCTrans (devoidRShift c m r1 d1) (devoidRShift c m r2 d2)
devoidRShift c m (RCoSub co) (DRCSub d) = DRCSub (devoidShift c m co d)
devoidRShift _ _ (RCoNew _ _) DRCNew = DRCNew
devoidRShift c m (RCoArr _ _ cpi r1 r2) (DRCArr dp d1 d2) = DRCArr (devoidShift c m cpi dp) (devoidRShift c m r1 d1) (devoidRShift c m r2 d2)
devoidRShift c m (RCoAll _ _ _ r) (DRCAll d) = DRCAll (devoidRShift (Succ c) (False : m) r d)
devoidRShift c m (RCoAllD _ cm kco r) (DRCAllD dm dk dr) =
    DRCAllD (devoidShift c m cm dm) (devoidKShift c m kco dk) (devoidRShift (Succ c) (False : m) r dr)
devoidRShift c m (RCoExists _ r) (DRCExists d) = DRCExists (devoidRShift c m r d)
devoidRShift c m (RCoPi _ _ _ _ _ r) (DRCPi d) = DRCPi (devoidRShift (Succ c) (False : m) r d)
devoidRShift c m (RCoPiD _ _ _ cpi c1 r2) (DRCPiD dp d1 d2) = DRCPiD (devoidShift c m cpi dp) (devoidShift c m c1 d1) (devoidRShift (Succ c) (False : m) r2 d2)
devoidRShift c m (RCoCon _ rargs) (DRCCon d) = DRCCon (devoidRArgsShift c m rargs d)
devoidRShift c m (RCoApp rco co) (DRCApp d1 d2) = DRCApp (devoidRShift c m rco d1) (devoidShift c m co d2)
devoidRShift c m (RCoDom rco) (DRCDom d) = DRCDom (devoidRShift c m rco d)
devoidRShift c m (RCoCod rco) (DRCCod d) = DRCCod (devoidRShift c m rco d)
devoidRShift c m (RCoInst rco _) (DRCInst d) = DRCInst (devoidRShift c m rco d)
devoidRShift c m (RCoInstK rco _) (DRCInstK d) = DRCInstK (devoidRShift c m rco d)
devoidRShift c m (RCoInstArr rco _) (DRCInstArr d) = DRCInstArr (devoidRShift c m rco d)
devoidRShift c m (RCoPiDom rco) (DRCPiDom d) = DRCPiDom (devoidRShift c m rco d)
devoidRShift c m (RCoFunDom rco) (DRCFunDom d) = DRCFunDom (devoidRShift c m rco d)
devoidRShift c m (RCoFunInst rco _) (DRCFunInst d) = DRCFunInst (devoidRShift c m rco d)
devoidRShift c m (RCoInstR rco _) (DRCInstR d) = DRCInstR (devoidRShift c m rco d)
devoidRShift c m (RCoCoInst rco co) (DRCCoInst d1 d2) = DRCCoInst (devoidRShift c m rco d1) (devoidShift c m co d2)
devoidRShift c m (RCoRCoArrL rco) (DRCRCoArrL d) = DRCRCoArrL (devoidRShift c m rco d)
devoidRShift c m (RCoRCoArrR rco) (DRCRCoArrR d) = DRCRCoArrR (devoidRShift c m rco d)
devoidRShift c m (RCoRCoInst rco r2) (DRCRCoInst d1 d2) = DRCRCoInst (devoidRShift c m rco d1) (devoidRShift c m r2 d2)
devoidRShift c m (RCoField _ _ _ kos _ rco) (DRCField dkos drco) =
    DRCField (devoidRArgsShift c m kos dkos) (devoidRShift c m rco drco)
devoidRShift c m (RCoSizeArr c1 r2) (DRCSizeArr d1 d2) =
    DRCSizeArr (devoidShift c m c1 d1) (devoidRShift c m r2 d2)
devoidRShift c m (RCoSizeArrCod rco) (DRCSizeArrCod d) =
    DRCSizeArrCod (devoidRShift c m rco d)

-- | Shifting preserves 'DevoidRArg' with 'insertMask'.
devoidRArgShift ::
    foreach (c :: Nat) (m :: List Bool) (rarg :: RArg) ->
    DevoidRArg m rarg ->
    DevoidRArg (insertMask c m) (shiftRArg c rarg)
devoidRArgShift c m (RANom co) (DRANom d) = DRANom (devoidShift c m co d)
devoidRArgShift c m (RARep rco) (DRARep d) = DRARep (devoidRShift c m rco d)
devoidRArgShift _ _ (RAPhant _ _) DRAPhant = DRAPhant
devoidRArgShift _ _ (RASizeOrd _) DRASizeOrd = DRASizeOrd
devoidRArgShift _ _ (RASizeSub _) DRASizeSub = DRASizeSub

-- | Shifting preserves 'DevoidRArgs' with 'insertMask'.
devoidRArgsShift ::
    foreach (c :: Nat) (m :: List Bool) (rargs :: List RArg) ->
    DevoidRArgs m rargs ->
    DevoidRArgs (insertMask c m) (shiftRArgs c rargs)
devoidRArgsShift _ _ [] DRAsNil = DRAsNil
devoidRArgsShift c m (rarg : rargs) (DRAsCons d ds) = DRAsCons (devoidRArgShift c m rarg d) (devoidRArgsShift c m rargs ds)

-- | Shifting preserves 'DevoidCo' with 'insertMaskWith'.
devoidShiftWith ::
    foreach (b :: Bool) (c :: Nat) (m :: List Bool) (co :: Co) ->
    DevoidCo m co ->
    DevoidCo (insertMaskWith b c m) (shiftCo c co)
devoidShiftWith b c m (CoVar x) (DCVar eq) = case lookupInsertMaskWith b c m x of Refl -> DCVar eq
devoidShiftWith _ _ _ (CoRefl _) DCRefl = DCRefl
devoidShiftWith b c m (CoSym co) (DCSym d) = DCSym (devoidShiftWith b c m co d)
devoidShiftWith b c m (CoTrans c1 c2) (DCTrans d1 d2) = DCTrans (devoidShiftWith b c m c1 d1) (devoidShiftWith b c m c2 d2)
devoidShiftWith b c m (CoCon _ cs) (DCCon d) = DCCon (devoidCosShiftWith b c m cs d)
devoidShiftWith _ _ _ (CoFamily _ _ _ _) DCFamily = DCFamily
devoidShiftWith b c m (CoFamilyCong _ cs) (DCFamilyCong d) = DCFamilyCong (devoidCosShiftWith b c m cs d)
devoidShiftWith b c m (CoApp c1 c2) (DCApp d1 d2) = DCApp (devoidShiftWith b c m c1 d1) (devoidShiftWith b c m c2 d2)
devoidShiftWith b c m (CoCApp c0 c1 c2) (DCCApp d0 d1 d2) =
    DCCApp (devoidShiftWith b c m c0 d0) (devoidShiftWith b c m c1 d1) (devoidShiftWith b c m c2 d2)
devoidShiftWith b c m (CoAppL co) (DCAppL d) = DCAppL (devoidShiftWith b c m co d)
devoidShiftWith b c m (CoAppR co) (DCAppR d) = DCAppR (devoidShiftWith b c m co d)
devoidShiftWith b c m (CoPro _ _ _ cs) (DCPro d) = DCPro (devoidCosShiftWith b c m cs d)
devoidShiftWith _ _ _ (CoStep _ _) DCStep = DCStep
devoidShiftWith b c m (CoNth _ co) (DCNth d) = DCNth (devoidShiftWith b c m co d)
devoidShiftWith b c m (CoCall _ cs) (DCCall d) = DCCall (devoidCosShiftWith b c m cs d)
devoidShiftWith b c m (CoCase _ r s ks) (DCCase dr ds dks) =
    DCCase (devoidShiftWith b c m r dr) (devoidShiftWith b c m s ds) (devoidCosShiftWith b c m ks dks)
devoidShiftWith b c m (CoCaseR _ i k1 k2 r s ks) (DCCaseR di dk1 dk2 dr ds dks) =
    DCCaseR
        (devoidShiftWith b c m i di)
        (devoidShiftWith b c m k1 dk1)
        (devoidShiftWith b c m k2 dk2)
        (devoidShiftWith b c m r dr)
        (devoidShiftWith b c m s ds)
        (devoidCosShiftWith b c m ks dks)
devoidShiftWith b c m (CoFieldR _ _ _ kos _ rco) (DCFieldR dkos drco) =
    DCFieldR (devoidRArgsShiftWith b c m kos dkos) (devoidRShiftWith b c m rco drco)
devoidShiftWith b c m (CoCoArrL rco) (DCCoArrL d) = DCCoArrL (devoidRShiftWith b c m rco d)
devoidShiftWith b c m (CoCoArrR rco) (DCCoArrR d) = DCCoArrR (devoidRShiftWith b c m rco d)
devoidShiftWith b c m (CoKindDom kco) (DCKindDom d) = DCKindDom (devoidKShiftWith b c m kco d)
devoidShiftWith b c m (CoMultMul c1 c2) (DCMultMul d1 d2) = DCMultMul (devoidShiftWith b c m c1 d1) (devoidShiftWith b c m c2 d2)
devoidShiftWith b c m (CoSelMult co) (DCSelMult d) = DCSelMult (devoidShiftWith b c m co d)
devoidShiftWith b c m (CoSelMultR rco) (DCSelMultR d) = DCSelMultR (devoidRShiftWith b c m rco d)
devoidShiftWith b c m (CoArr _ _ cpi c1 c2) (DCArr dp d1 d2) = DCArr (devoidShiftWith b c m cpi dp) (devoidShiftWith b c m c1 d1) (devoidShiftWith b c m c2 d2)
devoidShiftWith b c m (CoAll _ _ _ co) (DCAll d) = DCAll (devoidShiftWith b (Succ c) (False : m) co d)
devoidShiftWith b c m (CoAllD _ cm kco cb) (DCAllD dm dk db) =
    DCAllD (devoidShiftWith b c m cm dm) (devoidKShiftWith b c m kco dk) (devoidShiftWith b (Succ c) (False : m) cb db)
devoidShiftWith b c m (CoExists _ co) (DCExists d) = DCExists (devoidShiftWith b c m co d)
devoidShiftWith b c m (CoPi _ _ _ _ _ co) (DCPi d) = DCPi (devoidShiftWith b (Succ c) (False : m) co d)
devoidShiftWith b c m (CoPiD _ _ _ cpi c1 c2) (DCPiD dp d1 d2) =
    DCPiD (devoidShiftWith b c m cpi dp) (devoidShiftWith b c m c1 d1) (devoidShiftWith b (Succ c) (False : m) c2 d2)
devoidShiftWith b c m (CoCoArr e1 e2 body) (DCCoArr d1 d2 db) =
    DCCoArr (devoidShiftWith b c m e1 d1) (devoidShiftWith b c m e2 d2) (devoidShiftWith b (Succ c) (False : m) body db)
devoidShiftWith b c m (CoPiDom co) (DCPiDom d) = DCPiDom (devoidShiftWith b c m co d)
devoidShiftWith b c m (CoDom co) (DCDom d) = DCDom (devoidShiftWith b c m co d)
devoidShiftWith b c m (CoCod co) (DCCod d) = DCCod (devoidShiftWith b c m co d)
devoidShiftWith b c m (CoInst co arg) (DCInst d1 d2) = DCInst (devoidShiftWith b c m co d1) (devoidShiftWith b c m arg d2)
devoidShiftWith b c m (CoInstR co arg) (DCInstR d1 d2) = DCInstR (devoidShiftWith b c m co d1) (devoidShiftWith b c m arg d2)
devoidShiftWith b c m (CoCoInst co c1 c2) (DCCoInst d0 d1 d2) =
    DCCoInst (devoidShiftWith b c m co d0) (devoidShiftWith b c m c1 d1) (devoidShiftWith b c m c2 d2)
devoidShiftWith b c m (CoGRefl _ co) (DCGRefl d) = DCGRefl (devoidShiftWith b c m co d)
devoidShiftWith b c m (CoGReflFun _ kco) (DCGReflFun d) = DCGReflFun (devoidKShiftWith b c m kco d)
devoidShiftWith b c m (CoLam _ _ ca cb) (DCLam da db) = DCLam (devoidShiftWith b c m ca da) (devoidShiftWith b (Succ c) (False : m) cb db)
devoidShiftWith b c m (CoLamR _ _ _ _ ca cb) (DCLamR da db) = DCLamR (devoidShiftWith b c m ca da) (devoidShiftWith b (Succ c) (False : m) cb db)
devoidShiftWith b c m (CoTLam _ kco cb) (DCTLam dk db) = DCTLam (devoidKShiftWith b c m kco dk) (devoidShiftWith b (Succ c) (False : m) cb db)
devoidShiftWith b c m (CoCoLam e1 e2 cb) (DCCoLam d1 d2 db) = DCCoLam (devoidShiftWith b c m e1 d1) (devoidShiftWith b c m e2 d2) (devoidShiftWith b (Succ c) (False : m) cb db)
devoidShiftWith b c m (CoFix ca cb) (DCFix da db) = DCFix (devoidShiftWith b c m ca da) (devoidShiftWith b (Succ c) (False : m) cb db)
devoidShiftWith b c m (CoLet _ ca ce cb) (DCLet da de db) = DCLet (devoidShiftWith b c m ca da) (devoidShiftWith b c m ce de) (devoidShiftWith b (Succ c) (False : m) cb db)
devoidShiftWith b c m (CoAbsurd r c1 c2) (DCAbsurd dr d1 d2) = DCAbsurd (devoidShiftWith b c m r dr) (devoidShiftWith b c m c1 d1) (devoidShiftWith b c m c2 d2)
devoidShiftWith b c m (CoSizeUp co) (DCSizeUp d) = DCSizeUp (devoidShiftWith b c m co d)
devoidShiftWith b c m (CoSizeUpDom co) (DCSizeUpDom d) = DCSizeUpDom (devoidShiftWith b c m co d)
devoidShiftWith b c m (CoSizeMax c1 c2) (DCSizeMax d1 d2) = DCSizeMax (devoidShiftWith b c m c1 d1) (devoidShiftWith b c m c2 d2)
devoidShiftWith b c m (CoSizeFin co) (DCSizeFin d) = DCSizeFin (devoidShiftWith b c m co d)
devoidShiftWith b c m (CoSizeFinDom co) (DCSizeFinDom d) = DCSizeFinDom (devoidShiftWith b c m co d)
devoidShiftWith b c m (CoSizeLt _ c1 c2) (DCSizeLt d1 d2) = DCSizeLt (devoidShiftWith b c m c1 d1) (devoidShiftWith b c m c2 d2)
devoidShiftWith b c m (CoSizeLe _ c1 c2) (DCSizeLe d1 d2) = DCSizeLe (devoidShiftWith b c m c1 d1) (devoidShiftWith b c m c2 d2)
devoidShiftWith b c m (CoSizeOrdL co) (DCSizeOrdL d) = DCSizeOrdL (devoidShiftWith b c m co d)
devoidShiftWith b c m (CoSizeOrdR co) (DCSizeOrdR d) = DCSizeOrdR (devoidShiftWith b c m co d)
devoidShiftWith b c m (CoSizeSub c1 c2) (DCSizeSub d1 d2) = DCSizeSub (devoidShiftWith b c m c1 d1) (devoidShiftWith b c m c2 d2)
devoidShiftWith b c m (CoSizeSubL co) (DCSizeSubL d) = DCSizeSubL (devoidShiftWith b c m co d)
devoidShiftWith b c m (CoSizeSubR co) (DCSizeSubR d) = DCSizeSubR (devoidShiftWith b c m co d)
devoidShiftWith b c m (CoDelayed _ c1 c2) (DCDelayed d1 d2) = DCDelayed (devoidShiftWith b c m c1 d1) (devoidShiftWith b c m c2 d2)
devoidShiftWith b c m (CoDelayedSize rco) (DCDelayedSize d) = DCDelayedSize (devoidRShiftWith b c m rco d)
devoidShiftWith b c m (CoDelayedFn rco) (DCDelayedFn d) = DCDelayedFn (devoidRShiftWith b c m rco d)
devoidShiftWith b c m (CoSizeArr c1 c2) (DCSizeArr d1 d2) = DCSizeArr (devoidShiftWith b c m c1 d1) (devoidShiftWith b c m c2 d2)
devoidShiftWith b c m (CoSizeArrDom rco) (DCSizeArrDom d) = DCSizeArrDom (devoidRShiftWith b c m rco d)
devoidShiftWith b c m (CoSizeArrCod co) (DCSizeArrCod d) = DCSizeArrCod (devoidShiftWith b c m co d)

-- | Shifting preserves 'DevoidCos' with 'insertMaskWith'.
devoidCosShiftWith ::
    foreach (b :: Bool) (c :: Nat) (m :: List Bool) (cs :: List Co) ->
    DevoidCos m cs ->
    DevoidCos (insertMaskWith b c m) (shiftCos c cs)
devoidCosShiftWith _ _ _ [] DCsNil = DCsNil
devoidCosShiftWith b c m (co : cs) (DCsCons d ds) = DCsCons (devoidShiftWith b c m co d) (devoidCosShiftWith b c m cs ds)

-- | Shifting preserves 'DevoidKCo' with 'insertMaskWith'.
devoidKShiftWith ::
    foreach (b :: Bool) (c :: Nat) (m :: List Bool) (kco :: KCo) ->
    DevoidKCo m kco ->
    DevoidKCo (insertMaskWith b c m) (shiftKCo c kco)
devoidKShiftWith _ _ _ (KCoRefl _) DKCRefl = DKCRefl
devoidKShiftWith b c m (KCoSym kc) (DKCSym d) = DKCSym (devoidKShiftWith b c m kc d)
devoidKShiftWith b c m (KCoTrans kc1 kc2) (DKCTrans d1 d2) = DKCTrans (devoidKShiftWith b c m kc1 d1) (devoidKShiftWith b c m kc2 d2)
devoidKShiftWith b c m (KCoTy co) (DKCTy d) = DKCTy (devoidShiftWith b c m co d)
devoidKShiftWith b c m (KCoFunK cm kc1 kc2) (DKCFun dm d1 d2) =
    DKCFun (devoidShiftWith b c m cm dm) (devoidKShiftWith b c m kc1 d1) (devoidKShiftWith b (Succ c) (False : m) kc2 d2)
devoidKShiftWith b c m (KCoCoFun e1 e2 kc) (DKCCoFun d1 d2 dk) =
    DKCCoFun (devoidShiftWith b c m e1 d1) (devoidShiftWith b c m e2 d2) (devoidKShiftWith b (Succ c) (False : m) kc dk)
devoidKShiftWith b c m (KCoAllDom rco) (DKCAllDom d) = DKCAllDom (devoidRShiftWith b c m rco d)

-- | Shifting preserves 'DevoidRCo' with 'insertMaskWith'.
devoidRShiftWith ::
    foreach (b :: Bool) (c :: Nat) (m :: List Bool) (rco :: RCo) ->
    DevoidRCo m rco ->
    DevoidRCo (insertMaskWith b c m) (shiftRCo c rco)
devoidRShiftWith b c m (RCoVar x) (DRCVar eq) = case lookupInsertMaskWith b c m x of Refl -> DRCVar eq
devoidRShiftWith _ _ _ (RCoRefl _) DRCRefl = DRCRefl
devoidRShiftWith b c m (RCoPackPush _ _ _ rco) (DRCPackPush d) = DRCPackPush (devoidRShiftWith b c m rco d)
devoidRShiftWith _ _ _ (RCoReplay _ _ _ _) DRCReplay = DRCReplay
devoidRShiftWith b c m (RCoSym rco) (DRCSym d) = DRCSym (devoidRShiftWith b c m rco d)
devoidRShiftWith b c m (RCoTrans r1 r2) (DRCTrans d1 d2) = DRCTrans (devoidRShiftWith b c m r1 d1) (devoidRShiftWith b c m r2 d2)
devoidRShiftWith b c m (RCoSub co) (DRCSub d) = DRCSub (devoidShiftWith b c m co d)
devoidRShiftWith _ _ _ (RCoNew _ _) DRCNew = DRCNew
devoidRShiftWith b c m (RCoArr _ _ cpi r1 r2) (DRCArr dp d1 d2) = DRCArr (devoidShiftWith b c m cpi dp) (devoidRShiftWith b c m r1 d1) (devoidRShiftWith b c m r2 d2)
devoidRShiftWith b c m (RCoAll _ _ _ r) (DRCAll d) = DRCAll (devoidRShiftWith b (Succ c) (False : m) r d)
devoidRShiftWith b c m (RCoAllD _ cm kco r) (DRCAllD dm dk dr) =
    DRCAllD (devoidShiftWith b c m cm dm) (devoidKShiftWith b c m kco dk) (devoidRShiftWith b (Succ c) (False : m) r dr)
devoidRShiftWith b c m (RCoExists _ r) (DRCExists d) = DRCExists (devoidRShiftWith b c m r d)
devoidRShiftWith b c m (RCoPi _ _ _ _ _ r) (DRCPi d) = DRCPi (devoidRShiftWith b (Succ c) (False : m) r d)
devoidRShiftWith b c m (RCoPiD _ _ _ cpi c1 r2) (DRCPiD dp d1 d2) =
    DRCPiD (devoidShiftWith b c m cpi dp) (devoidShiftWith b c m c1 d1) (devoidRShiftWith b (Succ c) (False : m) r2 d2)
devoidRShiftWith b c m (RCoCon _ rargs) (DRCCon d) = DRCCon (devoidRArgsShiftWith b c m rargs d)
devoidRShiftWith b c m (RCoApp rco co) (DRCApp d1 d2) = DRCApp (devoidRShiftWith b c m rco d1) (devoidShiftWith b c m co d2)
devoidRShiftWith b c m (RCoDom rco) (DRCDom d) = DRCDom (devoidRShiftWith b c m rco d)
devoidRShiftWith b c m (RCoCod rco) (DRCCod d) = DRCCod (devoidRShiftWith b c m rco d)
devoidRShiftWith b c m (RCoInst rco _) (DRCInst d) = DRCInst (devoidRShiftWith b c m rco d)
devoidRShiftWith b c m (RCoInstK rco _) (DRCInstK d) = DRCInstK (devoidRShiftWith b c m rco d)
devoidRShiftWith b c m (RCoInstArr rco _) (DRCInstArr d) = DRCInstArr (devoidRShiftWith b c m rco d)
devoidRShiftWith b c m (RCoPiDom rco) (DRCPiDom d) = DRCPiDom (devoidRShiftWith b c m rco d)
devoidRShiftWith b c m (RCoFunDom rco) (DRCFunDom d) = DRCFunDom (devoidRShiftWith b c m rco d)
devoidRShiftWith b c m (RCoFunInst rco _) (DRCFunInst d) = DRCFunInst (devoidRShiftWith b c m rco d)
devoidRShiftWith b c m (RCoInstR rco _) (DRCInstR d) = DRCInstR (devoidRShiftWith b c m rco d)
devoidRShiftWith b c m (RCoCoInst rco co) (DRCCoInst d1 d2) = DRCCoInst (devoidRShiftWith b c m rco d1) (devoidShiftWith b c m co d2)
devoidRShiftWith b c m (RCoRCoArrL rco) (DRCRCoArrL d) = DRCRCoArrL (devoidRShiftWith b c m rco d)
devoidRShiftWith b c m (RCoRCoArrR rco) (DRCRCoArrR d) = DRCRCoArrR (devoidRShiftWith b c m rco d)
devoidRShiftWith b c m (RCoRCoInst rco r2) (DRCRCoInst d1 d2) = DRCRCoInst (devoidRShiftWith b c m rco d1) (devoidRShiftWith b c m r2 d2)
devoidRShiftWith b c m (RCoField _ _ _ kos _ rco) (DRCField dkos drco) =
    DRCField (devoidRArgsShiftWith b c m kos dkos) (devoidRShiftWith b c m rco drco)
devoidRShiftWith b c m (RCoSizeArr c1 r2) (DRCSizeArr d1 d2) =
    DRCSizeArr (devoidShiftWith b c m c1 d1) (devoidRShiftWith b c m r2 d2)
devoidRShiftWith b c m (RCoSizeArrCod rco) (DRCSizeArrCod d) =
    DRCSizeArrCod (devoidRShiftWith b c m rco d)

-- | Shifting preserves 'DevoidRArg' with 'insertMaskWith'.
devoidRArgShiftWith ::
    foreach (b :: Bool) (c :: Nat) (m :: List Bool) (rarg :: RArg) ->
    DevoidRArg m rarg ->
    DevoidRArg (insertMaskWith b c m) (shiftRArg c rarg)
devoidRArgShiftWith b c m (RANom co) (DRANom d) = DRANom (devoidShiftWith b c m co d)
devoidRArgShiftWith b c m (RARep rco) (DRARep d) = DRARep (devoidRShiftWith b c m rco d)
devoidRArgShiftWith _ _ _ (RAPhant _ _) DRAPhant = DRAPhant
devoidRArgShiftWith _ _ _ (RASizeOrd _) DRASizeOrd = DRASizeOrd
devoidRArgShiftWith _ _ _ (RASizeSub _) DRASizeSub = DRASizeSub

-- | Shifting preserves 'DevoidRArgs' with 'insertMaskWith'.
devoidRArgsShiftWith ::
    foreach (b :: Bool) (c :: Nat) (m :: List Bool) (rargs :: List RArg) ->
    DevoidRArgs m rargs ->
    DevoidRArgs (insertMaskWith b c m) (shiftRArgs c rargs)
devoidRArgsShiftWith _ _ _ [] DRAsNil = DRAsNil
devoidRArgsShiftWith b c m (rarg : rargs) (DRAsCons d ds) =
    DRAsCons (devoidRArgShiftWith b c m rarg d) (devoidRArgsShiftWith b c m rargs ds)

-- | Strengthening reverses 'devoidShift' on a shifted nominal coercion.
devoidUnshift ::
    foreach (c :: Nat) (m :: List Bool) (co :: Co) ->
    DevoidCo (insertMask c m) (shiftCo c co) ->
    DevoidCo m co
devoidUnshift c m (CoVar x) (DCVar eq) = case lookupInsertMask c m x of Refl -> DCVar eq
devoidUnshift _ _ (CoRefl _) DCRefl = DCRefl
devoidUnshift c m (CoSym co) (DCSym d) = DCSym (devoidUnshift c m co d)
devoidUnshift c m (CoTrans c1 c2) (DCTrans d1 d2) = DCTrans (devoidUnshift c m c1 d1) (devoidUnshift c m c2 d2)
devoidUnshift c m (CoCon _ cs) (DCCon d) = DCCon (devoidCosUnshift c m cs d)
devoidUnshift _ _ (CoFamily _ _ _ _) DCFamily = DCFamily
devoidUnshift c m (CoFamilyCong _ cs) (DCFamilyCong d) = DCFamilyCong (devoidCosUnshift c m cs d)
devoidUnshift c m (CoApp c1 c2) (DCApp d1 d2) = DCApp (devoidUnshift c m c1 d1) (devoidUnshift c m c2 d2)
devoidUnshift c m (CoCApp c0 c1 c2) (DCCApp d0 d1 d2) =
    DCCApp (devoidUnshift c m c0 d0) (devoidUnshift c m c1 d1) (devoidUnshift c m c2 d2)
devoidUnshift c m (CoAppL co) (DCAppL d) = DCAppL (devoidUnshift c m co d)
devoidUnshift c m (CoAppR co) (DCAppR d) = DCAppR (devoidUnshift c m co d)
devoidUnshift c m (CoPro _ _ _ cs) (DCPro d) = DCPro (devoidCosUnshift c m cs d)
devoidUnshift _ _ (CoStep _ _) DCStep = DCStep
devoidUnshift c m (CoNth _ co) (DCNth d) = DCNth (devoidUnshift c m co d)
devoidUnshift c m (CoCall _ cs) (DCCall d) = DCCall (devoidCosUnshift c m cs d)
devoidUnshift c m (CoCase _ r s ks) (DCCase dr ds dks) =
    DCCase (devoidUnshift c m r dr) (devoidUnshift c m s ds) (devoidCosUnshift c m ks dks)
devoidUnshift c m (CoCaseR _ i k1 k2 r s ks) (DCCaseR di dk1 dk2 dr ds dks) =
    DCCaseR
        (devoidUnshift c m i di)
        (devoidUnshift c m k1 dk1)
        (devoidUnshift c m k2 dk2)
        (devoidUnshift c m r dr)
        (devoidUnshift c m s ds)
        (devoidCosUnshift c m ks dks)
devoidUnshift c m (CoFieldR _ _ _ kos _ rco) (DCFieldR dkos drco) =
    DCFieldR (devoidRArgsUnshift c m kos dkos) (devoidRUnshift c m rco drco)
devoidUnshift c m (CoCoArrL rco) (DCCoArrL d) = DCCoArrL (devoidRUnshift c m rco d)
devoidUnshift c m (CoCoArrR rco) (DCCoArrR d) = DCCoArrR (devoidRUnshift c m rco d)
devoidUnshift c m (CoKindDom kco) (DCKindDom d) = DCKindDom (devoidKUnshift c m kco d)
devoidUnshift c m (CoMultMul c1 c2) (DCMultMul d1 d2) = DCMultMul (devoidUnshift c m c1 d1) (devoidUnshift c m c2 d2)
devoidUnshift c m (CoSelMult co) (DCSelMult d) = DCSelMult (devoidUnshift c m co d)
devoidUnshift c m (CoSelMultR rco) (DCSelMultR d) = DCSelMultR (devoidRUnshift c m rco d)
devoidUnshift c m (CoArr _ _ cpi c1 c2) (DCArr dp d1 d2) = DCArr (devoidUnshift c m cpi dp) (devoidUnshift c m c1 d1) (devoidUnshift c m c2 d2)
devoidUnshift c m (CoAll _ _ _ co) (DCAll d) = DCAll (devoidUnshift (Succ c) (False : m) co d)
devoidUnshift c m (CoAllD _ cm kco cb) (DCAllD dm dk db) =
    DCAllD (devoidUnshift c m cm dm) (devoidKUnshift c m kco dk) (devoidUnshift (Succ c) (False : m) cb db)
devoidUnshift c m (CoExists _ co) (DCExists d) = DCExists (devoidUnshift c m co d)
devoidUnshift c m (CoPi _ _ _ _ _ co) (DCPi d) = DCPi (devoidUnshift (Succ c) (False : m) co d)
devoidUnshift c m (CoPiD _ _ _ cpi c1 c2) (DCPiD dp d1 d2) =
    DCPiD (devoidUnshift c m cpi dp) (devoidUnshift c m c1 d1) (devoidUnshift (Succ c) (False : m) c2 d2)
devoidUnshift c m (CoCoArr e1 e2 b) (DCCoArr d1 d2 db) =
    DCCoArr (devoidUnshift c m e1 d1) (devoidUnshift c m e2 d2) (devoidUnshift (Succ c) (False : m) b db)
devoidUnshift c m (CoPiDom co) (DCPiDom d) = DCPiDom (devoidUnshift c m co d)
devoidUnshift c m (CoDom co) (DCDom d) = DCDom (devoidUnshift c m co d)
devoidUnshift c m (CoCod co) (DCCod d) = DCCod (devoidUnshift c m co d)
devoidUnshift c m (CoInst co arg) (DCInst d1 d2) = DCInst (devoidUnshift c m co d1) (devoidUnshift c m arg d2)
devoidUnshift c m (CoInstR co arg) (DCInstR d1 d2) = DCInstR (devoidUnshift c m co d1) (devoidUnshift c m arg d2)
devoidUnshift c m (CoCoInst co c1 c2) (DCCoInst d0 d1 d2) =
    DCCoInst (devoidUnshift c m co d0) (devoidUnshift c m c1 d1) (devoidUnshift c m c2 d2)
devoidUnshift c m (CoGRefl _ co) (DCGRefl d) = DCGRefl (devoidUnshift c m co d)
devoidUnshift c m (CoGReflFun _ kco) (DCGReflFun d) = DCGReflFun (devoidKUnshift c m kco d)
devoidUnshift c m (CoLam _ _ ca cb) (DCLam da db) = DCLam (devoidUnshift c m ca da) (devoidUnshift (Succ c) (False : m) cb db)
devoidUnshift c m (CoLamR _ _ _ _ ca cb) (DCLamR da db) = DCLamR (devoidUnshift c m ca da) (devoidUnshift (Succ c) (False : m) cb db)
devoidUnshift c m (CoTLam _ kco cb) (DCTLam dk db) = DCTLam (devoidKUnshift c m kco dk) (devoidUnshift (Succ c) (False : m) cb db)
devoidUnshift c m (CoCoLam e1 e2 cb) (DCCoLam d1 d2 db) = DCCoLam (devoidUnshift c m e1 d1) (devoidUnshift c m e2 d2) (devoidUnshift (Succ c) (False : m) cb db)
devoidUnshift c m (CoFix ca cb) (DCFix da db) = DCFix (devoidUnshift c m ca da) (devoidUnshift (Succ c) (False : m) cb db)
devoidUnshift c m (CoLet _ ca ce cb) (DCLet da de db) = DCLet (devoidUnshift c m ca da) (devoidUnshift c m ce de) (devoidUnshift (Succ c) (False : m) cb db)
devoidUnshift c m (CoAbsurd r c1 c2) (DCAbsurd dr d1 d2) = DCAbsurd (devoidUnshift c m r dr) (devoidUnshift c m c1 d1) (devoidUnshift c m c2 d2)
devoidUnshift c m (CoSizeUp co) (DCSizeUp d) = DCSizeUp (devoidUnshift c m co d)
devoidUnshift c m (CoSizeUpDom co) (DCSizeUpDom d) = DCSizeUpDom (devoidUnshift c m co d)
devoidUnshift c m (CoSizeMax c1 c2) (DCSizeMax d1 d2) = DCSizeMax (devoidUnshift c m c1 d1) (devoidUnshift c m c2 d2)
devoidUnshift c m (CoSizeFin co) (DCSizeFin d) = DCSizeFin (devoidUnshift c m co d)
devoidUnshift c m (CoSizeFinDom co) (DCSizeFinDom d) = DCSizeFinDom (devoidUnshift c m co d)
devoidUnshift c m (CoSizeLt _ c1 c2) (DCSizeLt d1 d2) = DCSizeLt (devoidUnshift c m c1 d1) (devoidUnshift c m c2 d2)
devoidUnshift c m (CoSizeLe _ c1 c2) (DCSizeLe d1 d2) = DCSizeLe (devoidUnshift c m c1 d1) (devoidUnshift c m c2 d2)
devoidUnshift c m (CoSizeOrdL co) (DCSizeOrdL d) = DCSizeOrdL (devoidUnshift c m co d)
devoidUnshift c m (CoSizeOrdR co) (DCSizeOrdR d) = DCSizeOrdR (devoidUnshift c m co d)
devoidUnshift c m (CoSizeSub c1 c2) (DCSizeSub d1 d2) = DCSizeSub (devoidUnshift c m c1 d1) (devoidUnshift c m c2 d2)
devoidUnshift c m (CoSizeSubL co) (DCSizeSubL d) = DCSizeSubL (devoidUnshift c m co d)
devoidUnshift c m (CoSizeSubR co) (DCSizeSubR d) = DCSizeSubR (devoidUnshift c m co d)
devoidUnshift c m (CoDelayed _ c1 c2) (DCDelayed d1 d2) = DCDelayed (devoidUnshift c m c1 d1) (devoidUnshift c m c2 d2)
devoidUnshift c m (CoDelayedSize rco) (DCDelayedSize d) = DCDelayedSize (devoidRUnshift c m rco d)
devoidUnshift c m (CoDelayedFn rco) (DCDelayedFn d) = DCDelayedFn (devoidRUnshift c m rco d)
devoidUnshift c m (CoSizeArr c1 c2) (DCSizeArr d1 d2) = DCSizeArr (devoidUnshift c m c1 d1) (devoidUnshift c m c2 d2)
devoidUnshift c m (CoSizeArrDom rco) (DCSizeArrDom d) = DCSizeArrDom (devoidRUnshift c m rco d)
devoidUnshift c m (CoSizeArrCod co) (DCSizeArrCod d) = DCSizeArrCod (devoidUnshift c m co d)

-- | Strengthening reverses 'devoidCosShift'.
devoidCosUnshift ::
    foreach (c :: Nat) (m :: List Bool) (cs :: List Co) ->
    DevoidCos (insertMask c m) (shiftCos c cs) ->
    DevoidCos m cs
devoidCosUnshift _ _ [] DCsNil = DCsNil
devoidCosUnshift c m (co : cs) (DCsCons d ds) = DCsCons (devoidUnshift c m co d) (devoidCosUnshift c m cs ds)

-- | Strengthening reverses 'devoidKShift'.
devoidKUnshift ::
    foreach (c :: Nat) (m :: List Bool) (kco :: KCo) ->
    DevoidKCo (insertMask c m) (shiftKCo c kco) ->
    DevoidKCo m kco
devoidKUnshift _ _ (KCoRefl _) DKCRefl = DKCRefl
devoidKUnshift c m (KCoSym kc) (DKCSym d) = DKCSym (devoidKUnshift c m kc d)
devoidKUnshift c m (KCoTrans kc1 kc2) (DKCTrans d1 d2) = DKCTrans (devoidKUnshift c m kc1 d1) (devoidKUnshift c m kc2 d2)
devoidKUnshift c m (KCoTy co) (DKCTy d) = DKCTy (devoidUnshift c m co d)
devoidKUnshift c m (KCoFunK cm kc1 kc2) (DKCFun dm d1 d2) =
    DKCFun (devoidUnshift c m cm dm) (devoidKUnshift c m kc1 d1) (devoidKUnshift (Succ c) (False : m) kc2 d2)
devoidKUnshift c m (KCoCoFun e1 e2 kc) (DKCCoFun d1 d2 dk) =
    DKCCoFun (devoidUnshift c m e1 d1) (devoidUnshift c m e2 d2) (devoidKUnshift (Succ c) (False : m) kc dk)
devoidKUnshift c m (KCoAllDom rco) (DKCAllDom d) = DKCAllDom (devoidRUnshift c m rco d)

-- | Strengthening reverses 'devoidRShift'.
devoidRUnshift ::
    foreach (c :: Nat) (m :: List Bool) (rco :: RCo) ->
    DevoidRCo (insertMask c m) (shiftRCo c rco) ->
    DevoidRCo m rco
devoidRUnshift c m (RCoVar x) (DRCVar eq) = case lookupInsertMask c m x of Refl -> DRCVar eq
devoidRUnshift _ _ (RCoRefl _) DRCRefl = DRCRefl
devoidRUnshift c m (RCoPackPush _ _ _ rco) (DRCPackPush d) = DRCPackPush (devoidRUnshift c m rco d)
devoidRUnshift _ _ (RCoReplay _ _ _ _) DRCReplay = DRCReplay
devoidRUnshift c m (RCoSym rco) (DRCSym d) = DRCSym (devoidRUnshift c m rco d)
devoidRUnshift c m (RCoTrans r1 r2) (DRCTrans d1 d2) = DRCTrans (devoidRUnshift c m r1 d1) (devoidRUnshift c m r2 d2)
devoidRUnshift c m (RCoSub co) (DRCSub d) = DRCSub (devoidUnshift c m co d)
devoidRUnshift _ _ (RCoNew _ _) DRCNew = DRCNew
devoidRUnshift c m (RCoArr _ _ cpi r1 r2) (DRCArr dp d1 d2) = DRCArr (devoidUnshift c m cpi dp) (devoidRUnshift c m r1 d1) (devoidRUnshift c m r2 d2)
devoidRUnshift c m (RCoAll _ _ _ r) (DRCAll d) = DRCAll (devoidRUnshift (Succ c) (False : m) r d)
devoidRUnshift c m (RCoAllD _ cm kco r) (DRCAllD dm dk dr) =
    DRCAllD (devoidUnshift c m cm dm) (devoidKUnshift c m kco dk) (devoidRUnshift (Succ c) (False : m) r dr)
devoidRUnshift c m (RCoExists _ r) (DRCExists d) = DRCExists (devoidRUnshift c m r d)
devoidRUnshift c m (RCoPi _ _ _ _ _ r) (DRCPi d) = DRCPi (devoidRUnshift (Succ c) (False : m) r d)
devoidRUnshift c m (RCoPiD _ _ _ cpi c1 r2) (DRCPiD dp d1 d2) =
    DRCPiD (devoidUnshift c m cpi dp) (devoidUnshift c m c1 d1) (devoidRUnshift (Succ c) (False : m) r2 d2)
devoidRUnshift c m (RCoCon _ rargs) (DRCCon d) = DRCCon (devoidRArgsUnshift c m rargs d)
devoidRUnshift c m (RCoApp rco co) (DRCApp d1 d2) = DRCApp (devoidRUnshift c m rco d1) (devoidUnshift c m co d2)
devoidRUnshift c m (RCoDom rco) (DRCDom d) = DRCDom (devoidRUnshift c m rco d)
devoidRUnshift c m (RCoCod rco) (DRCCod d) = DRCCod (devoidRUnshift c m rco d)
devoidRUnshift c m (RCoInst rco _) (DRCInst d) = DRCInst (devoidRUnshift c m rco d)
devoidRUnshift c m (RCoInstK rco _) (DRCInstK d) = DRCInstK (devoidRUnshift c m rco d)
devoidRUnshift c m (RCoInstArr rco _) (DRCInstArr d) = DRCInstArr (devoidRUnshift c m rco d)
devoidRUnshift c m (RCoPiDom rco) (DRCPiDom d) = DRCPiDom (devoidRUnshift c m rco d)
devoidRUnshift c m (RCoFunDom rco) (DRCFunDom d) = DRCFunDom (devoidRUnshift c m rco d)
devoidRUnshift c m (RCoFunInst rco _) (DRCFunInst d) = DRCFunInst (devoidRUnshift c m rco d)
devoidRUnshift c m (RCoInstR rco _) (DRCInstR d) = DRCInstR (devoidRUnshift c m rco d)
devoidRUnshift c m (RCoCoInst rco co) (DRCCoInst d1 d2) = DRCCoInst (devoidRUnshift c m rco d1) (devoidUnshift c m co d2)
devoidRUnshift c m (RCoRCoArrL rco) (DRCRCoArrL d) = DRCRCoArrL (devoidRUnshift c m rco d)
devoidRUnshift c m (RCoRCoArrR rco) (DRCRCoArrR d) = DRCRCoArrR (devoidRUnshift c m rco d)
devoidRUnshift c m (RCoRCoInst rco r2) (DRCRCoInst d1 d2) = DRCRCoInst (devoidRUnshift c m rco d1) (devoidRUnshift c m r2 d2)
devoidRUnshift c m (RCoField _ _ _ kos _ rco) (DRCField dkos drco) =
    DRCField (devoidRArgsUnshift c m kos dkos) (devoidRUnshift c m rco drco)
devoidRUnshift c m (RCoSizeArr c1 r2) (DRCSizeArr d1 d2) =
    DRCSizeArr (devoidUnshift c m c1 d1) (devoidRUnshift c m r2 d2)
devoidRUnshift c m (RCoSizeArrCod rco) (DRCSizeArrCod d) =
    DRCSizeArrCod (devoidRUnshift c m rco d)

-- | Strengthening reverses 'devoidRArgShift'.
devoidRArgUnshift ::
    foreach (c :: Nat) (m :: List Bool) (rarg :: RArg) ->
    DevoidRArg (insertMask c m) (shiftRArg c rarg) ->
    DevoidRArg m rarg
devoidRArgUnshift c m (RANom co) (DRANom d) = DRANom (devoidUnshift c m co d)
devoidRArgUnshift c m (RARep rco) (DRARep d) = DRARep (devoidRUnshift c m rco d)
devoidRArgUnshift _ _ (RAPhant _ _) DRAPhant = DRAPhant
devoidRArgUnshift _ _ (RASizeOrd _) DRASizeOrd = DRASizeOrd
devoidRArgUnshift _ _ (RASizeSub _) DRASizeSub = DRASizeSub

-- | Strengthening reverses 'devoidRArgsShift'.
devoidRArgsUnshift ::
    foreach (c :: Nat) (m :: List Bool) (rargs :: List RArg) ->
    DevoidRArgs (insertMask c m) (shiftRArgs c rargs) ->
    DevoidRArgs m rargs
devoidRArgsUnshift _ _ [] DRAsNil = DRAsNil
devoidRArgsUnshift c m (rarg : rargs) (DRAsCons d ds) =
    DRAsCons (devoidRArgUnshift c m rarg d) (devoidRArgsUnshift c m rargs ds)

-- | 'replCo' commutes with 'shiftRepl'.
replCoShift :: foreach (c :: Nat) (s :: Repl) -> replCo (shiftRepl c s) :~: shiftCo c (replCo s)
replCoShift _ (Repl _ (RANom _) _) = Refl
replCoShift _ (Repl _ (RARep _) _) = Refl
replCoShift _ (Repl _ (RAPhant _ _) _) = Refl
replCoShift _ (Repl _ (RASizeOrd _) _) = Refl
replCoShift _ (Repl _ (RASizeSub _) _) = Refl

-- | 'replRCo' commutes with 'shiftRepl'.
replRCoShift :: foreach (c :: Nat) (s :: Repl) -> replRCo (shiftRepl c s) :~: shiftRCo c (replRCo s)
replRCoShift _ (Repl _ (RANom _) _) = Refl
replRCoShift _ (Repl _ (RARep _) _) = Refl
replRCoShift _ (Repl _ (RAPhant _ _) _) = Refl
replRCoShift _ (Repl _ (RASizeOrd _) _) = Refl
replRCoShift _ (Repl _ (RASizeSub _) _) = Refl

-- | Lookup in a 'deleteMask'-shrunk mask agrees with the pre-thickening lookup.
lookupDeleteMaskThick ::
    foreach (c :: Nat) (m :: List Bool) (x :: Nat) (y :: Nat) ->
    thick c x :~: Just y ->
    lookupMask (deleteMask c m) y :~: lookupMask m x
lookupDeleteMaskThick Zero _ Zero _ eq = case eq of {}
lookupDeleteMaskThick Zero [] (Succ _) _ Refl = Refl
lookupDeleteMaskThick Zero (_ : _) (Succ _) _ Refl = Refl
lookupDeleteMaskThick (Succ _) [] Zero _ Refl = Refl
lookupDeleteMaskThick (Succ _) (_ : _) Zero _ Refl = Refl
lookupDeleteMaskThick (Succ c) m (Succ x) y eq = case thick c x of
    Nothing -> case eq of {}
    Just z -> case eq of
        Refl -> case m of
            [] -> Refl
            _ : m' -> lookupDeleteMaskThick c m' x z Refl

-- | Helper for 'devoidSubst' on a nominal coercion variable.
devoidSubstCoVar ::
    foreach (c :: Nat) (m :: List Bool) (s :: Repl) (x :: Nat) (r :: Maybe Nat) ->
    thick c x :~: r ->
    lookupMask m x :~: False ->
    DevoidCo (deleteMask c m) (replCo s) ->
    DevoidCo (deleteMask c m) (substCoVar s r)
devoidSubstCoVar _ _ _ _ Nothing _ _ adCo = adCo
devoidSubstCoVar c m _ x (Just y) eqT eqM _ = case lookupDeleteMaskThick c m x y eqT of
    Refl -> DCVar eqM

-- | Helper for 'devoidRSubst' on a representational coercion variable.
devoidSubstRCoVar ::
    foreach (c :: Nat) (m :: List Bool) (s :: Repl) (x :: Nat) (r :: Maybe Nat) ->
    thick c x :~: r ->
    lookupMask m x :~: False ->
    DevoidRCo (deleteMask c m) (replRCo s) ->
    DevoidRCo (deleteMask c m) (substRCoVar s r)
devoidSubstRCoVar _ _ _ _ Nothing _ _ adRCo = adRCo
devoidSubstRCoVar c m _ x (Just y) eqT eqM _ = case lookupDeleteMaskThick c m x y eqT of
    Refl -> DRCVar eqM

-- | Substitution preserves 'DevoidCo' when the replacement coercions satisfy 'deleteMask'.
devoidSubst ::
    foreach (c :: Nat) (m :: List Bool) (s :: Repl) (co :: Co) ->
    DevoidCo (deleteMask c m) (replCo s) ->
    DevoidRCo (deleteMask c m) (replRCo s) ->
    DevoidCo m co ->
    DevoidCo (deleteMask c m) (substCo c s co)
devoidSubst c m s (CoVar x) adCo _ (DCVar eq) = devoidSubstCoVar c m s x (thick c x) Refl eq adCo
devoidSubst _ _ _ (CoRefl _) _ _ DCRefl = DCRefl
devoidSubst c m s (CoSym co) adCo adRCo (DCSym d) = DCSym (devoidSubst c m s co adCo adRCo d)
devoidSubst c m s (CoTrans c1 c2) adCo adRCo (DCTrans d1 d2) =
    DCTrans (devoidSubst c m s c1 adCo adRCo d1) (devoidSubst c m s c2 adCo adRCo d2)
devoidSubst c m s (CoCon _ cs) adCo adRCo (DCCon d) = DCCon (devoidCosSubst c m s cs adCo adRCo d)
devoidSubst _ _ _ (CoFamily _ _ _ _) _ _ DCFamily = DCFamily
devoidSubst c m s (CoFamilyCong _ cs) adCo adRCo (DCFamilyCong d) = DCFamilyCong (devoidCosSubst c m s cs adCo adRCo d)
devoidSubst c m s (CoApp c1 c2) adCo adRCo (DCApp d1 d2) =
    DCApp (devoidSubst c m s c1 adCo adRCo d1) (devoidSubst c m s c2 adCo adRCo d2)
devoidSubst c m s (CoCApp c0 c1 c2) adCo adRCo (DCCApp d0 d1 d2) =
    DCCApp (devoidSubst c m s c0 adCo adRCo d0) (devoidSubst c m s c1 adCo adRCo d1) (devoidSubst c m s c2 adCo adRCo d2)
devoidSubst c m s (CoAppL co) adCo adRCo (DCAppL d) = DCAppL (devoidSubst c m s co adCo adRCo d)
devoidSubst c m s (CoAppR co) adCo adRCo (DCAppR d) = DCAppR (devoidSubst c m s co adCo adRCo d)
devoidSubst c m s (CoPro _ _ _ cs) adCo adRCo (DCPro d) = DCPro (devoidCosSubst c m s cs adCo adRCo d)
devoidSubst _ _ _ (CoStep _ _) _ _ DCStep = DCStep
devoidSubst c m s (CoNth _ co) adCo adRCo (DCNth d) = DCNth (devoidSubst c m s co adCo adRCo d)
devoidSubst c m s (CoCall _ cs) adCo adRCo (DCCall d) = DCCall (devoidCosSubst c m s cs adCo adRCo d)
devoidSubst c m s (CoCase _ r sw ks) adCo adRCo (DCCase dr dsw dks) =
    DCCase (devoidSubst c m s r adCo adRCo dr) (devoidSubst c m s sw adCo adRCo dsw) (devoidCosSubst c m s ks adCo adRCo dks)
devoidSubst c m s (CoCaseR _ i k1 k2 r sw ks) adCo adRCo (DCCaseR di dk1 dk2 dr dsw dks) =
    DCCaseR
        (devoidSubst c m s i adCo adRCo di)
        (devoidSubst c m s k1 adCo adRCo dk1)
        (devoidSubst c m s k2 adCo adRCo dk2)
        (devoidSubst c m s r adCo adRCo dr)
        (devoidSubst c m s sw adCo adRCo dsw)
        (devoidCosSubst c m s ks adCo adRCo dks)
devoidSubst c m s (CoFieldR _ _ _ kos _ rco) adCo adRCo (DCFieldR dkos drco) =
    DCFieldR (devoidRArgsSubst c m s kos adCo adRCo dkos) (devoidRSubst c m s rco adCo adRCo drco)
devoidSubst c m s (CoCoArrL rco) adCo adRCo (DCCoArrL d) = DCCoArrL (devoidRSubst c m s rco adCo adRCo d)
devoidSubst c m s (CoCoArrR rco) adCo adRCo (DCCoArrR d) = DCCoArrR (devoidRSubst c m s rco adCo adRCo d)
devoidSubst c m s (CoKindDom kco) adCo adRCo (DCKindDom d) = DCKindDom (devoidKSubst c m s kco adCo adRCo d)
devoidSubst c m s (CoMultMul c1 c2) adCo adRCo (DCMultMul d1 d2) =
    DCMultMul (devoidSubst c m s c1 adCo adRCo d1) (devoidSubst c m s c2 adCo adRCo d2)
devoidSubst c m s (CoSelMult co) adCo adRCo (DCSelMult d) = DCSelMult (devoidSubst c m s co adCo adRCo d)
devoidSubst c m s (CoSelMultR rco) adCo adRCo (DCSelMultR d) = DCSelMultR (devoidRSubst c m s rco adCo adRCo d)
devoidSubst c m s (CoArr _ _ cpi c1 c2) adCo adRCo (DCArr dp d1 d2) =
    DCArr (devoidSubst c m s cpi adCo adRCo dp) (devoidSubst c m s c1 adCo adRCo d1) (devoidSubst c m s c2 adCo adRCo d2)
devoidSubst c m s (CoAll _ _ _ co) adCo adRCo (DCAll d) = case replCoShift Zero s of
    Refl -> case replRCoShift Zero s of
        Refl ->
            DCAll
                ( devoidSubst
                    (Succ c)
                    (False : m)
                    (shiftRepl Zero s)
                    co
                    (devoidShiftWith False Zero (deleteMask c m) (replCo s) adCo)
                    (devoidRShiftWith False Zero (deleteMask c m) (replRCo s) adRCo)
                    d
                )
devoidSubst c m s (CoAllD _ cm kco cb) adCo adRCo (DCAllD dm dk db) = case replCoShift Zero s of
    Refl -> case replRCoShift Zero s of
        Refl ->
            DCAllD
                (devoidSubst c m s cm adCo adRCo dm)
                (devoidKSubst c m s kco adCo adRCo dk)
                ( devoidSubst
                    (Succ c)
                    (False : m)
                    (shiftRepl Zero s)
                    cb
                    (devoidShiftWith False Zero (deleteMask c m) (replCo s) adCo)
                    (devoidRShiftWith False Zero (deleteMask c m) (replRCo s) adRCo)
                    db
                )
devoidSubst c m s (CoExists _ co) adCo adRCo (DCExists d) = DCExists (devoidSubst c m s co adCo adRCo d)
devoidSubst c m s (CoPi _ _ _ _ _ co) adCo adRCo (DCPi d) = case replCoShift Zero s of
    Refl -> case replRCoShift Zero s of
        Refl ->
            DCPi
                ( devoidSubst
                    (Succ c)
                    (False : m)
                    (shiftRepl Zero s)
                    co
                    (devoidShiftWith False Zero (deleteMask c m) (replCo s) adCo)
                    (devoidRShiftWith False Zero (deleteMask c m) (replRCo s) adRCo)
                    d
                )
devoidSubst c m s (CoPiD _ _ _ cpi c1 c2) adCo adRCo (DCPiD dp d1 d2) = case replCoShift Zero s of
    Refl -> case replRCoShift Zero s of
        Refl ->
            DCPiD
                (devoidSubst c m s cpi adCo adRCo dp)
                (devoidSubst c m s c1 adCo adRCo d1)
                ( devoidSubst
                    (Succ c)
                    (False : m)
                    (shiftRepl Zero s)
                    c2
                    (devoidShiftWith False Zero (deleteMask c m) (replCo s) adCo)
                    (devoidRShiftWith False Zero (deleteMask c m) (replRCo s) adRCo)
                    d2
                )
devoidSubst c m s (CoCoArr e1 e2 b) adCo adRCo (DCCoArr d1 d2 db) = case replCoShift Zero s of
    Refl -> case replRCoShift Zero s of
        Refl ->
            DCCoArr
                (devoidSubst c m s e1 adCo adRCo d1)
                (devoidSubst c m s e2 adCo adRCo d2)
                ( devoidSubst
                    (Succ c)
                    (False : m)
                    (shiftRepl Zero s)
                    b
                    (devoidShiftWith False Zero (deleteMask c m) (replCo s) adCo)
                    (devoidRShiftWith False Zero (deleteMask c m) (replRCo s) adRCo)
                    db
                )
devoidSubst c m s (CoPiDom co) adCo adRCo (DCPiDom d) = DCPiDom (devoidSubst c m s co adCo adRCo d)
devoidSubst c m s (CoDom co) adCo adRCo (DCDom d) = DCDom (devoidSubst c m s co adCo adRCo d)
devoidSubst c m s (CoCod co) adCo adRCo (DCCod d) = DCCod (devoidSubst c m s co adCo adRCo d)
devoidSubst c m s (CoInst co arg) adCo adRCo (DCInst d1 d2) =
    DCInst (devoidSubst c m s co adCo adRCo d1) (devoidSubst c m s arg adCo adRCo d2)
devoidSubst c m s (CoInstR co arg) adCo adRCo (DCInstR d1 d2) =
    DCInstR (devoidSubst c m s co adCo adRCo d1) (devoidSubst c m s arg adCo adRCo d2)
devoidSubst c m s (CoCoInst co c1 c2) adCo adRCo (DCCoInst d0 d1 d2) =
    DCCoInst (devoidSubst c m s co adCo adRCo d0) (devoidSubst c m s c1 adCo adRCo d1) (devoidSubst c m s c2 adCo adRCo d2)
devoidSubst c m s (CoGRefl _ co) adCo adRCo (DCGRefl d) = DCGRefl (devoidSubst c m s co adCo adRCo d)
devoidSubst c m s (CoGReflFun _ kco) adCo adRCo (DCGReflFun d) = DCGReflFun (devoidKSubst c m s kco adCo adRCo d)
devoidSubst c m s (CoLam _ _ ca cb) adCo adRCo (DCLam da db) = case replCoShift Zero s of
    Refl -> case replRCoShift Zero s of
        Refl ->
            DCLam
                (devoidSubst c m s ca adCo adRCo da)
                ( devoidSubst
                    (Succ c)
                    (False : m)
                    (shiftRepl Zero s)
                    cb
                    (devoidShiftWith False Zero (deleteMask c m) (replCo s) adCo)
                    (devoidRShiftWith False Zero (deleteMask c m) (replRCo s) adRCo)
                    db
                )
devoidSubst c m s (CoLamR _ _ _ _ ca cb) adCo adRCo (DCLamR da db) = case replCoShift Zero s of
    Refl -> case replRCoShift Zero s of
        Refl ->
            DCLamR
                (devoidSubst c m s ca adCo adRCo da)
                ( devoidSubst
                    (Succ c)
                    (False : m)
                    (shiftRepl Zero s)
                    cb
                    (devoidShiftWith False Zero (deleteMask c m) (replCo s) adCo)
                    (devoidRShiftWith False Zero (deleteMask c m) (replRCo s) adRCo)
                    db
                )
devoidSubst c m s (CoTLam _ kco cb) adCo adRCo (DCTLam dk db) = case replCoShift Zero s of
    Refl -> case replRCoShift Zero s of
        Refl ->
            DCTLam
                (devoidKSubst c m s kco adCo adRCo dk)
                ( devoidSubst
                    (Succ c)
                    (False : m)
                    (shiftRepl Zero s)
                    cb
                    (devoidShiftWith False Zero (deleteMask c m) (replCo s) adCo)
                    (devoidRShiftWith False Zero (deleteMask c m) (replRCo s) adRCo)
                    db
                )
devoidSubst c m s (CoCoLam e1 e2 cb) adCo adRCo (DCCoLam d1 d2 db) = case replCoShift Zero s of
    Refl -> case replRCoShift Zero s of
        Refl ->
            DCCoLam
                (devoidSubst c m s e1 adCo adRCo d1)
                (devoidSubst c m s e2 adCo adRCo d2)
                ( devoidSubst
                    (Succ c)
                    (False : m)
                    (shiftRepl Zero s)
                    cb
                    (devoidShiftWith False Zero (deleteMask c m) (replCo s) adCo)
                    (devoidRShiftWith False Zero (deleteMask c m) (replRCo s) adRCo)
                    db
                )
devoidSubst c m s (CoFix ca cb) adCo adRCo (DCFix da db) = case replCoShift Zero s of
    Refl -> case replRCoShift Zero s of
        Refl ->
            DCFix
                (devoidSubst c m s ca adCo adRCo da)
                ( devoidSubst
                    (Succ c)
                    (False : m)
                    (shiftRepl Zero s)
                    cb
                    (devoidShiftWith False Zero (deleteMask c m) (replCo s) adCo)
                    (devoidRShiftWith False Zero (deleteMask c m) (replRCo s) adRCo)
                    db
                )
devoidSubst c m s (CoLet _ ca ce cb) adCo adRCo (DCLet da de db) = case replCoShift Zero s of
    Refl -> case replRCoShift Zero s of
        Refl ->
            DCLet
                (devoidSubst c m s ca adCo adRCo da)
                (devoidSubst c m s ce adCo adRCo de)
                ( devoidSubst
                    (Succ c)
                    (False : m)
                    (shiftRepl Zero s)
                    cb
                    (devoidShiftWith False Zero (deleteMask c m) (replCo s) adCo)
                    (devoidRShiftWith False Zero (deleteMask c m) (replRCo s) adRCo)
                    db
                )
devoidSubst c m s (CoAbsurd r c1 c2) adCo adRCo (DCAbsurd dr d1 d2) =
    DCAbsurd (devoidSubst c m s r adCo adRCo dr) (devoidSubst c m s c1 adCo adRCo d1) (devoidSubst c m s c2 adCo adRCo d2)
devoidSubst c m s (CoSizeUp co) adCo adRCo (DCSizeUp d) = DCSizeUp (devoidSubst c m s co adCo adRCo d)
devoidSubst c m s (CoSizeUpDom co) adCo adRCo (DCSizeUpDom d) = DCSizeUpDom (devoidSubst c m s co adCo adRCo d)
devoidSubst c m s (CoSizeMax c1 c2) adCo adRCo (DCSizeMax d1 d2) =
    DCSizeMax (devoidSubst c m s c1 adCo adRCo d1) (devoidSubst c m s c2 adCo adRCo d2)
devoidSubst c m s (CoSizeFin co) adCo adRCo (DCSizeFin d) = DCSizeFin (devoidSubst c m s co adCo adRCo d)
devoidSubst c m s (CoSizeFinDom co) adCo adRCo (DCSizeFinDom d) = DCSizeFinDom (devoidSubst c m s co adCo adRCo d)
devoidSubst c m s (CoSizeLt _ c1 c2) adCo adRCo (DCSizeLt d1 d2) =
    DCSizeLt (devoidSubst c m s c1 adCo adRCo d1) (devoidSubst c m s c2 adCo adRCo d2)
devoidSubst c m s (CoSizeLe _ c1 c2) adCo adRCo (DCSizeLe d1 d2) =
    DCSizeLe (devoidSubst c m s c1 adCo adRCo d1) (devoidSubst c m s c2 adCo adRCo d2)
devoidSubst c m s (CoSizeOrdL co) adCo adRCo (DCSizeOrdL d) = DCSizeOrdL (devoidSubst c m s co adCo adRCo d)
devoidSubst c m s (CoSizeOrdR co) adCo adRCo (DCSizeOrdR d) = DCSizeOrdR (devoidSubst c m s co adCo adRCo d)
devoidSubst c m s (CoSizeSub c1 c2) adCo adRCo (DCSizeSub d1 d2) =
    DCSizeSub (devoidSubst c m s c1 adCo adRCo d1) (devoidSubst c m s c2 adCo adRCo d2)
devoidSubst c m s (CoSizeSubL co) adCo adRCo (DCSizeSubL d) = DCSizeSubL (devoidSubst c m s co adCo adRCo d)
devoidSubst c m s (CoSizeSubR co) adCo adRCo (DCSizeSubR d) = DCSizeSubR (devoidSubst c m s co adCo adRCo d)
devoidSubst c m s (CoDelayed _ c1 c2) adCo adRCo (DCDelayed d1 d2) =
    DCDelayed (devoidSubst c m s c1 adCo adRCo d1) (devoidSubst c m s c2 adCo adRCo d2)
devoidSubst c m s (CoDelayedSize rco) adCo adRCo (DCDelayedSize d) = DCDelayedSize (devoidRSubst c m s rco adCo adRCo d)
devoidSubst c m s (CoDelayedFn rco) adCo adRCo (DCDelayedFn d) = DCDelayedFn (devoidRSubst c m s rco adCo adRCo d)
devoidSubst c m s (CoSizeArr c1 c2) adCo adRCo (DCSizeArr d1 d2) =
    DCSizeArr (devoidSubst c m s c1 adCo adRCo d1) (devoidSubst c m s c2 adCo adRCo d2)
devoidSubst c m s (CoSizeArrDom rco) adCo adRCo (DCSizeArrDom d) = DCSizeArrDom (devoidRSubst c m s rco adCo adRCo d)
devoidSubst c m s (CoSizeArrCod co) adCo adRCo (DCSizeArrCod d) = DCSizeArrCod (devoidSubst c m s co adCo adRCo d)

-- | Substitution preserves 'DevoidCos'.
devoidCosSubst ::
    foreach (c :: Nat) (m :: List Bool) (s :: Repl) (cs :: List Co) ->
    DevoidCo (deleteMask c m) (replCo s) ->
    DevoidRCo (deleteMask c m) (replRCo s) ->
    DevoidCos m cs ->
    DevoidCos (deleteMask c m) (substCos c s cs)
devoidCosSubst _ _ _ [] _ _ DCsNil = DCsNil
devoidCosSubst c m s (co : cs) adCo adRCo (DCsCons d ds) =
    DCsCons (devoidSubst c m s co adCo adRCo d) (devoidCosSubst c m s cs adCo adRCo ds)

-- | Substitution preserves 'DevoidKCo'.
devoidKSubst ::
    foreach (c :: Nat) (m :: List Bool) (s :: Repl) (kco :: KCo) ->
    DevoidCo (deleteMask c m) (replCo s) ->
    DevoidRCo (deleteMask c m) (replRCo s) ->
    DevoidKCo m kco ->
    DevoidKCo (deleteMask c m) (substKCo c s kco)
devoidKSubst _ _ _ (KCoRefl _) _ _ DKCRefl = DKCRefl
devoidKSubst c m s (KCoSym kc) adCo adRCo (DKCSym d) = DKCSym (devoidKSubst c m s kc adCo adRCo d)
devoidKSubst c m s (KCoTrans kc1 kc2) adCo adRCo (DKCTrans d1 d2) =
    DKCTrans (devoidKSubst c m s kc1 adCo adRCo d1) (devoidKSubst c m s kc2 adCo adRCo d2)
devoidKSubst c m s (KCoTy co) adCo adRCo (DKCTy d) = DKCTy (devoidSubst c m s co adCo adRCo d)
devoidKSubst c m s (KCoFunK cm kc1 kc2) adCo adRCo (DKCFun dm d1 d2) = case replCoShift Zero s of
    Refl -> case replRCoShift Zero s of
        Refl ->
            DKCFun
                (devoidSubst c m s cm adCo adRCo dm)
                (devoidKSubst c m s kc1 adCo adRCo d1)
                ( devoidKSubst
                    (Succ c)
                    (False : m)
                    (shiftRepl Zero s)
                    kc2
                    (devoidShiftWith False Zero (deleteMask c m) (replCo s) adCo)
                    (devoidRShiftWith False Zero (deleteMask c m) (replRCo s) adRCo)
                    d2
                )
devoidKSubst c m s (KCoCoFun e1 e2 kc) adCo adRCo (DKCCoFun d1 d2 dk) = case replCoShift Zero s of
    Refl -> case replRCoShift Zero s of
        Refl ->
            DKCCoFun
                (devoidSubst c m s e1 adCo adRCo d1)
                (devoidSubst c m s e2 adCo adRCo d2)
                ( devoidKSubst
                    (Succ c)
                    (False : m)
                    (shiftRepl Zero s)
                    kc
                    (devoidShiftWith False Zero (deleteMask c m) (replCo s) adCo)
                    (devoidRShiftWith False Zero (deleteMask c m) (replRCo s) adRCo)
                    dk
                )
devoidKSubst c m s (KCoAllDom rco) adCo adRCo (DKCAllDom d) = DKCAllDom (devoidRSubst c m s rco adCo adRCo d)

-- | Substitution preserves 'DevoidRCo'.
devoidRSubst ::
    foreach (c :: Nat) (m :: List Bool) (s :: Repl) (rco :: RCo) ->
    DevoidCo (deleteMask c m) (replCo s) ->
    DevoidRCo (deleteMask c m) (replRCo s) ->
    DevoidRCo m rco ->
    DevoidRCo (deleteMask c m) (substRCo c s rco)
devoidRSubst c m s (RCoVar x) _ adRCo (DRCVar eq) = devoidSubstRCoVar c m s x (thick c x) Refl eq adRCo
devoidRSubst _ _ _ (RCoRefl _) _ _ DRCRefl = DRCRefl
devoidRSubst c m s (RCoPackPush _ _ _ rco) adCo adRCo (DRCPackPush d) = DRCPackPush (devoidRSubst c m s rco adCo adRCo d)
devoidRSubst _ _ _ (RCoReplay _ _ _ _) _ _ DRCReplay = DRCReplay
devoidRSubst c m s (RCoSym rco) adCo adRCo (DRCSym d) = DRCSym (devoidRSubst c m s rco adCo adRCo d)
devoidRSubst c m s (RCoTrans r1 r2) adCo adRCo (DRCTrans d1 d2) =
    DRCTrans (devoidRSubst c m s r1 adCo adRCo d1) (devoidRSubst c m s r2 adCo adRCo d2)
devoidRSubst c m s (RCoSub co) adCo adRCo (DRCSub d) = DRCSub (devoidSubst c m s co adCo adRCo d)
devoidRSubst _ _ _ (RCoNew _ _) _ _ DRCNew = DRCNew
devoidRSubst c m s (RCoArr _ _ cpi r1 r2) adCo adRCo (DRCArr dp d1 d2) =
    DRCArr (devoidSubst c m s cpi adCo adRCo dp) (devoidRSubst c m s r1 adCo adRCo d1) (devoidRSubst c m s r2 adCo adRCo d2)
devoidRSubst c m s (RCoAll _ _ _ r) adCo adRCo (DRCAll d) = case replCoShift Zero s of
    Refl -> case replRCoShift Zero s of
        Refl ->
            DRCAll
                ( devoidRSubst
                    (Succ c)
                    (False : m)
                    (shiftRepl Zero s)
                    r
                    (devoidShiftWith False Zero (deleteMask c m) (replCo s) adCo)
                    (devoidRShiftWith False Zero (deleteMask c m) (replRCo s) adRCo)
                    d
                )
devoidRSubst c m s (RCoAllD _ cm kco r) adCo adRCo (DRCAllD dm dk dr) = case replCoShift Zero s of
    Refl -> case replRCoShift Zero s of
        Refl ->
            DRCAllD
                (devoidSubst c m s cm adCo adRCo dm)
                (devoidKSubst c m s kco adCo adRCo dk)
                ( devoidRSubst
                    (Succ c)
                    (False : m)
                    (shiftRepl Zero s)
                    r
                    (devoidShiftWith False Zero (deleteMask c m) (replCo s) adCo)
                    (devoidRShiftWith False Zero (deleteMask c m) (replRCo s) adRCo)
                    dr
                )
devoidRSubst c m s (RCoExists _ r) adCo adRCo (DRCExists d) = DRCExists (devoidRSubst c m s r adCo adRCo d)
devoidRSubst c m s (RCoPi _ _ _ _ _ r) adCo adRCo (DRCPi d) = case replCoShift Zero s of
    Refl -> case replRCoShift Zero s of
        Refl ->
            DRCPi
                ( devoidRSubst
                    (Succ c)
                    (False : m)
                    (shiftRepl Zero s)
                    r
                    (devoidShiftWith False Zero (deleteMask c m) (replCo s) adCo)
                    (devoidRShiftWith False Zero (deleteMask c m) (replRCo s) adRCo)
                    d
                )
devoidRSubst c m s (RCoPiD _ _ _ cpi c1 r2) adCo adRCo (DRCPiD dp d1 d2) = case replCoShift Zero s of
    Refl -> case replRCoShift Zero s of
        Refl ->
            DRCPiD
                (devoidSubst c m s cpi adCo adRCo dp)
                (devoidSubst c m s c1 adCo adRCo d1)
                ( devoidRSubst
                    (Succ c)
                    (False : m)
                    (shiftRepl Zero s)
                    r2
                    (devoidShiftWith False Zero (deleteMask c m) (replCo s) adCo)
                    (devoidRShiftWith False Zero (deleteMask c m) (replRCo s) adRCo)
                    d2
                )
devoidRSubst c m s (RCoCon _ rargs) adCo adRCo (DRCCon d) = DRCCon (devoidRArgsSubst c m s rargs adCo adRCo d)
devoidRSubst c m s (RCoApp rco co) adCo adRCo (DRCApp d1 d2) =
    DRCApp (devoidRSubst c m s rco adCo adRCo d1) (devoidSubst c m s co adCo adRCo d2)
devoidRSubst c m s (RCoDom rco) adCo adRCo (DRCDom d) = DRCDom (devoidRSubst c m s rco adCo adRCo d)
devoidRSubst c m s (RCoCod rco) adCo adRCo (DRCCod d) = DRCCod (devoidRSubst c m s rco adCo adRCo d)
devoidRSubst c m s (RCoInst rco _) adCo adRCo (DRCInst d) = DRCInst (devoidRSubst c m s rco adCo adRCo d)
devoidRSubst c m s (RCoInstK rco _) adCo adRCo (DRCInstK d) = DRCInstK (devoidRSubst c m s rco adCo adRCo d)
devoidRSubst c m s (RCoInstArr rco _) adCo adRCo (DRCInstArr d) = DRCInstArr (devoidRSubst c m s rco adCo adRCo d)
devoidRSubst c m s (RCoPiDom rco) adCo adRCo (DRCPiDom d) = DRCPiDom (devoidRSubst c m s rco adCo adRCo d)
devoidRSubst c m s (RCoFunDom rco) adCo adRCo (DRCFunDom d) = DRCFunDom (devoidRSubst c m s rco adCo adRCo d)
devoidRSubst c m s (RCoFunInst rco _) adCo adRCo (DRCFunInst d) = DRCFunInst (devoidRSubst c m s rco adCo adRCo d)
devoidRSubst c m s (RCoInstR rco _) adCo adRCo (DRCInstR d) = DRCInstR (devoidRSubst c m s rco adCo adRCo d)
devoidRSubst c m s (RCoCoInst rco co) adCo adRCo (DRCCoInst d1 d2) =
    DRCCoInst (devoidRSubst c m s rco adCo adRCo d1) (devoidSubst c m s co adCo adRCo d2)
devoidRSubst c m s (RCoRCoArrL rco) adCo adRCo (DRCRCoArrL d) = DRCRCoArrL (devoidRSubst c m s rco adCo adRCo d)
devoidRSubst c m s (RCoRCoArrR rco) adCo adRCo (DRCRCoArrR d) = DRCRCoArrR (devoidRSubst c m s rco adCo adRCo d)
devoidRSubst c m s (RCoRCoInst rco r2) adCo adRCo (DRCRCoInst d1 d2) =
    DRCRCoInst (devoidRSubst c m s rco adCo adRCo d1) (devoidRSubst c m s r2 adCo adRCo d2)
devoidRSubst c m s (RCoField _ _ _ kos _ rco) adCo adRCo (DRCField dkos drco) =
    DRCField (devoidRArgsSubst c m s kos adCo adRCo dkos) (devoidRSubst c m s rco adCo adRCo drco)
devoidRSubst c m s (RCoSizeArr c1 r2) adCo adRCo (DRCSizeArr d1 d2) =
    DRCSizeArr (devoidSubst c m s c1 adCo adRCo d1) (devoidRSubst c m s r2 adCo adRCo d2)
devoidRSubst c m s (RCoSizeArrCod rco) adCo adRCo (DRCSizeArrCod d) =
    DRCSizeArrCod (devoidRSubst c m s rco adCo adRCo d)

-- | Substitution preserves 'DevoidRArg'.
devoidRArgSubst ::
    foreach (c :: Nat) (m :: List Bool) (s :: Repl) (rarg :: RArg) ->
    DevoidCo (deleteMask c m) (replCo s) ->
    DevoidRCo (deleteMask c m) (replRCo s) ->
    DevoidRArg m rarg ->
    DevoidRArg (deleteMask c m) (substRArg c s rarg)
devoidRArgSubst c m s (RANom co) adCo adRCo (DRANom d) = DRANom (devoidSubst c m s co adCo adRCo d)
devoidRArgSubst c m s (RARep rco) adCo adRCo (DRARep d) = DRARep (devoidRSubst c m s rco adCo adRCo d)
devoidRArgSubst _ _ _ (RAPhant _ _) _ _ DRAPhant = DRAPhant
devoidRArgSubst _ _ _ (RASizeOrd _) _ _ DRASizeOrd = DRASizeOrd
devoidRArgSubst _ _ _ (RASizeSub _) _ _ DRASizeSub = DRASizeSub

-- | Substitution preserves 'DevoidRArgs'.
devoidRArgsSubst ::
    foreach (c :: Nat) (m :: List Bool) (s :: Repl) (rargs :: List RArg) ->
    DevoidCo (deleteMask c m) (replCo s) ->
    DevoidRCo (deleteMask c m) (replRCo s) ->
    DevoidRArgs m rargs ->
    DevoidRArgs (deleteMask c m) (substRArgs c s rargs)
devoidRArgsSubst _ _ _ [] _ _ DRAsNil = DRAsNil
devoidRArgsSubst c m s (rarg : rargs) adCo adRCo (DRAsCons d ds) =
    DRAsCons (devoidRArgSubst c m s rarg adCo adRCo d) (devoidRArgsSubst c m s rargs adCo adRCo ds)

-- | Decide whether a Boolean is 'False'.
eqFalseDec :: foreach (b :: Bool) -> Maybe (b :~: False)
eqFalseDec False = Just Refl
eqFalseDec True = Nothing

-- | Decide whether a nominal coercion satisfies 'DevoidCo' for mask @m@.
devoidDec :: foreach (m :: List Bool) (co :: Co) -> Maybe (DevoidCo m co)
devoidDec m (CoVar x) = eqFalseDec (lookupMask m x) >>=? \eq -> Just (DCVar eq)
devoidDec _ (CoRefl _) = Just DCRefl
devoidDec m (CoSym co) = devoidDec m co >>=? \d -> Just (DCSym d)
devoidDec m (CoTrans c1 c2) = devoidDec m c1 >>=? \d1 -> devoidDec m c2 >>=? \d2 -> Just (DCTrans d1 d2)
devoidDec m (CoCon _ cs) = devoidCosDec m cs >>=? \d -> Just (DCCon d)
devoidDec _ (CoFamily _ _ _ _) = Just DCFamily
devoidDec m (CoFamilyCong _ cs) = devoidCosDec m cs >>=? \d -> Just (DCFamilyCong d)
devoidDec m (CoApp c1 c2) = devoidDec m c1 >>=? \d1 -> devoidDec m c2 >>=? \d2 -> Just (DCApp d1 d2)
devoidDec m (CoCApp c0 c1 c2) =
    devoidDec m c0 >>=? \d0 -> devoidDec m c1 >>=? \d1 -> devoidDec m c2 >>=? \d2 -> Just (DCCApp d0 d1 d2)
devoidDec m (CoAppL co) = devoidDec m co >>=? \d -> Just (DCAppL d)
devoidDec m (CoAppR co) = devoidDec m co >>=? \d -> Just (DCAppR d)
devoidDec m (CoPro _ _ _ cs) = devoidCosDec m cs >>=? \d -> Just (DCPro d)
devoidDec _ (CoStep _ _) = Just DCStep
devoidDec m (CoNth _ co) = devoidDec m co >>=? \d -> Just (DCNth d)
devoidDec m (CoCall _ cs) = devoidCosDec m cs >>=? \d -> Just (DCCall d)
devoidDec m (CoCase _ r s ks) =
    devoidDec m r >>=? \dr -> devoidDec m s >>=? \ds -> devoidCosDec m ks >>=? \dks -> Just (DCCase dr ds dks)
devoidDec m (CoCaseR _ i k1 k2 r s ks) =
    devoidDec m i >>=? \di ->
        devoidDec m k1 >>=? \dk1 ->
            devoidDec m k2 >>=? \dk2 ->
                devoidDec m r >>=? \dr ->
                    devoidDec m s >>=? \ds ->
                        devoidCosDec m ks >>=? \dks -> Just (DCCaseR di dk1 dk2 dr ds dks)
devoidDec m (CoFieldR _ _ _ kos _ rco) =
    devoidRArgsDec m kos >>=? \dkos -> devoidRDec m rco >>=? \drco -> Just (DCFieldR dkos drco)
devoidDec m (CoCoArrL rco) = devoidRDec m rco >>=? \d -> Just (DCCoArrL d)
devoidDec m (CoCoArrR rco) = devoidRDec m rco >>=? \d -> Just (DCCoArrR d)
devoidDec m (CoKindDom kco) = devoidKDec m kco >>=? \d -> Just (DCKindDom d)
devoidDec m (CoMultMul c1 c2) = devoidDec m c1 >>=? \d1 -> devoidDec m c2 >>=? \d2 -> Just (DCMultMul d1 d2)
devoidDec m (CoSelMult co) = devoidDec m co >>=? \d -> Just (DCSelMult d)
devoidDec m (CoSelMultR rco) = devoidRDec m rco >>=? \d -> Just (DCSelMultR d)
devoidDec m (CoArr _ _ cpi c1 c2) = devoidDec m cpi >>=? \dp -> devoidDec m c1 >>=? \d1 -> devoidDec m c2 >>=? \d2 -> Just (DCArr dp d1 d2)
devoidDec m (CoAll _ _ _ c) = devoidDec (False : m) c >>=? \d -> Just (DCAll d)
devoidDec m (CoAllD _ cm kco cb) =
    devoidDec m cm >>=? \dm -> devoidKDec m kco >>=? \dk -> devoidDec (False : m) cb >>=? \db -> Just (DCAllD dm dk db)
devoidDec m (CoExists _ c) = devoidDec m c >>=? \d -> Just (DCExists d)
devoidDec m (CoPi _ _ _ _ _ c) = devoidDec (False : m) c >>=? \d -> Just (DCPi d)
devoidDec m (CoPiD _ _ _ cpi c1 c2) = devoidDec m cpi >>=? \dp -> devoidDec m c1 >>=? \d1 -> devoidDec (False : m) c2 >>=? \d2 -> Just (DCPiD dp d1 d2)
devoidDec m (CoCoArr e1 e2 b) =
    devoidDec m e1 >>=? \d1 -> devoidDec m e2 >>=? \d2 -> devoidDec (False : m) b >>=? \db -> Just (DCCoArr d1 d2 db)
devoidDec m (CoPiDom co) = devoidDec m co >>=? \d -> Just (DCPiDom d)
devoidDec m (CoDom co) = devoidDec m co >>=? \d -> Just (DCDom d)
devoidDec m (CoCod co) = devoidDec m co >>=? \d -> Just (DCCod d)
devoidDec m (CoInst co arg) = devoidDec m co >>=? \d1 -> devoidDec m arg >>=? \d2 -> Just (DCInst d1 d2)
devoidDec m (CoInstR co arg) = devoidDec m co >>=? \d1 -> devoidDec m arg >>=? \d2 -> Just (DCInstR d1 d2)
devoidDec m (CoCoInst co c1 c2) =
    devoidDec m co >>=? \d0 -> devoidDec m c1 >>=? \d1 -> devoidDec m c2 >>=? \d2 -> Just (DCCoInst d0 d1 d2)
devoidDec m (CoGRefl _ co) = devoidDec m co >>=? \d -> Just (DCGRefl d)
devoidDec m (CoGReflFun _ kco) = devoidKDec m kco >>=? \d -> Just (DCGReflFun d)
devoidDec m (CoLam _ _ ca cb) = devoidDec m ca >>=? \da -> devoidDec (False : m) cb >>=? \db -> Just (DCLam da db)
devoidDec m (CoLamR _ _ _ _ ca cb) = devoidDec m ca >>=? \da -> devoidDec (False : m) cb >>=? \db -> Just (DCLamR da db)
devoidDec m (CoTLam _ kco cb) = devoidKDec m kco >>=? \dk -> devoidDec (False : m) cb >>=? \db -> Just (DCTLam dk db)
devoidDec m (CoCoLam e1 e2 cb) = devoidDec m e1 >>=? \d1 -> devoidDec m e2 >>=? \d2 -> devoidDec (False : m) cb >>=? \db -> Just (DCCoLam d1 d2 db)
devoidDec m (CoFix ca cb) = devoidDec m ca >>=? \da -> devoidDec (False : m) cb >>=? \db -> Just (DCFix da db)
devoidDec m (CoLet _ ca ce cb) = devoidDec m ca >>=? \da -> devoidDec m ce >>=? \de -> devoidDec (False : m) cb >>=? \db -> Just (DCLet da de db)
devoidDec m (CoAbsurd r c1 c2) = devoidDec m r >>=? \dr -> devoidDec m c1 >>=? \d1 -> devoidDec m c2 >>=? \d2 -> Just (DCAbsurd dr d1 d2)
devoidDec m (CoSizeUp co) = devoidDec m co >>=? \d -> Just (DCSizeUp d)
devoidDec m (CoSizeUpDom co) = devoidDec m co >>=? \d -> Just (DCSizeUpDom d)
devoidDec m (CoSizeMax c1 c2) = devoidDec m c1 >>=? \d1 -> devoidDec m c2 >>=? \d2 -> Just (DCSizeMax d1 d2)
devoidDec m (CoSizeFin co) = devoidDec m co >>=? \d -> Just (DCSizeFin d)
devoidDec m (CoSizeFinDom co) = devoidDec m co >>=? \d -> Just (DCSizeFinDom d)
devoidDec m (CoSizeLt _ c1 c2) = devoidDec m c1 >>=? \d1 -> devoidDec m c2 >>=? \d2 -> Just (DCSizeLt d1 d2)
devoidDec m (CoSizeLe _ c1 c2) = devoidDec m c1 >>=? \d1 -> devoidDec m c2 >>=? \d2 -> Just (DCSizeLe d1 d2)
devoidDec m (CoSizeOrdL co) = devoidDec m co >>=? \d -> Just (DCSizeOrdL d)
devoidDec m (CoSizeOrdR co) = devoidDec m co >>=? \d -> Just (DCSizeOrdR d)
devoidDec m (CoSizeSub c1 c2) = devoidDec m c1 >>=? \d1 -> devoidDec m c2 >>=? \d2 -> Just (DCSizeSub d1 d2)
devoidDec m (CoSizeSubL co) = devoidDec m co >>=? \d -> Just (DCSizeSubL d)
devoidDec m (CoSizeSubR co) = devoidDec m co >>=? \d -> Just (DCSizeSubR d)
devoidDec m (CoDelayed _ c1 c2) = devoidDec m c1 >>=? \d1 -> devoidDec m c2 >>=? \d2 -> Just (DCDelayed d1 d2)
devoidDec m (CoDelayedSize rco) = devoidRDec m rco >>=? \d -> Just (DCDelayedSize d)
devoidDec m (CoDelayedFn rco) = devoidRDec m rco >>=? \d -> Just (DCDelayedFn d)
devoidDec m (CoSizeArr c1 c2) = devoidDec m c1 >>=? \d1 -> devoidDec m c2 >>=? \d2 -> Just (DCSizeArr d1 d2)
devoidDec m (CoSizeArrDom rco) = devoidRDec m rco >>=? \d -> Just (DCSizeArrDom d)
devoidDec m (CoSizeArrCod co) = devoidDec m co >>=? \d -> Just (DCSizeArrCod d)

-- | Decide 'DevoidCos' on a list of nominal coercions.
devoidCosDec :: foreach (m :: List Bool) (cs :: List Co) -> Maybe (DevoidCos m cs)
devoidCosDec _ [] = Just DCsNil
devoidCosDec m (co : cs) = devoidDec m co >>=? \d -> devoidCosDec m cs >>=? \ds -> Just (DCsCons d ds)

-- | Decide whether a kind coercion satisfies 'DevoidKCo' for mask @m@.
devoidKDec :: foreach (m :: List Bool) (kco :: KCo) -> Maybe (DevoidKCo m kco)
devoidKDec _ (KCoRefl _) = Just DKCRefl
devoidKDec m (KCoSym kc) = devoidKDec m kc >>=? \d -> Just (DKCSym d)
devoidKDec m (KCoTrans kc1 kc2) = devoidKDec m kc1 >>=? \d1 -> devoidKDec m kc2 >>=? \d2 -> Just (DKCTrans d1 d2)
devoidKDec m (KCoTy co) = devoidDec m co >>=? \d -> Just (DKCTy d)
devoidKDec m (KCoFunK cm kc1 kc2) =
    devoidDec m cm >>=? \dm -> devoidKDec m kc1 >>=? \d1 -> devoidKDec (False : m) kc2 >>=? \d2 -> Just (DKCFun dm d1 d2)
devoidKDec m (KCoCoFun e1 e2 kc) =
    devoidDec m e1 >>=? \d1 -> devoidDec m e2 >>=? \d2 -> devoidKDec (False : m) kc >>=? \dk -> Just (DKCCoFun d1 d2 dk)
devoidKDec m (KCoAllDom rco) = devoidRDec m rco >>=? \d -> Just (DKCAllDom d)

-- | Decide whether a representational coercion satisfies 'DevoidRCo' for mask @m@.
devoidRDec :: foreach (m :: List Bool) (rco :: RCo) -> Maybe (DevoidRCo m rco)
devoidRDec m (RCoVar x) = eqFalseDec (lookupMask m x) >>=? \eq -> Just (DRCVar eq)
devoidRDec _ (RCoRefl _) = Just DRCRefl
devoidRDec m (RCoPackPush _ _ _ rco) = devoidRDec m rco >>=? \d -> Just (DRCPackPush d)
devoidRDec _ (RCoReplay _ _ _ _) = Just DRCReplay
devoidRDec m (RCoSym rco) = devoidRDec m rco >>=? \d -> Just (DRCSym d)
devoidRDec m (RCoTrans r1 r2) = devoidRDec m r1 >>=? \d1 -> devoidRDec m r2 >>=? \d2 -> Just (DRCTrans d1 d2)
devoidRDec m (RCoSub co) = devoidDec m co >>=? \d -> Just (DRCSub d)
devoidRDec _ (RCoNew _ _) = Just DRCNew
devoidRDec m (RCoArr _ _ cpi r1 r2) = devoidDec m cpi >>=? \dp -> devoidRDec m r1 >>=? \d1 -> devoidRDec m r2 >>=? \d2 -> Just (DRCArr dp d1 d2)
devoidRDec m (RCoAll _ _ _ r) = devoidRDec (False : m) r >>=? \d -> Just (DRCAll d)
devoidRDec m (RCoAllD _ cm kco r) =
    devoidDec m cm >>=? \dm -> devoidKDec m kco >>=? \dk -> devoidRDec (False : m) r >>=? \dr -> Just (DRCAllD dm dk dr)
devoidRDec m (RCoExists _ r) = devoidRDec m r >>=? \d -> Just (DRCExists d)
devoidRDec m (RCoPi _ _ _ _ _ r) = devoidRDec (False : m) r >>=? \d -> Just (DRCPi d)
devoidRDec m (RCoPiD _ _ _ cpi c1 r2) = devoidDec m cpi >>=? \dp -> devoidDec m c1 >>=? \d1 -> devoidRDec (False : m) r2 >>=? \d2 -> Just (DRCPiD dp d1 d2)
devoidRDec m (RCoCon _ rargs) = devoidRArgsDec m rargs >>=? \d -> Just (DRCCon d)
devoidRDec m (RCoApp rco co) = devoidRDec m rco >>=? \d1 -> devoidDec m co >>=? \d2 -> Just (DRCApp d1 d2)
devoidRDec m (RCoDom rco) = devoidRDec m rco >>=? \d -> Just (DRCDom d)
devoidRDec m (RCoCod rco) = devoidRDec m rco >>=? \d -> Just (DRCCod d)
devoidRDec m (RCoInst rco _) = devoidRDec m rco >>=? \d -> Just (DRCInst d)
devoidRDec m (RCoInstK rco _) = devoidRDec m rco >>=? \d -> Just (DRCInstK d)
devoidRDec m (RCoInstArr rco _) = devoidRDec m rco >>=? \d -> Just (DRCInstArr d)
devoidRDec m (RCoPiDom rco) = devoidRDec m rco >>=? \d -> Just (DRCPiDom d)
devoidRDec m (RCoFunDom rco) = devoidRDec m rco >>=? \d -> Just (DRCFunDom d)
devoidRDec m (RCoFunInst rco _) = devoidRDec m rco >>=? \d -> Just (DRCFunInst d)
devoidRDec m (RCoInstR rco _) = devoidRDec m rco >>=? \d -> Just (DRCInstR d)
devoidRDec m (RCoCoInst rco co) = devoidRDec m rco >>=? \d1 -> devoidDec m co >>=? \d2 -> Just (DRCCoInst d1 d2)
devoidRDec m (RCoRCoArrL rco) = devoidRDec m rco >>=? \d -> Just (DRCRCoArrL d)
devoidRDec m (RCoRCoArrR rco) = devoidRDec m rco >>=? \d -> Just (DRCRCoArrR d)
devoidRDec m (RCoRCoInst rco r2) = devoidRDec m rco >>=? \d1 -> devoidRDec m r2 >>=? \d2 -> Just (DRCRCoInst d1 d2)
devoidRDec m (RCoField _ _ _ kos _ rco) = devoidRArgsDec m kos >>=? \dkos -> devoidRDec m rco >>=? \drco -> Just (DRCField dkos drco)
devoidRDec m (RCoSizeArr c1 r2) = devoidDec m c1 >>=? \d1 -> devoidRDec m r2 >>=? \d2 -> Just (DRCSizeArr d1 d2)
devoidRDec m (RCoSizeArrCod rco) = devoidRDec m rco >>=? \d -> Just (DRCSizeArrCod d)

-- | Decide 'DevoidRArg' on a role-tagged argument.
devoidRArgDec :: foreach (m :: List Bool) (rarg :: RArg) -> Maybe (DevoidRArg m rarg)
devoidRArgDec m (RANom co) = devoidDec m co >>=? \d -> Just (DRANom d)
devoidRArgDec m (RARep rco) = devoidRDec m rco >>=? \d -> Just (DRARep d)
devoidRArgDec _ (RAPhant _ _) = Just DRAPhant
devoidRArgDec _ (RASizeOrd _) = Just DRASizeOrd
devoidRArgDec _ (RASizeSub _) = Just DRASizeSub

-- | Decide 'DevoidRArgs' on a role-tagged argument list.
devoidRArgsDec :: foreach (m :: List Bool) (rargs :: List RArg) -> Maybe (DevoidRArgs m rargs)
devoidRArgsDec _ [] = Just DRAsNil
devoidRArgsDec m (rarg : rargs) = devoidRArgDec m rarg >>=? \d -> devoidRArgsDec m rargs >>=? \ds -> Just (DRAsCons d ds)
