{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Sized type syntax ('STy'), polarized size variance ('Polarity'), strict
positivity and guardedness checks for inductive and coinductive declarations
('WfSizedSig', 'checkSizedSig'), and directional size subtyping ('SizeSub').

See Note [Polarized size variance and Walls 3-6].
-}
module DHCore.Dep.Sized.Variance (
    -- * Polarized size variance
    Polarity (..),
    flipPol (..),
    joinPol (..),
    compPol (..),
    isCovariant (..),
    isContravariant (..),

    -- * Sized types and substitution
    SLevel (..),
    STy (..),
    shiftSTySize (..),
    shiftSTysSize (..),
    substSTySize (..),
    substSTysSize (..),
    shiftSTyType (..),
    shiftSTysType (..),
    substSTyVar (..),
    substSTyType (..),
    substSTysType (..),
    nthSTy (..),
    instExtParamIf (..),
    instExtParamFin (..),
    instExtParam (..),
    instSTyParams (..),
    instSTysParams (..),
    instConFields (..),
    paramVarsFrom (..),
    paramVars (..),
    polIfEq (..),
    sizePolSize (..),
    sizePolExt (..),
    sizePolOf (..),
    sizePolOfList (..),

    -- * Sized datatype signatures and well-formedness
    SDeclKind (..),
    SConSpec (..),
    SDecl (..),
    SSig,
    lenSSig (..),
    lenSTys (..),
    FieldSizeOk (..),
    PosSTy (..),
    PosSTys (..),
    NuFieldOk (..),
    NuFieldsOk (..),
    MuFieldOk (..),
    MuFieldsOk (..),
    WfSCon (..),
    WfSCons (..),
    WfSDecl (..),
    WfSDecls (..),
    WfSizedSig (..),
    decSTyEq,
    decSTysEq,
    checkFieldSizeOk,
    checkSizedSig,
    lookupWfSDecl,

    -- * Stratified type well-formedness
    WfSTy (..),
    WfSTys (..),

    -- * Directional size subtyping (no symmetry rule)
    SizeSub (..),
    SizeSubList (..),
) where

import DHCore.Dep.Sig (Lookup (..))
import DHCore.Dep.Sized.Algebra (
    ExtSizeExpr (..),
    SizeConstraint (..),
    SizeCtx,
    SizeExpr (..),
    SizeLe (..),
    SizeLt (..),
    decSizeEq,
    shiftExtSize (..),
    shiftSize (..),
    shiftSizeCtx (..),
    substExtSize (..),
    substSize (..),
 )
import DHCore.Type (shiftVar (..), thick (..))
import Data.Decision (Dec (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), eqNat (..))
import Data.Nat.Order.Dependent (LTNat, decLT)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Polarized size variance and Walls 3-6]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module enforces Walls 3, 4, 5, and 6 of
@docs/dependent-haskell/specs/sized-types.rst@:

  * Wall 3 (polarized size variance, Abel MSCS 2008): Inductive declarations
    ('InductiveDecl') must be covariant ('Pos' or 'Irr') in their size
    parameter and strictly positive in all recursive and payload occurrences.
    Coinductive declarations ('CoinductiveDecl') must be contravariant ('Neg'
    or 'Irr') in their size parameter and strictly positive in payload
    occurrences. Agda #1946's contravariant inductive datatype
    @data U i = C (Delayed i (\j -> U j))@ is rejected by 'checkSizedSig'.
  * Wall 4 (no inductive descent on codata): Coinductive declarations admit
    only shallow observation ('SECase') and never recursive subterm descent.
  * Wall 5 (directional size subtyping): 'SizeSub' has covariant 'SubInd',
    contravariant 'SubCoind', and contravariant 'SubDelay', with NO symmetry
    rule. This blocks the GHC phantom-role @Coercible@ loophole.
  * Wall 6 (lazy coinductive recursion): Every recursive occurrence in a
    'CoinductiveDecl' constructor must sit behind 'STDelayed' at @j <# i@.
-}

--------------------------------------------------------------------------------
-- Polarized size variance
--------------------------------------------------------------------------------

-- | Variance polarity of a size variable in a type (Abel, MSCS 2008).
data Polarity
    = Pos
    | Neg
    | Inv
    | Irr
    deriving (Eq, Show)

-- | Negate a polarity across a contravariant boundary (function domain, 'STDelayed', 'STNu').
flipPol :: Polarity -> Polarity
flipPol Pos = Neg
flipPol Neg = Pos
flipPol Inv = Inv
flipPol Irr = Irr

-- | Combine polarities from two subterms.
joinPol :: Polarity -> Polarity -> Polarity
joinPol Irr p = p
joinPol p Irr = p
joinPol Pos Pos = Pos
joinPol Neg Neg = Neg
joinPol _ _ = Inv

-- | Compose polarities through nested type constructors.
compPol :: Polarity -> Polarity -> Polarity
compPol Irr _ = Irr
compPol _ Irr = Irr
compPol Pos p = p
compPol Neg p = flipPol p
compPol Inv _ = Inv

-- | True when a polarity is covariant ('Pos' or 'Irr').
isCovariant :: Polarity -> Bool
isCovariant Pos = True
isCovariant Irr = True
isCovariant Neg = False
isCovariant Inv = False

-- | True when a polarity is contravariant ('Neg' or 'Irr').
isContravariant :: Polarity -> Bool
isContravariant Neg = True
isContravariant Irr = True
isContravariant Pos = False
isContravariant Inv = False

--------------------------------------------------------------------------------
-- Sized types and two-level predicative stratification
--------------------------------------------------------------------------------

-- | Predicative universe level of the standalone Slice 10a-2 sized calculus.
data SLevel
    = -- | Small sized types (inductive, coinductive, lists, delayed, size-polymorphic).
      SL0
    | -- | Predicative Rank-1 type polymorphism quantifying over 'SL0' payload types.
      SL1
    deriving (Eq, Show)

-- | Types of the standalone Slice 10a-2 AVW17 sized calculus.
data STy
    = STVar Nat
    | STUnit
    | STBool
    | STNat
    | STProd STy STy
    | STArr STy STy
    | STAllSize STy
    | STLtArr SizeExpr ExtSizeExpr STy
    | STLeArr ExtSizeExpr ExtSizeExpr STy
    | STDelayed ExtSizeExpr STy
    | STList ExtSizeExpr STy
    | STMu Nat ExtSizeExpr (List STy)
    | STNu Nat ExtSizeExpr (List STy)
    | STAllType STy
    deriving (Eq, Show)

-- | Shift free size variables at or above @c@ inside an 'STy'.
shiftSTySize :: Nat -> STy -> STy
shiftSTySize _ (STVar x) = STVar x
shiftSTySize _ STUnit = STUnit
shiftSTySize _ STBool = STBool
shiftSTySize _ STNat = STNat
shiftSTySize c (STProd a b) = STProd (shiftSTySize c a) (shiftSTySize c b)
shiftSTySize c (STArr a b) = STArr (shiftSTySize c a) (shiftSTySize c b)
shiftSTySize c (STAllSize b) = STAllSize (shiftSTySize (Succ c) b)
shiftSTySize c (STLtArr i s b) = STLtArr (shiftSize c i) (shiftExtSize c s) (shiftSTySize c b)
shiftSTySize c (STLeArr s1 s2 b) = STLeArr (shiftExtSize c s1) (shiftExtSize c s2) (shiftSTySize c b)
shiftSTySize c (STDelayed s b) = STDelayed (shiftExtSize c s) (shiftSTySize (Succ c) b)
shiftSTySize c (STList s a) = STList (shiftExtSize c s) (shiftSTySize c a)
shiftSTySize c (STMu d s as) = STMu d (shiftExtSize c s) (shiftSTysSize c as)
shiftSTySize c (STNu d s as) = STNu d (shiftExtSize c s) (shiftSTysSize c as)
shiftSTySize c (STAllType b) = STAllType (shiftSTySize c b)

-- | Shift free size variables across a list of 'STy'.
shiftSTysSize :: Nat -> List STy -> List STy
shiftSTysSize _ [] = []
shiftSTysSize c (t : ts) = shiftSTySize c t : shiftSTysSize c ts

-- | Substitute bounded size @r@ for size variable @c@ inside an 'STy'.
substSTySize :: Nat -> SizeExpr -> STy -> STy
substSTySize _ _ (STVar x) = STVar x
substSTySize _ _ STUnit = STUnit
substSTySize _ _ STBool = STBool
substSTySize _ _ STNat = STNat
substSTySize c r (STProd a b) = STProd (substSTySize c r a) (substSTySize c r b)
substSTySize c r (STArr a b) = STArr (substSTySize c r a) (substSTySize c r b)
substSTySize c r (STAllSize b) = STAllSize (substSTySize (Succ c) (shiftSize Zero r) b)
substSTySize c r (STLtArr i s b) = STLtArr (substSize c r i) (substExtSize c r s) (substSTySize c r b)
substSTySize c r (STLeArr s1 s2 b) = STLeArr (substExtSize c r s1) (substExtSize c r s2) (substSTySize c r b)
substSTySize c r (STDelayed s b) = STDelayed (substExtSize c r s) (substSTySize (Succ c) (shiftSize Zero r) b)
substSTySize c r (STList s a) = STList (substExtSize c r s) (substSTySize c r a)
substSTySize c r (STMu d s as) = STMu d (substExtSize c r s) (substSTysSize c r as)
substSTySize c r (STNu d s as) = STNu d (substExtSize c r s) (substSTysSize c r as)
substSTySize c r (STAllType b) = STAllType (substSTySize c r b)

-- | Substitute bounded size @r@ across a list of 'STy'.
substSTysSize :: Nat -> SizeExpr -> List STy -> List STy
substSTysSize _ _ [] = []
substSTysSize c r (t : ts) = substSTySize c r t : substSTysSize c r ts

-- | Shift free payload type variables at or above @c@ inside an 'STy'.
shiftSTyType :: Nat -> STy -> STy
shiftSTyType c (STVar x) = STVar (shiftVar c x)
shiftSTyType _ STUnit = STUnit
shiftSTyType _ STBool = STBool
shiftSTyType _ STNat = STNat
shiftSTyType c (STProd a b) = STProd (shiftSTyType c a) (shiftSTyType c b)
shiftSTyType c (STArr a b) = STArr (shiftSTyType c a) (shiftSTyType c b)
shiftSTyType c (STAllSize b) = STAllSize (shiftSTyType c b)
shiftSTyType c (STLtArr i s b) = STLtArr i s (shiftSTyType c b)
shiftSTyType c (STLeArr s1 s2 b) = STLeArr s1 s2 (shiftSTyType c b)
shiftSTyType c (STDelayed s b) = STDelayed s (shiftSTyType c b)
shiftSTyType c (STList s a) = STList s (shiftSTyType c a)
shiftSTyType c (STMu d s as) = STMu d s (shiftSTysType c as)
shiftSTyType c (STNu d s as) = STNu d s (shiftSTysType c as)
shiftSTyType c (STAllType b) = STAllType (shiftSTyType (Succ c) b)

-- | Shift free payload type variables across a list of 'STy'.
shiftSTysType :: Nat -> List STy -> List STy
shiftSTysType _ [] = []
shiftSTysType c (t : ts) = shiftSTyType c t : shiftSTysType c ts

-- | Helper for variable substitution in 'substSTyType' (direct equations for source-table reduction).
substSTyVar :: STy -> Maybe Nat -> STy
substSTyVar r Nothing = r
substSTyVar _ (Just y) = STVar y

-- | Substitute small type @r@ for payload type variable @c@ inside an 'STy'.
substSTyType :: Nat -> STy -> STy -> STy
substSTyType c r (STVar x) = substSTyVar r (thick c x)
substSTyType _ _ STUnit = STUnit
substSTyType _ _ STBool = STBool
substSTyType _ _ STNat = STNat
substSTyType c r (STProd a b) = STProd (substSTyType c r a) (substSTyType c r b)
substSTyType c r (STArr a b) = STArr (substSTyType c r a) (substSTyType c r b)
substSTyType c r (STAllSize b) = STAllSize (substSTyType c (shiftSTySize Zero r) b)
substSTyType c r (STLtArr i s b) = STLtArr i s (substSTyType c r b)
substSTyType c r (STLeArr s1 s2 b) = STLeArr s1 s2 (substSTyType c r b)
substSTyType c r (STDelayed s b) = STDelayed s (substSTyType c (shiftSTySize Zero r) b)
substSTyType c r (STList s a) = STList s (substSTyType c r a)
substSTyType c r (STMu d s as) = STMu d s (substSTysType c r as)
substSTyType c r (STNu d s as) = STNu d s (substSTysType c r as)
substSTyType c r (STAllType b) = STAllType (substSTyType (Succ c) (shiftSTyType Zero r) b)

-- | Substitute small type @r@ across a list of 'STy'.
substSTysType :: Nat -> STy -> List STy -> List STy
substSTysType _ _ [] = []
substSTysType c r (t : ts) = substSTyType c r t : substSTysType c r ts

-- | Look up payload argument @x@ during parallel parameter instantiation.
nthSTy :: List STy -> Nat -> STy
nthSTy [] _ = STUnit
nthSTy (t : _) Zero = t
nthSTy (_ : ts) (Succ x) = nthSTy ts x

{- | Instantiate a declaration field type with payload arguments @args@ and outer size @s@.
Size variable @0@ maps to @s@ when @extDepth = Zero@; deeper size binders stay bound.
-}
instSTyParams :: Nat -> List STy -> ExtSizeExpr -> STy -> STy
instSTyParams _ args _ (STVar x) = nthSTy args x
instSTyParams _ _ _ STUnit = STUnit
instSTyParams _ _ _ STBool = STBool
instSTyParams _ _ _ STNat = STNat
instSTyParams k args s (STProd a b) = STProd (instSTyParams k args s a) (instSTyParams k args s b)
instSTyParams k args s (STArr a b) = STArr (instSTyParams k args s a) (instSTyParams k args s b)
instSTyParams k args s (STAllSize b) = STAllSize (instSTyParams (Succ k) (shiftSTysSize Zero args) (shiftExtSize Zero s) b)
instSTyParams k args s (STLtArr i hi b) =
    STLtArr i (instExtParam k s hi) (instSTyParams k args s b)
instSTyParams k args s (STLeArr lo hi b) =
    STLeArr (instExtParam k s lo) (instExtParam k s hi) (instSTyParams k args s b)
instSTyParams k args s (STDelayed hi b) =
    STDelayed (instExtParam k s hi) (instSTyParams (Succ k) (shiftSTysSize Zero args) (shiftExtSize Zero s) b)
instSTyParams k args s (STList hi a) =
    STList (instExtParam k s hi) (instSTyParams k args s a)
instSTyParams k args s (STMu d hi as) =
    STMu d (instExtParam k s hi) (instSTysParams k args s as)
instSTyParams k args s (STNu d hi as) =
    STNu d (instExtParam k s hi) (instSTysParams k args s as)
instSTyParams k args s (STAllType b) = STAllType (instSTyParams k (shiftSTysType Zero args) s b)

-- | Helper replacing a matched variable with @s@ in 'instExtParam'.
instExtParamIf :: ExtSizeExpr -> Nat -> Bool -> ExtSizeExpr
instExtParamIf s _ True = s
instExtParamIf _ x False = EFin (SVar x)

-- | Helper dispatching 'instExtParam' on a finite 'SizeExpr' without nested patterns.
instExtParamFin :: Nat -> ExtSizeExpr -> SizeExpr -> ExtSizeExpr
instExtParamFin k s (SVar x) = instExtParamIf s x (eqNat k x)
instExtParamFin _ _ Size0 = EFin Size0
instExtParamFin _ _ (SizeUp i) = EFin (SizeUp i)
instExtParamFin _ _ (SizeMax i j) = EFin (SizeMax i j)

-- | Replace size variable @k@ when it appears bare as @EFin (SVar k)@ with @s@.
instExtParam :: Nat -> ExtSizeExpr -> ExtSizeExpr -> ExtSizeExpr
instExtParam _ _ EInfty = EInfty
instExtParam k s (EFin sf) = instExtParamFin k s sf

-- | Instantiate a list of declaration field types.
instSTysParams :: Nat -> List STy -> ExtSizeExpr -> List STy -> List STy
instSTysParams _ _ _ [] = []
instSTysParams k args s (t : ts) = instSTyParams k args s t : instSTysParams k args s ts

{- | Instantiate constructor field types at payload arguments @args@, outer size
@s@, and (when @hasEx = True@) existential bounded size @j <# s@.
-}
instConFields :: Bool -> List STy -> ExtSizeExpr -> SizeExpr -> List STy -> List STy
instConFields False args s _ fs = instSTysParams Zero args s fs
instConFields True args s j fs =
    substSTysSize Zero j (instSTysParams (Succ Zero) (shiftSTysSize Zero args) (shiftExtSize Zero s) fs)

-- | Canonical uniform parameter list @[STVar 0, STVar 1, ..., STVar (n - 1)]@.
paramVars :: Nat -> List STy
paramVars n = paramVarsFrom Zero n

-- | Helper building @[STVar k, ..., STVar (k + n - 1)]@.
paramVarsFrom :: Nat -> Nat -> List STy
paramVarsFrom _ Zero = []
paramVarsFrom k (Succ n) = STVar k : paramVarsFrom (Succ k) n

-- | Helper turning a variable equality check into 'Polarity'.
polIfEq :: Bool -> Polarity
polIfEq True = Pos
polIfEq False = Irr

-- | Polarity of size variable @v@ inside a bounded 'SizeExpr' (always 'Pos' or 'Irr').
sizePolSize :: Nat -> SizeExpr -> Polarity
sizePolSize v (SVar x) = polIfEq (eqNat v x)
sizePolSize _ Size0 = Irr
sizePolSize v (SizeUp i) = sizePolSize v i
sizePolSize v (SizeMax i j) = joinPol (sizePolSize v i) (sizePolSize v j)

-- | Polarity of size variable @v@ inside an 'ExtSizeExpr'.
sizePolExt :: Nat -> ExtSizeExpr -> Polarity
sizePolExt v (EFin i) = sizePolSize v i
sizePolExt _ EInfty = Irr

-- | Polarity of size variable @v@ inside an 'STy'.
sizePolOf :: Nat -> STy -> Polarity
sizePolOf _ (STVar _) = Irr
sizePolOf _ STUnit = Irr
sizePolOf _ STBool = Irr
sizePolOf _ STNat = Irr
sizePolOf v (STProd a b) = joinPol (sizePolOf v a) (sizePolOf v b)
sizePolOf v (STArr a b) = joinPol (flipPol (sizePolOf v a)) (sizePolOf v b)
sizePolOf v (STAllSize b) = sizePolOf (Succ v) b
sizePolOf v (STLtArr i s b) = joinPol (joinPol (sizePolSize v i) (flipPol (sizePolExt v s))) (sizePolOf v b)
sizePolOf v (STLeArr s1 s2 b) = joinPol (joinPol (sizePolExt v s1) (flipPol (sizePolExt v s2))) (sizePolOf v b)
sizePolOf v (STDelayed s b) = joinPol (flipPol (sizePolExt v s)) (sizePolOf (Succ v) b)
sizePolOf v (STList s a) = joinPol (sizePolExt v s) (sizePolOf v a)
sizePolOf v (STMu _ s as) = joinPol (sizePolExt v s) (sizePolOfList v as)
sizePolOf v (STNu _ s as) = joinPol (flipPol (sizePolExt v s)) (sizePolOfList v as)
sizePolOf v (STAllType b) = sizePolOf v b

-- | Combined polarity of size variable @v@ across a list of 'STy'.
sizePolOfList :: Nat -> List STy -> Polarity
sizePolOfList _ [] = Irr
sizePolOfList v (t : ts) = joinPol (sizePolOf v t) (sizePolOfList v ts)

--------------------------------------------------------------------------------
-- Sized datatype signatures, strict positivity, and polarized variance
--------------------------------------------------------------------------------

-- | Inductive versus coinductive declaration kind.
data SDeclKind
    = InductiveDecl
    | CoinductiveDecl
    deriving (Eq, Show)

{- | A sized constructor specification.
When the boolean flag is 'True' (inductive recursive constructors), size
variable @0@ is an existentially bound @j <# i@ and size variable @1@ is the
datatype's size parameter @i@. When 'False', size variable @0@ is @i@.
-}
data SConSpec = MkSCon Bool (List STy)
    deriving (Eq, Show)

-- | A sized datatype declaration: kind, payload arity, and constructors.
data SDecl = MkSDecl SDeclKind Nat (List SConSpec)
    deriving (Eq, Show)

-- | A signature of ordered sized datatype declarations.
type SSig = List SDecl

-- | Number of declarations in an 'SSig'.
lenSSig :: SSig -> Nat
lenSSig [] = Zero
lenSSig (_ : ds) = Succ (lenSSig ds)

-- | Count types in a list.
lenSTys :: List STy -> Nat
lenSTys [] = Zero
lenSTys (_ : ts) = Succ (lenSTys ts)

{- | Allowed size expression inside a datatype declaration field with
@sizeDepth@ size binders in scope: 'Size0', 'EInfty', or a bare size variable
below @sizeDepth@. Restricting field sizes to this shape ensures that
'instConFields' never forms @SizeUp Infty@ and leaves no dangling size variable
when instantiating a declaration at any @s :: ExtSizeExpr@.
-}
type FieldSizeOk :: Nat -> ExtSizeExpr -> Type
data FieldSizeOk sizeDepth s where
    FSZero :: FieldSizeOk sizeDepth (EFin Size0)
    FSInfty :: FieldSizeOk sizeDepth EInfty
    FSVar :: LTNat x sizeDepth -> FieldSizeOk sizeDepth (EFin (SVar x))

{- | Strictly positive non-recursive field type referring only to declarations
strictly before @bound@, size variables below @sizeDepth@, and payload
variables below @arity@.
All payload variables appear strictly positively (so payload parameters are
covariant for 'SizeSub').
-}
type PosSTy :: SSig -> Nat -> Nat -> Nat -> STy -> Type
data PosSTy sig bound sizeDepth arity t where
    PSTVar :: LTNat x arity -> PosSTy sig bound sizeDepth arity (STVar x)
    PSTUnit :: PosSTy sig bound sizeDepth arity STUnit
    PSTBool :: PosSTy sig bound sizeDepth arity STBool
    PSTNat :: PosSTy sig bound sizeDepth arity STNat
    PSTProd ::
        PosSTy sig bound sizeDepth arity a ->
        PosSTy sig bound sizeDepth arity b ->
        PosSTy sig bound sizeDepth arity (STProd a b)
    PSTArr ::
        PosSTy sig bound Zero Zero a ->
        PosSTy sig bound sizeDepth arity b ->
        PosSTy sig bound sizeDepth arity (STArr a b)
    PSTList ::
        FieldSizeOk sizeDepth s ->
        PosSTy sig bound sizeDepth arity a ->
        PosSTy sig bound sizeDepth arity (STList s a)
    PSTMu ::
        LTNat d bound ->
        Lookup sig d (MkSDecl InductiveDecl dArity dCons) ->
        FieldSizeOk sizeDepth s ->
        lenSTys as :~: dArity ->
        PosSTys sig bound sizeDepth arity as ->
        PosSTy sig bound sizeDepth arity (STMu d s as)
    PSTNu ::
        LTNat d bound ->
        Lookup sig d (MkSDecl CoinductiveDecl dArity dCons) ->
        FieldSizeOk sizeDepth s ->
        lenSTys as :~: dArity ->
        PosSTys sig bound sizeDepth arity as ->
        PosSTy sig bound sizeDepth arity (STNu d s as)

-- | Pointwise 'PosSTy' on payload argument lists.
type PosSTys :: SSig -> Nat -> Nat -> Nat -> List STy -> Type
data PosSTys sig bound sizeDepth arity ts where
    PSTsNil :: PosSTys sig bound sizeDepth arity []
    PSTsCons ::
        PosSTy sig bound sizeDepth arity t ->
        PosSTys sig bound sizeDepth arity ts ->
        PosSTys sig bound sizeDepth arity (t : ts)

{- | Well-formed inductive constructor field for declaration @d@ with payload
arity @arity@: strictly positive in @d@, uniform payload arguments, and every
recursive occurrence guarded by the existential size @SVar Zero@ (@j <# i@).
Non-existential constructors ('hasEx = False') use only closed sizes
(@sizeDepth = Zero@); existential constructors ('hasEx = True') may reference
the existential size @SVar Zero@ (@sizeDepth = Succ Zero@) and never the outer
limit parameter @i@ directly, ensuring continuous @EInfty@ unfolding and
O(1) non-recursive monotonicity.
-}
type MuFieldOk :: SSig -> Nat -> Nat -> Bool -> STy -> Type
data MuFieldOk sig d arity hasEx f where
    MFBase ::
        PosSTy sig d Zero arity f ->
        MuFieldOk sig d arity False f
    MFBaseEx ::
        isCovariant (sizePolOf Zero f) :~: True ->
        PosSTy sig d (Succ Zero) arity f ->
        MuFieldOk sig d arity True f
    MFSelf ::
        MuFieldOk sig d arity True (STMu d (EFin (SVar Zero)) (paramVars arity))
    MFListSelf ::
        FieldSizeOk (Succ Zero) s ->
        MuFieldOk sig d arity True f ->
        MuFieldOk sig d arity True (STList s f)
    MFProd ::
        MuFieldOk sig d arity True a ->
        MuFieldOk sig d arity True b ->
        MuFieldOk sig d arity True (STProd a b)
    MFArr ::
        PosSTy sig d Zero Zero a ->
        MuFieldOk sig d arity True b ->
        MuFieldOk sig d arity True (STArr a b)

-- | Pointwise 'MuFieldOk' across a constructor's field list.
type MuFieldsOk :: SSig -> Nat -> Nat -> Bool -> List STy -> Type
data MuFieldsOk sig d arity hasEx fs where
    MFsNil :: MuFieldsOk sig d arity hasEx []
    MFsCons ::
        MuFieldOk sig d arity hasEx f ->
        MuFieldsOk sig d arity hasEx fs ->
        MuFieldsOk sig d arity hasEx (f : fs)

{- | Well-formed coinductive constructor field for declaration @d@ with payload
arity @arity@: either a contravariant non-recursive field or a lazy 'STDelayed'
field whose forced body uses @STNu d (EFin (SVar Zero)) (paramVars arity)@
strictly positively at @j <# i@.
-}
type NuFieldOk :: SSig -> Nat -> Nat -> STy -> Type
data NuFieldOk sig d arity f where
    NFBase ::
        isContravariant (sizePolOf Zero f) :~: True ->
        PosSTy sig d (Succ Zero) arity f ->
        NuFieldOk sig d arity f
    NFDelaySelf ::
        NuFieldOk sig d arity (STDelayed (EFin (SVar Zero)) (STNu d (EFin (SVar Zero)) (paramVars arity)))
    NFDelayArr ::
        PosSTy sig d Zero Zero a ->
        NuFieldOk sig d arity (STDelayed (EFin (SVar Zero)) (STArr a (STNu d (EFin (SVar Zero)) (paramVars arity))))

-- | Pointwise 'NuFieldOk' across a coinductive constructor's field list.
type NuFieldsOk :: SSig -> Nat -> Nat -> List STy -> Type
data NuFieldsOk sig d arity fs where
    NFsNil :: NuFieldsOk sig d arity []
    NFsCons :: NuFieldOk sig d arity f -> NuFieldsOk sig d arity fs -> NuFieldsOk sig d arity (f : fs)

-- | Well-formedness of one constructor of declaration @d@.
type WfSCon :: SSig -> SDeclKind -> Nat -> Nat -> SConSpec -> Type
data WfSCon sig kind d arity con where
    WfSMuCon :: MuFieldsOk sig d arity hasEx fs -> WfSCon sig InductiveDecl d arity (MkSCon hasEx fs)
    WfSNuCon :: NuFieldsOk sig d arity fs -> WfSCon sig CoinductiveDecl d arity (MkSCon False fs)

-- | Well-formedness of all constructors of declaration @d@.
type WfSCons :: SSig -> SDeclKind -> Nat -> Nat -> List SConSpec -> Type
data WfSCons sig kind d arity cons where
    WfSConsNil :: WfSCons sig kind d arity []
    WfSConsCons ::
        WfSCon sig kind d arity c ->
        WfSCons sig kind d arity cs ->
        WfSCons sig kind d arity (c : cs)

-- | Well-formedness of declaration @d@.
type WfSDecl :: SSig -> Nat -> SDecl -> Type
data WfSDecl sig d decl where
    WfSDecl :: WfSCons sig kind d arity cons -> WfSDecl sig d (MkSDecl kind arity cons)

-- | Well-formedness of a suffix of declarations starting at index @d@.
type WfSDecls :: SSig -> Nat -> List SDecl -> Type
data WfSDecls sig d ds where
    WfSDeclsNil :: WfSDecls sig d []
    WfSDeclsCons ::
        WfSDecl sig d decl ->
        WfSDecls sig (Succ d) ds ->
        WfSDecls sig d (decl : ds)

-- | A strictly positive, polarity-checked, guarded sized signature.
type WfSizedSig :: SSig -> Type
data WfSizedSig sig where
    MkWfSizedSig :: WfSDecls sig Zero sig -> WfSizedSig sig

-- | Look up the 'WfSDecl' witness for any declaration @d@ in a 'WfSizedSig'.
lookupWfSDecl ::
    WfSizedSig sig ->
    Lookup sig d decl ->
    WfSDecl sig d decl
lookupWfSDecl (MkWfSizedSig ds) l = go Zero ds l
  where
    go :: foreach (k :: Nat) -> WfSDecls sig k remDecls -> Lookup remDecls j decl -> WfSDecl sig (plusNat k j) decl
    go _ WfSDeclsNil l' = case l' of {}
    go k (WfSDeclsCons wd _) LHere = case plusZeroR k of Refl -> wd
    go k (WfSDeclsCons _ rest) (LThere l') = case plusSuccR k l' of Refl -> go (Succ k) rest l'

-- | Local Peano addition for 'lookupWfSDecl'.
plusNat :: Nat -> Nat -> Nat
plusNat Zero n = n
plusNat (Succ m) n = Succ (plusNat m n)

-- | Right identity of 'plusNat'.
plusZeroR :: foreach (k :: Nat) -> plusNat k Zero :~: k
plusZeroR Zero = Refl
plusZeroR (Succ k) = case plusZeroR k of Refl -> Refl

-- | Right successor law of 'plusNat' driven by a 'Lookup'.
plusSuccR :: foreach (k :: Nat) -> Lookup remDecls j decl -> plusNat (Succ k) j :~: plusNat k (Succ j)
plusSuccR Zero _ = Refl
plusSuccR (Succ k) l = case plusSuccR k l of Refl -> Refl

--------------------------------------------------------------------------------
-- Decidable positivity & variance checker ('checkSizedSig')
--------------------------------------------------------------------------------

-- | Witness for looking up a declaration in @sig@ with its exact index.
data SDeclLookup (sig :: SSig) (d :: Nat) where
    SDeclFound :: foreach (decl :: SDecl) -> Lookup sig d decl -> SDeclLookup sig d

-- | Decide declaration lookup in @sig@.
lookupSDecl :: foreach (sig :: SSig) (d :: Nat) -> Maybe (SDeclLookup sig d)
lookupSDecl [] _ = Nothing
lookupSDecl (decl : _) Zero = Just (SDeclFound decl LHere)
lookupSDecl (_ : ds) (Succ d) = case lookupSDecl ds d of
    Nothing -> Nothing
    Just (SDeclFound decl l) -> Just (SDeclFound decl (LThere l))

-- | Decide equality on 'Nat'.
decNat :: foreach (m :: Nat) (n :: Nat) -> Maybe (m :~: n)
decNat Zero Zero = Just Refl
decNat Zero (Succ _) = Nothing
decNat (Succ _) Zero = Nothing
decNat (Succ m) (Succ n) = case decNat m n of
    Nothing -> Nothing
    Just Refl -> Just Refl

-- | Decide equality on 'Bool'.
decTrue :: foreach (b :: Bool) -> Maybe (b :~: True)
decTrue True = Just Refl
decTrue False = Nothing

-- | Decide equality on 'STy'.
decSTyEq :: foreach (a :: STy) (b :: STy) -> Maybe (a :~: b)
decSTyEq (STVar x) (STVar y) = case decNat x y of
    Nothing -> Nothing
    Just Refl -> Just Refl
decSTyEq STUnit STUnit = Just Refl
decSTyEq STBool STBool = Just Refl
decSTyEq STNat STNat = Just Refl
decSTyEq (STProd a1 a2) (STProd b1 b2) = case decSTyEq a1 b1 of
    Nothing -> Nothing
    Just Refl -> case decSTyEq a2 b2 of
        Nothing -> Nothing
        Just Refl -> Just Refl
decSTyEq (STArr a1 a2) (STArr b1 b2) = case decSTyEq a1 b1 of
    Nothing -> Nothing
    Just Refl -> case decSTyEq a2 b2 of
        Nothing -> Nothing
        Just Refl -> Just Refl
decSTyEq (STAllSize a) (STAllSize b) = case decSTyEq a b of
    Nothing -> Nothing
    Just Refl -> Just Refl
decSTyEq (STLtArr i1 s1 a) (STLtArr i2 s2 b) = case decSizeEq i1 i2 of
    Nothing -> Nothing
    Just Refl -> case decExtEq s1 s2 of
        Nothing -> Nothing
        Just Refl -> case decSTyEq a b of
            Nothing -> Nothing
            Just Refl -> Just Refl
decSTyEq (STLeArr l1 r1 a) (STLeArr l2 r2 b) = case decExtEq l1 l2 of
    Nothing -> Nothing
    Just Refl -> case decExtEq r1 r2 of
        Nothing -> Nothing
        Just Refl -> case decSTyEq a b of
            Nothing -> Nothing
            Just Refl -> Just Refl
decSTyEq (STDelayed s1 a) (STDelayed s2 b) = case decExtEq s1 s2 of
    Nothing -> Nothing
    Just Refl -> case decSTyEq a b of
        Nothing -> Nothing
        Just Refl -> Just Refl
decSTyEq (STList s1 a) (STList s2 b) = case decExtEq s1 s2 of
    Nothing -> Nothing
    Just Refl -> case decSTyEq a b of
        Nothing -> Nothing
        Just Refl -> Just Refl
decSTyEq (STMu d1 s1 as1) (STMu d2 s2 as2) = case decNat d1 d2 of
    Nothing -> Nothing
    Just Refl -> case decExtEq s1 s2 of
        Nothing -> Nothing
        Just Refl -> case decSTysEq as1 as2 of
            Nothing -> Nothing
            Just Refl -> Just Refl
decSTyEq (STNu d1 s1 as1) (STNu d2 s2 as2) = case decNat d1 d2 of
    Nothing -> Nothing
    Just Refl -> case decExtEq s1 s2 of
        Nothing -> Nothing
        Just Refl -> case decSTysEq as1 as2 of
            Nothing -> Nothing
            Just Refl -> Just Refl
decSTyEq (STAllType a) (STAllType b) = case decSTyEq a b of
    Nothing -> Nothing
    Just Refl -> Just Refl
decSTyEq _ _ = Nothing

-- | Helper deciding 'ExtSizeExpr' equality inside 'decSTyEq'.
decExtEq :: foreach (a :: ExtSizeExpr) (b :: ExtSizeExpr) -> Maybe (a :~: b)
decExtEq EInfty EInfty = Just Refl
decExtEq (EFin a) (EFin b) = case decSizeEq a b of
    Nothing -> Nothing
    Just Refl -> Just Refl
decExtEq (EFin _) EInfty = Nothing
decExtEq EInfty (EFin _) = Nothing

-- | Decide equality on lists of 'STy'.
decSTysEq :: foreach (as :: List STy) (bs :: List STy) -> Maybe (as :~: bs)
decSTysEq [] [] = Just Refl
decSTysEq (a : as) (b : bs) = case decSTyEq a b of
    Nothing -> Nothing
    Just Refl -> case decSTysEq as bs of
        Nothing -> Nothing
        Just Refl -> Just Refl
decSTysEq [] (_ : _) = Nothing
decSTysEq (_ : _) [] = Nothing

-- | Check 'FieldSizeOk' for an extended size inside a declaration field.
checkFieldSizeOk :: foreach (sizeDepth :: Nat) (s :: ExtSizeExpr) -> Maybe (FieldSizeOk sizeDepth s)
checkFieldSizeOk _ (EFin Size0) = Just FSZero
checkFieldSizeOk _ EInfty = Just FSInfty
checkFieldSizeOk sizeDepth (EFin (SVar x)) = case decLT x sizeDepth of
    No _ -> Nothing
    Yes lt -> Just (FSVar lt)
checkFieldSizeOk _ (EFin (SizeUp _)) = Nothing
checkFieldSizeOk _ (EFin (SizeMax _ _)) = Nothing

-- | Check 'PosSTy' for a non-recursive field type.
checkPosSTy ::
    foreach (sig :: SSig) (bound :: Nat) (sizeDepth :: Nat) (arity :: Nat) (t :: STy) ->
    Maybe (PosSTy sig bound sizeDepth arity t)
checkPosSTy _ _ _ arity (STVar x) = case decLT x arity of
    No _ -> Nothing
    Yes lt -> Just (PSTVar lt)
checkPosSTy _ _ _ _ STUnit = Just PSTUnit
checkPosSTy _ _ _ _ STBool = Just PSTBool
checkPosSTy _ _ _ _ STNat = Just PSTNat
checkPosSTy sig bound sizeDepth arity (STProd a b) = case checkPosSTy sig bound sizeDepth arity a of
    Nothing -> Nothing
    Just pa -> case checkPosSTy sig bound sizeDepth arity b of
        Nothing -> Nothing
        Just pb -> Just (PSTProd pa pb)
checkPosSTy sig bound sizeDepth arity (STArr a b) = case checkPosSTy sig bound Zero Zero a of
    Nothing -> Nothing
    Just pa -> case checkPosSTy sig bound sizeDepth arity b of
        Nothing -> Nothing
        Just pb -> Just (PSTArr pa pb)
checkPosSTy sig bound sizeDepth arity (STList s a) = case checkFieldSizeOk sizeDepth s of
    Nothing -> Nothing
    Just fs -> case checkPosSTy sig bound sizeDepth arity a of
        Nothing -> Nothing
        Just pa -> Just (PSTList fs pa)
checkPosSTy sig bound sizeDepth arity (STMu d s as) = case decLT d bound of
    No _ -> Nothing
    Yes lt -> case lookupSDecl sig d of
        Nothing -> Nothing
        Just (SDeclFound (MkSDecl InductiveDecl dArity _) ld) -> case checkFieldSizeOk sizeDepth s of
            Nothing -> Nothing
            Just fs -> case decNat (lenSTys as) dArity of
                Nothing -> Nothing
                Just eqLen -> case checkPosSTys sig bound sizeDepth arity as of
                    Nothing -> Nothing
                    Just pas -> Just (PSTMu lt ld fs eqLen pas)
        Just (SDeclFound (MkSDecl CoinductiveDecl _ _) _) -> Nothing
checkPosSTy sig bound sizeDepth arity (STNu d s as) = case decLT d bound of
    No _ -> Nothing
    Yes lt -> case lookupSDecl sig d of
        Nothing -> Nothing
        Just (SDeclFound (MkSDecl CoinductiveDecl dArity _) ld) -> case checkFieldSizeOk sizeDepth s of
            Nothing -> Nothing
            Just fs -> case decNat (lenSTys as) dArity of
                Nothing -> Nothing
                Just eqLen -> case checkPosSTys sig bound sizeDepth arity as of
                    Nothing -> Nothing
                    Just pas -> Just (PSTNu lt ld fs eqLen pas)
        Just (SDeclFound (MkSDecl InductiveDecl _ _) _) -> Nothing
checkPosSTy _ _ _ _ (STAllSize _) = Nothing
checkPosSTy _ _ _ _ (STLtArr _ _ _) = Nothing
checkPosSTy _ _ _ _ (STLeArr _ _ _) = Nothing
checkPosSTy _ _ _ _ (STDelayed _ _) = Nothing
checkPosSTy _ _ _ _ (STAllType _) = Nothing

-- | Check 'PosSTys' on a list of payload arguments.
checkPosSTys ::
    foreach (sig :: SSig) (bound :: Nat) (sizeDepth :: Nat) (arity :: Nat) (ts :: List STy) ->
    Maybe (PosSTys sig bound sizeDepth arity ts)
checkPosSTys _ _ _ _ [] = Just PSTsNil
checkPosSTys sig bound sizeDepth arity (t : ts) = case checkPosSTy sig bound sizeDepth arity t of
    Nothing -> Nothing
    Just pt -> case checkPosSTys sig bound sizeDepth arity ts of
        Nothing -> Nothing
        Just pts -> Just (PSTsCons pt pts)

-- | Check 'MuFieldOk' for one inductive constructor field.
checkMuField ::
    foreach (sig :: SSig) (d :: Nat) (arity :: Nat) (hasEx :: Bool) (f :: STy) ->
    Maybe (MuFieldOk sig d arity hasEx f)
checkMuField sig d arity False f = case checkPosSTy sig d Zero arity f of
    Nothing -> Nothing
    Just pf -> Just (MFBase pf)
checkMuField sig d arity True f = case decSTyEq f (STMu d (EFin (SVar Zero)) (paramVars arity)) of
    Just Refl -> Just MFSelf
    Nothing -> case f of
        STList s inner -> case checkFieldSizeOk (Succ Zero) s of
            Just fs -> case checkMuField sig d arity True inner of
                Just pin -> Just (MFListSelf fs pin)
                Nothing -> checkMuFieldBaseEx sig d arity (STList s inner)
            Nothing -> checkMuFieldBaseEx sig d arity (STList s inner)
        STProd a b -> case checkMuField sig d arity True a of
            Just pa -> case checkMuField sig d arity True b of
                Just pb -> Just (MFProd pa pb)
                Nothing -> checkMuFieldBaseEx sig d arity (STProd a b)
            Nothing -> checkMuFieldBaseEx sig d arity (STProd a b)
        STArr a b -> case checkPosSTy sig d Zero Zero a of
            Just pa -> case checkMuField sig d arity True b of
                Just pb -> Just (MFArr pa pb)
                Nothing -> checkMuFieldBaseEx sig d arity (STArr a b)
            Nothing -> checkMuFieldBaseEx sig d arity (STArr a b)
        _ -> checkMuFieldBaseEx sig d arity f

-- | Check a non-recursive covariant field inside an existential inductive constructor.
checkMuFieldBaseEx ::
    foreach (sig :: SSig) (d :: Nat) (arity :: Nat) (f :: STy) ->
    Maybe (MuFieldOk sig d arity True f)
checkMuFieldBaseEx sig d arity f = case decTrue (isCovariant (sizePolOf Zero f)) of
    Nothing -> Nothing
    Just c0 -> case checkPosSTy sig d (Succ Zero) arity f of
        Nothing -> Nothing
        Just pf -> Just (MFBaseEx c0 pf)

-- | Check 'MuFieldsOk' across a list of inductive fields.
checkMuFields ::
    foreach (sig :: SSig) (d :: Nat) (arity :: Nat) (hasEx :: Bool) (fs :: List STy) ->
    Maybe (MuFieldsOk sig d arity hasEx fs)
checkMuFields _ _ _ _ [] = Just MFsNil
checkMuFields sig d arity hasEx (f : fs) = case checkMuField sig d arity hasEx f of
    Nothing -> Nothing
    Just pf -> case checkMuFields sig d arity hasEx fs of
        Nothing -> Nothing
        Just pfs -> Just (MFsCons pf pfs)

-- | Check 'NuFieldOk' for one coinductive constructor field.
checkNuField ::
    foreach (sig :: SSig) (d :: Nat) (arity :: Nat) (f :: STy) ->
    Maybe (NuFieldOk sig d arity f)
checkNuField sig d arity f =
    case decSTyEq f (STDelayed (EFin (SVar Zero)) (STNu d (EFin (SVar Zero)) (paramVars arity))) of
        Just Refl -> Just NFDelaySelf
        Nothing -> case f of
            STDelayed (EFin (SVar Zero)) (STArr a b) ->
                case decSTyEq b (STNu d (EFin (SVar Zero)) (paramVars arity)) of
                    Just Refl -> case checkPosSTy sig d Zero Zero a of
                        Nothing -> Nothing
                        Just pa -> Just (NFDelayArr pa)
                    Nothing -> checkNuBase sig d arity f
            _ -> checkNuBase sig d arity f

-- | Check a non-recursive contravariant field in a coinductive constructor.
checkNuBase ::
    foreach (sig :: SSig) (d :: Nat) (arity :: Nat) (f :: STy) ->
    Maybe (NuFieldOk sig d arity f)
checkNuBase sig d arity f = case decTrue (isContravariant (sizePolOf Zero f)) of
    Nothing -> Nothing
    Just contra -> case checkPosSTy sig d (Succ Zero) arity f of
        Nothing -> Nothing
        Just pf -> Just (NFBase contra pf)

-- | Check 'NuFieldsOk' across a list of coinductive fields.
checkNuFields ::
    foreach (sig :: SSig) (d :: Nat) (arity :: Nat) (fs :: List STy) ->
    Maybe (NuFieldsOk sig d arity fs)
checkNuFields _ _ _ [] = Just NFsNil
checkNuFields sig d arity (f : fs) = case checkNuField sig d arity f of
    Nothing -> Nothing
    Just pf -> case checkNuFields sig d arity fs of
        Nothing -> Nothing
        Just pfs -> Just (NFsCons pf pfs)

-- | Check 'WfSCon' for one constructor.
checkSCon ::
    foreach (sig :: SSig) (kind :: SDeclKind) (d :: Nat) (arity :: Nat) (con :: SConSpec) ->
    Maybe (WfSCon sig kind d arity con)
checkSCon sig InductiveDecl d arity (MkSCon hasEx fs) = case checkMuFields sig d arity hasEx fs of
    Nothing -> Nothing
    Just pfs -> Just (WfSMuCon pfs)
checkSCon sig CoinductiveDecl d arity (MkSCon False fs) = case checkNuFields sig d arity fs of
    Nothing -> Nothing
    Just pfs -> Just (WfSNuCon pfs)
checkSCon _ CoinductiveDecl _ _ (MkSCon True _) = Nothing

-- | Check 'WfSCons' for all constructors of a declaration.
checkSCons ::
    foreach (sig :: SSig) (kind :: SDeclKind) (d :: Nat) (arity :: Nat) (cons :: List SConSpec) ->
    Maybe (WfSCons sig kind d arity cons)
checkSCons _ _ _ _ [] = Just WfSConsNil
checkSCons sig kind d arity (c : cs) = case checkSCon sig kind d arity c of
    Nothing -> Nothing
    Just pc -> case checkSCons sig kind d arity cs of
        Nothing -> Nothing
        Just pcs -> Just (WfSConsCons pc pcs)

-- | Check 'WfSDecls' across the remaining declarations of @sig@.
checkSDecls ::
    foreach (sig :: SSig) (d :: Nat) (remDecls :: List SDecl) ->
    Maybe (WfSDecls sig d remDecls)
checkSDecls _ _ [] = Just WfSDeclsNil
checkSDecls sig d (MkSDecl kind arity cons : rest) = case checkSCons sig kind d arity cons of
    Nothing -> Nothing
    Just pcons -> case checkSDecls sig (Succ d) rest of
        Nothing -> Nothing
        Just prest -> Just (WfSDeclsCons (WfSDecl pcons) prest)

-- | Decide whether a sized signature satisfies strict positivity, polarized variance, and guardedness.
checkSizedSig :: foreach (sig :: SSig) -> Maybe (WfSizedSig sig)
checkSizedSig sig = case checkSDecls sig Zero sig of
    Nothing -> Nothing
    Just ds -> Just (MkWfSizedSig ds)

--------------------------------------------------------------------------------
-- Stratified type well-formedness ('WfSTy')
--------------------------------------------------------------------------------

{- | Stratified well-formedness of sized types at universe level 'SLevel' with
@tvCount@ payload type variables in scope.
-}
type WfSTy :: SSig -> Nat -> SLevel -> STy -> Type
data WfSTy sig tvCount lvl t where
    WfSTVar :: LTNat x tvCount -> WfSTy sig tvCount SL0 (STVar x)
    WfSTUnit :: WfSTy sig tvCount SL0 STUnit
    WfSTBool :: WfSTy sig tvCount SL0 STBool
    WfSTNat :: WfSTy sig tvCount SL0 STNat
    WfSTProd :: WfSTy sig tvCount SL0 a -> WfSTy sig tvCount SL0 b -> WfSTy sig tvCount SL0 (STProd a b)
    WfSTArr :: WfSTy sig tvCount SL0 a -> WfSTy sig tvCount lvl b -> WfSTy sig tvCount lvl (STArr a b)
    WfSTAllSize :: WfSTy sig tvCount lvl b -> WfSTy sig tvCount lvl (STAllSize b)
    WfSTLtArr :: WfSTy sig tvCount lvl b -> WfSTy sig tvCount lvl (STLtArr i s b)
    WfSTLeArr :: WfSTy sig tvCount lvl b -> WfSTy sig tvCount lvl (STLeArr s1 s2 b)
    WfSTDelayed :: WfSTy sig tvCount SL0 b -> WfSTy sig tvCount SL0 (STDelayed s b)
    WfSTList :: WfSTy sig tvCount SL0 a -> WfSTy sig tvCount SL0 (STList s a)
    WfSTMu ::
        Lookup sig d (MkSDecl InductiveDecl arity cons) ->
        lenSTys as :~: arity ->
        WfSTys sig tvCount as ->
        WfSTy sig tvCount SL0 (STMu d s as)
    WfSTNu ::
        Lookup sig d (MkSDecl CoinductiveDecl arity cons) ->
        lenSTys as :~: arity ->
        WfSTys sig tvCount as ->
        WfSTy sig tvCount SL0 (STNu d s as)
    WfSTAllType :: WfSTy sig (Succ tvCount) SL1 b -> WfSTy sig tvCount SL1 (STAllType b)
    WfST0To1 :: WfSTy sig tvCount SL0 t -> WfSTy sig tvCount SL1 t

-- | Pointwise 'SL0' well-formedness on payload argument lists.
type WfSTys :: SSig -> Nat -> List STy -> Type
data WfSTys sig tvCount ts where
    WfSTysNil :: WfSTys sig tvCount []
    WfSTysCons :: WfSTy sig tvCount SL0 t -> WfSTys sig tvCount ts -> WfSTys sig tvCount (t : ts)

--------------------------------------------------------------------------------
-- Directional size subtyping ('SizeSub', matching SizeSub# with no symmetry)
--------------------------------------------------------------------------------

{- | Directional size subtyping @sig; ctx; tvCount |-_lvl a <: b@.
Matches polarized subtyping in Abel et al. and @SizeSub#@ in @sized-types.rst@
with NO symmetry rule.
-}
type SizeSub :: SSig -> SizeCtx -> Nat -> SLevel -> STy -> STy -> Type
data SizeSub sig ctx tvCount lvl a b where
    SubRefl :: SizeSub sig ctx tvCount lvl a a
    Sub0To1 ::
        WfSTy sig tvCount SL0 a ->
        WfSTy sig tvCount SL0 b ->
        SizeSub sig ctx tvCount SL0 a b ->
        SizeSub sig ctx tvCount SL1 a b
    SubTrans ::
        forall sig ctx tvCount lvl a c.
        foreach (b :: STy) ->
        WfSTy sig tvCount lvl b ->
        SizeSub sig ctx tvCount lvl a b ->
        SizeSub sig ctx tvCount lvl b c ->
        SizeSub sig ctx tvCount lvl a c
    SubProd ::
        SizeSub sig ctx tvCount SL0 a1 a2 ->
        SizeSub sig ctx tvCount SL0 b1 b2 ->
        SizeSub sig ctx tvCount SL0 (STProd a1 b1) (STProd a2 b2)
    SubFun ::
        SizeSub sig ctx tvCount SL0 a2 a1 ->
        SizeSub sig ctx tvCount lvl b1 b2 ->
        SizeSub sig ctx tvCount lvl (STArr a1 b1) (STArr a2 b2)
    SubList ::
        SizeLe ctx s1 s2 ->
        SizeSub sig ctx tvCount SL0 a1 a2 ->
        SizeSub sig ctx tvCount SL0 (STList s1 a1) (STList s2 a2)
    SubInd ::
        Lookup sig d (MkSDecl InductiveDecl arity cons) ->
        lenSTys as1 :~: arity ->
        WfSTys sig tvCount as1 ->
        WfSTys sig tvCount as2 ->
        SizeLe ctx s1 s2 ->
        SizeSubList sig ctx tvCount as1 as2 ->
        SizeSub sig ctx tvCount SL0 (STMu d s1 as1) (STMu d s2 as2)
    SubCoind ::
        Lookup sig d (MkSDecl CoinductiveDecl arity cons) ->
        lenSTys as1 :~: arity ->
        WfSTys sig tvCount as1 ->
        WfSTys sig tvCount as2 ->
        SizeLe ctx s2 s1 ->
        SizeSubList sig ctx tvCount as1 as2 ->
        SizeSub sig ctx tvCount SL0 (STNu d s1 as1) (STNu d s2 as2)
    SubDelay ::
        SizeLe ctx s2 s1 ->
        SizeSub sig (CstLt (SVar Zero) (shiftExtSize Zero s2) : shiftSizeCtx Zero ctx) tvCount SL0 b1 b2 ->
        SizeSub sig ctx tvCount SL0 (STDelayed s1 b1) (STDelayed s2 b2)
    SubAllSize ::
        SizeSub sig (shiftSizeCtx Zero ctx) tvCount lvl b1 b2 ->
        SizeSub sig ctx tvCount lvl (STAllSize b1) (STAllSize b2)
    SubLtArr ::
        SizeLt (CstLt i2 s2 : ctx) i1 s1 ->
        SizeSub sig (CstLt i2 s2 : ctx) tvCount lvl b1 b2 ->
        SizeSub sig ctx tvCount lvl (STLtArr i1 s1 b1) (STLtArr i2 s2 b2)
    SubLeArr ::
        SizeLe (CstLe l2 r2 : ctx) l1 r1 ->
        SizeSub sig (CstLe l2 r2 : ctx) tvCount lvl b1 b2 ->
        SizeSub sig ctx tvCount lvl (STLeArr l1 r1 b1) (STLeArr l2 r2 b2)
    SubAllType ::
        SizeSub sig ctx (Succ tvCount) SL1 b1 b2 ->
        SizeSub sig ctx tvCount SL1 (STAllType b1) (STAllType b2)

-- | Pointwise directional subtyping on covariant payload lists.
type SizeSubList :: SSig -> SizeCtx -> Nat -> List STy -> List STy -> Type
data SizeSubList sig ctx tvCount as bs where
    SubListNil :: SizeSubList sig ctx tvCount [] []
    SubListCons ::
        SizeSub sig ctx tvCount SL0 a b ->
        SizeSubList sig ctx tvCount as bs ->
        SizeSubList sig ctx tvCount (a : as) (b : bs)
