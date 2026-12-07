{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Standalone sized-types expression syntax ('SExpr'), stratified typing
judgment ('SHasType') with well-founded sized recursion ('SEFixSize'),
call-by-name operational semantics ('SStep', 'SValue'), determinism, and exact
erasure simulation into "DHCore.Dep.EraseThm" ('eraseSExpr', 'eraseSStep',
'eraseSSteps').

See Note [Curry-style size erasure and SEFixSize simulation].
-}
module DHCore.Dep.Sized.Typing (
    -- * Sized expression syntax and term substitution
    SExpr (..),
    shiftSExpr (..),
    shiftSExprs (..),
    substSExprVar (..),
    substSExpr (..),
    substSExprs (..),
    sApplyFields (..),
    sApplyConAlt (..),
    sFunTys (..),
    fixHandleTy (..),
    conAltTyFields (..),
    conAltTy (..),

    -- * Stratified typing judgment
    STyCtx,
    ConSizeGuard (..),
    SHasType (..),
    SHasTypes (..),
    SAltsOk (..),
    AltLookup (..),
    lookupSAltsOk,

    -- * Call-by-name operational semantics and determinism
    SValue (..),
    SStep (..),
    SStepsTo,
    sStepsTrans,
    sStepsSingle,
    sValueNoStep,
    sStepUnique,
    sStepsUniqueValue,

    -- * Exact erasure simulation to DHCore.Dep.EraseThm.Runtime.RTerm
    tmTags (..),
    fieldsReadyTm,
    conTags (..),
    fieldsReadyCon,
    eraseBool (..),
    eraseSExpr (..),
    eraseSExprs (..),
    eraseShiftSExpr,
    eraseShiftSExprs,
    eraseSubstSExpr,
    eraseSubstSExprs,
    eraseApplyFields,
    eraseSValue,
    eraseSStep,
    eraseSSteps,
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.EraseThm.Runtime (
    RTerm (..),
    shiftRTerm (..),
    shiftRTerms (..),
    substRTerm (..),
    substRTerms (..),
    substRVar (..),
 )
import DHCore.Dep.EraseThm.RuntimeLemmas (
    shiftInstRTerm,
    shiftShiftRTerm,
    shiftSubstRTerm,
    substShiftRTerm,
    substSubstRTerm,
 )
import DHCore.Dep.EraseThm.Step (RStep (..), RStepsTo, RValue (..), rApplyOrd (..))
import DHCore.Dep.Prim (PrimLit)
import DHCore.Dep.Sig (Is (..), Lookup (..))
import DHCore.Dep.Sized.Algebra (
    ExtSizeExpr (..),
    SizeConstraint (..),
    SizeCtx,
    SizeExpr (..),
    SizeLe (..),
    SizeLt (..),
    shiftExtSize (..),
    shiftSizeCtx (..),
 )
import DHCore.Dep.Sized.Variance (
    SConSpec (..),
    SDecl (..),
    SDeclKind (..),
    SLevel (..),
    SSig,
    STy (..),
    SizeSub (..),
    WfSTy (..),
    WfSTys (..),
    instConFields (..),
    lenSTys (..),
    shiftSTySize (..),
    shiftSTysSize (..),
    shiftSTysType (..),
    substSTySize (..),
    substSTyType (..),
 )
import DHCore.Dep.StrictFields (ErasedSlot (..), FieldsReady (..), LazySlot (..))
import DHCore.Dep.Syntax (SlotTag (..))
import DHCore.Type (maybeSucc (..), shiftVar (..), thick (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Curry-style size erasure and SEFixSize simulation]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Following Abel, Vezzosi, and Winterhalter (PACMPL 1(ICFP):33, 2017) and
Abel & Pientka (JFP 2016), sizes and size-order constraints are
computationally irrelevant. Accordingly, 'SExpr' omits size and type payloads
from term syntax while keeping explicit 0-bit suspension markers ('SESLam',
'SELtLam', 'SELeLam', 'SEDelay', 'SETLam') so that vacuous branches such as
@(j <# Size0) => SEAbsurdSize@ stay suspended as values (matching
"DHCore.Dep.EraseThm.Step").

Erasure 'eraseSExpr' maps every 'SExpr' directly into
"DHCore.Dep.EraseThm.Runtime.RTerm":

  * 'SECoerceSize' erases identically to its operand (0 runtime steps),
    confirming zero-cost directional size subtyping.
  * 'SECloseCo' erases to 'RUnbox' (0 runtime steps to 'SESApp'), closing
    a size-polymorphic coinductive value at @EInfty@ with zero runtime work.
  * 'SEFixSize' erases to an 'RFix' thunk wrapping the recursive handle in
    @RBox (RCoLam (RUnbox ...))@ so 'SSFixSize' simulates in one 'RSFix' step.
  * 'SECon' and 'SECase' reuse 'rApplyOrd' with @TagTy : TagCo : tmTags es@
    for existential inductive constructors, simulating 'SSCaseBeta' in one
    'RSCase' step.
-}

--------------------------------------------------------------------------------
-- Sized expression syntax and term substitution
--------------------------------------------------------------------------------

-- | Expressions of the standalone Slice 10a-2 AVW17 sized calculus.
data SExpr
    = SEVar Nat
    | SEUnit
    | SEBool Bool
    | SEIf SExpr SExpr SExpr
    | SEZero
    | SESucc SExpr
    | SENatCase SExpr SExpr SExpr
    | SEPair SExpr SExpr
    | SEFst SExpr
    | SESnd SExpr
    | SELam SExpr
    | SEApp SExpr SExpr
    | SELet SExpr SExpr
    | SESLam SExpr
    | SESApp SExpr
    | SELtLam SExpr
    | SELtApp SExpr
    | SELeLam SExpr
    | SELeApp SExpr
    | SEDelay SExpr
    | SEForce SExpr
    | SENil
    | SECons SExpr SExpr
    | SEListCase SExpr SExpr SExpr
    | SECon Nat Nat Bool (List SExpr)
    | SECase SExpr (List SExpr)
    | SECoerceSize SExpr
    | SECloseCo SExpr
    | SEAbsurdSize
    | SEFixSize SExpr
    | SETLam SExpr
    | SETApp SExpr
    deriving (Eq, Show)

-- | Shift free term variables at or above cutoff @c@ by one.
shiftSExpr :: Nat -> SExpr -> SExpr
shiftSExpr c (SEVar x) = SEVar (shiftVar c x)
shiftSExpr _ SEUnit = SEUnit
shiftSExpr _ (SEBool b) = SEBool b
shiftSExpr c (SEIf e t f) = SEIf (shiftSExpr c e) (shiftSExpr c t) (shiftSExpr c f)
shiftSExpr _ SEZero = SEZero
shiftSExpr c (SESucc e) = SESucc (shiftSExpr c e)
shiftSExpr c (SENatCase e z s) = SENatCase (shiftSExpr c e) (shiftSExpr c z) (shiftSExpr c s)
shiftSExpr c (SEPair a b) = SEPair (shiftSExpr c a) (shiftSExpr c b)
shiftSExpr c (SEFst p) = SEFst (shiftSExpr c p)
shiftSExpr c (SESnd p) = SESnd (shiftSExpr c p)
shiftSExpr c (SELam b) = SELam (shiftSExpr (Succ c) b)
shiftSExpr c (SEApp f e) = SEApp (shiftSExpr c f) (shiftSExpr c e)
shiftSExpr c (SELet e b) = SELet (shiftSExpr c e) (shiftSExpr (Succ c) b)
shiftSExpr c (SESLam b) = SESLam (shiftSExpr c b)
shiftSExpr c (SESApp e) = SESApp (shiftSExpr c e)
shiftSExpr c (SELtLam b) = SELtLam (shiftSExpr c b)
shiftSExpr c (SELtApp e) = SELtApp (shiftSExpr c e)
shiftSExpr c (SELeLam b) = SELeLam (shiftSExpr c b)
shiftSExpr c (SELeApp e) = SELeApp (shiftSExpr c e)
shiftSExpr c (SEDelay b) = SEDelay (shiftSExpr c b)
shiftSExpr c (SEForce e) = SEForce (shiftSExpr c e)
shiftSExpr _ SENil = SENil
shiftSExpr c (SECons x xs) = SECons (shiftSExpr c x) (shiftSExpr c xs)
shiftSExpr c (SEListCase e n cs) = SEListCase (shiftSExpr c e) (shiftSExpr c n) (shiftSExpr c cs)
shiftSExpr c (SECon d i hasEx es) = SECon d i hasEx (shiftSExprs c es)
shiftSExpr c (SECase e alts) = SECase (shiftSExpr c e) (shiftSExprs c alts)
shiftSExpr c (SECoerceSize e) = SECoerceSize (shiftSExpr c e)
shiftSExpr c (SECloseCo e) = SECloseCo (shiftSExpr c e)
shiftSExpr _ SEAbsurdSize = SEAbsurdSize
shiftSExpr c (SEFixSize body) = SEFixSize (shiftSExpr (Succ c) body)
shiftSExpr c (SETLam b) = SETLam (shiftSExpr c b)
shiftSExpr c (SETApp e) = SETApp (shiftSExpr c e)

-- | Shift free term variables across a list of expressions.
shiftSExprs :: Nat -> List SExpr -> List SExpr
shiftSExprs _ [] = []
shiftSExprs c (e : es) = shiftSExpr c e : shiftSExprs c es

-- | Direct variable substitution helper for 'substSExpr'.
substSExprVar :: SExpr -> Maybe Nat -> SExpr
substSExprVar s Nothing = s
substSExprVar _ (Just y) = SEVar y

-- | Substitute term @s@ for de Bruijn term variable @c@ in an expression.
substSExpr :: Nat -> SExpr -> SExpr -> SExpr
substSExpr c s (SEVar x) = substSExprVar s (thick c x)
substSExpr _ _ SEUnit = SEUnit
substSExpr _ _ (SEBool b) = SEBool b
substSExpr c s (SEIf e t f) = SEIf (substSExpr c s e) (substSExpr c s t) (substSExpr c s f)
substSExpr _ _ SEZero = SEZero
substSExpr c s (SESucc e) = SESucc (substSExpr c s e)
substSExpr c s (SENatCase e z sn) = SENatCase (substSExpr c s e) (substSExpr c s z) (substSExpr c s sn)
substSExpr c s (SEPair a b) = SEPair (substSExpr c s a) (substSExpr c s b)
substSExpr c s (SEFst p) = SEFst (substSExpr c s p)
substSExpr c s (SESnd p) = SESnd (substSExpr c s p)
substSExpr c s (SELam b) = SELam (substSExpr (Succ c) (shiftSExpr Zero s) b)
substSExpr c s (SEApp f e) = SEApp (substSExpr c s f) (substSExpr c s e)
substSExpr c s (SELet e b) = SELet (substSExpr c s e) (substSExpr (Succ c) (shiftSExpr Zero s) b)
substSExpr c s (SESLam b) = SESLam (substSExpr c s b)
substSExpr c s (SESApp e) = SESApp (substSExpr c s e)
substSExpr c s (SELtLam b) = SELtLam (substSExpr c s b)
substSExpr c s (SELtApp e) = SELtApp (substSExpr c s e)
substSExpr c s (SELeLam b) = SELeLam (substSExpr c s b)
substSExpr c s (SELeApp e) = SELeApp (substSExpr c s e)
substSExpr c s (SEDelay b) = SEDelay (substSExpr c s b)
substSExpr c s (SEForce e) = SEForce (substSExpr c s e)
substSExpr _ _ SENil = SENil
substSExpr c s (SECons x xs) = SECons (substSExpr c s x) (substSExpr c s xs)
substSExpr c s (SEListCase e n cs) = SEListCase (substSExpr c s e) (substSExpr c s n) (substSExpr c s cs)
substSExpr c s (SECon d i hasEx es) = SECon d i hasEx (substSExprs c s es)
substSExpr c s (SECase e alts) = SECase (substSExpr c s e) (substSExprs c s alts)
substSExpr c s (SECoerceSize e) = SECoerceSize (substSExpr c s e)
substSExpr c s (SECloseCo e) = SECloseCo (substSExpr c s e)
substSExpr _ _ SEAbsurdSize = SEAbsurdSize
substSExpr c s (SEFixSize body) = SEFixSize (substSExpr (Succ c) (shiftSExpr Zero s) body)
substSExpr c s (SETLam b) = SETLam (substSExpr c s b)
substSExpr c s (SETApp e) = SETApp (substSExpr c s e)

-- | Substitute term @s@ across a list of expressions.
substSExprs :: Nat -> SExpr -> List SExpr -> List SExpr
substSExprs _ _ [] = []
substSExprs c s (e : es) = substSExpr c s e : substSExprs c s es

-- | Apply a case alternative expression to a list of field expressions.
sApplyFields :: SExpr -> List SExpr -> SExpr
sApplyFields alt [] = alt
sApplyFields alt (e : es) = sApplyFields (SEApp alt e) es

-- | Apply a constructor case alternative, discharging the existential size and @<#@ when @hasEx = True@.
sApplyConAlt :: Bool -> SExpr -> List SExpr -> SExpr
sApplyConAlt False alt es = sApplyFields alt es
sApplyConAlt True alt es = sApplyFields (SELtApp (SESApp alt)) es

-- | Build a nested function type @t1 -> ... -> tn -> r@.
sFunTys :: List STy -> STy -> STy
sFunTys [] r = r
sFunTys (t : ts) r = STArr t (sFunTys ts r)

-- | Type of the recursive handle @f@ inside @SEFixSize body :: STAllSize bodyTy@.
fixHandleTy :: STy -> STy
fixHandleTy bodyTy =
    STAllSize (STLtArr (SVar Zero) (EFin (SVar (Succ Zero))) (shiftSTySize (Succ Zero) bodyTy))

-- | Expected type of a case alternative split by existential flag (no nested pattern).
conAltTyFields :: List STy -> ExtSizeExpr -> Bool -> List STy -> STy -> STy
conAltTyFields args s False fs r = sFunTys (instConFields False args s Size0 fs) r
conAltTyFields args s True fs r =
    STAllSize
        ( STLtArr
            (SVar Zero)
            (shiftExtSize Zero s)
            (sFunTys (instConFields True (shiftSTysSize Zero args) (shiftExtSize Zero s) (SVar Zero) fs) (shiftSTySize Zero r))
        )

-- | Expected type of a case alternative for constructor @con@ with result @r@.
conAltTy :: List STy -> ExtSizeExpr -> SConSpec -> STy -> STy
conAltTy args s (MkSCon hasEx fs) r = conAltTyFields args s hasEx fs r

--------------------------------------------------------------------------------
-- Stratified typing judgment ('SHasType')
--------------------------------------------------------------------------------

-- | Term-variable typing context.
type STyCtx = List STy

-- | Existential size witness required by 'STyConMu' when @hasEx = True@.
type ConSizeGuard :: Bool -> SizeCtx -> SizeExpr -> ExtSizeExpr -> Type
data ConSizeGuard hasEx sctx j s where
    CSGNoEx :: ConSizeGuard False sctx Size0 s
    CSGEx :: SizeLt sctx j s -> ConSizeGuard True sctx j s

{- | Stratified typing judgment @sig; sctx; tvCount; g |-_lvl e : a@ for the
standalone Slice 10a-2 AVW17 sized calculus.
-}
type SHasType :: SSig -> SizeCtx -> Nat -> STyCtx -> SLevel -> SExpr -> STy -> Type
data SHasType sig sctx tvCount g lvl e a where
    STyVar ::
        Lookup g x a ->
        WfSTy sig tvCount lvl a ->
        SHasType sig sctx tvCount g lvl (SEVar x) a
    STySubLevel ::
        SHasType sig sctx tvCount g SL0 e a ->
        SHasType sig sctx tvCount g SL1 e a
    STyUnit :: SHasType sig sctx tvCount g SL0 SEUnit STUnit
    STyBool :: SHasType sig sctx tvCount g SL0 (SEBool b) STBool
    STyIf ::
        SHasType sig sctx tvCount g SL0 scrut STBool ->
        SHasType sig sctx tvCount g lvl eT r ->
        SHasType sig sctx tvCount g lvl eF r ->
        SHasType sig sctx tvCount g lvl (SEIf scrut eT eF) r
    STyZero :: SHasType sig sctx tvCount g SL0 SEZero STNat
    STySucc ::
        SHasType sig sctx tvCount g SL0 e STNat ->
        SHasType sig sctx tvCount g SL0 (SESucc e) STNat
    STyNatCase ::
        SHasType sig sctx tvCount g SL0 scrut STNat ->
        SHasType sig sctx tvCount g lvl eZ r ->
        SHasType sig sctx tvCount g lvl eS (STArr STNat r) ->
        SHasType sig sctx tvCount g lvl (SENatCase scrut eZ eS) r
    STyPair ::
        SHasType sig sctx tvCount g SL0 a ta ->
        SHasType sig sctx tvCount g SL0 b tb ->
        SHasType sig sctx tvCount g SL0 (SEPair a b) (STProd ta tb)
    STyFst ::
        forall sig sctx tvCount g ta p.
        foreach (tb :: STy) ->
        SHasType sig sctx tvCount g SL0 p (STProd ta tb) ->
        SHasType sig sctx tvCount g SL0 (SEFst p) ta
    STySnd ::
        forall sig sctx tvCount g tb p.
        foreach (ta :: STy) ->
        SHasType sig sctx tvCount g SL0 p (STProd ta tb) ->
        SHasType sig sctx tvCount g SL0 (SESnd p) tb
    STyLam ::
        WfSTy sig tvCount SL0 a ->
        SHasType sig sctx tvCount (a : g) lvl body b ->
        SHasType sig sctx tvCount g lvl (SELam body) (STArr a b)
    STyApp ::
        forall sig sctx tvCount g lvl b f x.
        foreach (a :: STy) ->
        SHasType sig sctx tvCount g lvl f (STArr a b) ->
        SHasType sig sctx tvCount g SL0 x a ->
        SHasType sig sctx tvCount g lvl (SEApp f x) b
    STyLet ::
        forall sig sctx tvCount g lvl2 r e b.
        foreach (lvl1 :: SLevel) (a :: STy) ->
        SHasType sig sctx tvCount g lvl1 e a ->
        SHasType sig sctx tvCount (a : g) lvl2 b r ->
        SHasType sig sctx tvCount g lvl2 (SELet e b) r
    STySLam ::
        SHasType sig (shiftSizeCtx Zero sctx) tvCount (shiftSTysSize Zero g) lvl body b ->
        SHasType sig sctx tvCount g lvl (SESLam body) (STAllSize b)
    STySApp ::
        forall sig sctx tvCount g lvl f.
        foreach (b :: STy) (r :: SizeExpr) ->
        SHasType sig sctx tvCount g lvl f (STAllSize b) ->
        SHasType sig sctx tvCount g lvl (SESApp f) (substSTySize Zero r b)
    STyLtLam ::
        SHasType sig (CstLt i s : sctx) tvCount g lvl body b ->
        SHasType sig sctx tvCount g lvl (SELtLam body) (STLtArr i s b)
    STyLtApp ::
        forall sig sctx tvCount g lvl b f.
        foreach (i :: SizeExpr) (s :: ExtSizeExpr) ->
        SizeLt sctx i s ->
        SHasType sig sctx tvCount g lvl f (STLtArr i s b) ->
        SHasType sig sctx tvCount g lvl (SELtApp f) b
    STyLeLam ::
        SHasType sig (CstLe s1 s2 : sctx) tvCount g lvl body b ->
        SHasType sig sctx tvCount g lvl (SELeLam body) (STLeArr s1 s2 b)
    STyLeApp ::
        forall sig sctx tvCount g lvl b f.
        foreach (s1 :: ExtSizeExpr) (s2 :: ExtSizeExpr) ->
        SizeLe sctx s1 s2 ->
        SHasType sig sctx tvCount g lvl f (STLeArr s1 s2 b) ->
        SHasType sig sctx tvCount g lvl (SELeApp f) b
    STyDelay ::
        SHasType
            sig
            (CstLt (SVar Zero) (shiftExtSize Zero s) : shiftSizeCtx Zero sctx)
            tvCount
            (shiftSTysSize Zero g)
            SL0
            body
            b ->
        SHasType sig sctx tvCount g SL0 (SEDelay body) (STDelayed s b)
    STyForce ::
        forall sig sctx tvCount g e.
        foreach (s :: ExtSizeExpr) (b :: STy) (j :: SizeExpr) ->
        SizeLt sctx j s ->
        SHasType sig sctx tvCount g SL0 e (STDelayed s b) ->
        SHasType sig sctx tvCount g SL0 (SEForce e) (substSTySize Zero j b)
    STyNil ::
        WfSTy sig tvCount SL0 a ->
        SHasType sig sctx tvCount g SL0 SENil (STList s a)
    STyCons ::
        forall sig sctx tvCount g s x a xs.
        foreach (j :: SizeExpr) ->
        SizeLt sctx j s ->
        SHasType sig sctx tvCount g SL0 x a ->
        SHasType sig sctx tvCount g SL0 xs (STList (EFin j) a) ->
        SHasType sig sctx tvCount g SL0 (SECons x xs) (STList s a)
    STyListCase ::
        forall sig sctx tvCount g lvl r scrut eNil eCons.
        foreach (s :: ExtSizeExpr) (a :: STy) ->
        SHasType sig sctx tvCount g SL0 scrut (STList s a) ->
        SHasType sig sctx tvCount g lvl eNil r ->
        SHasType
            sig
            sctx
            tvCount
            g
            lvl
            eCons
            ( STAllSize
                ( STLtArr
                    (SVar Zero)
                    (shiftExtSize Zero s)
                    (STArr (shiftSTySize Zero a) (STArr (STList (EFin (SVar Zero)) (shiftSTySize Zero a)) (shiftSTySize Zero r)))
                )
            ) ->
        SHasType sig sctx tvCount g lvl (SEListCase scrut eNil eCons) r
    STyConMu ::
        forall sig sctx tvCount g d arity cons c hasEx fs args s es.
        Lookup sig d (MkSDecl InductiveDecl arity cons) ->
        Lookup cons c (MkSCon hasEx fs) ->
        lenSTys args :~: arity ->
        WfSTys sig tvCount args ->
        foreach (j :: SizeExpr) ->
        ConSizeGuard hasEx sctx j s ->
        SHasTypes sig sctx tvCount g es (instConFields hasEx args s j fs) ->
        SHasType sig sctx tvCount g SL0 (SECon d c hasEx es) (STMu d s args)
    STyCaseMu ::
        forall sig sctx tvCount g lvl r scrut alts arity cons.
        foreach (d :: Nat) (s :: ExtSizeExpr) (args :: List STy) ->
        Lookup sig d (MkSDecl InductiveDecl arity cons) ->
        lenSTys args :~: arity ->
        WfSTys sig tvCount args ->
        WfSTy sig tvCount lvl r ->
        SHasType sig sctx tvCount g SL0 scrut (STMu d s args) ->
        SAltsOk sig sctx tvCount g lvl args s cons alts r ->
        SHasType sig sctx tvCount g lvl (SECase scrut alts) r
    STyConNu ::
        Lookup sig d (MkSDecl CoinductiveDecl arity cons) ->
        Lookup cons c (MkSCon False fs) ->
        lenSTys args :~: arity ->
        WfSTys sig tvCount args ->
        SHasTypes sig sctx tvCount g es (instConFields False args s Size0 fs) ->
        SHasType sig sctx tvCount g SL0 (SECon d c False es) (STNu d s args)
    STyCaseNu ::
        forall sig sctx tvCount g lvl r scrut alts arity cons.
        foreach (d :: Nat) (s :: ExtSizeExpr) (args :: List STy) ->
        Lookup sig d (MkSDecl CoinductiveDecl arity cons) ->
        lenSTys args :~: arity ->
        WfSTys sig tvCount args ->
        WfSTy sig tvCount lvl r ->
        SHasType sig sctx tvCount g SL0 scrut (STNu d s args) ->
        SAltsOk sig sctx tvCount g lvl args s cons alts r ->
        SHasType sig sctx tvCount g lvl (SECase scrut alts) r
    STyCoerceSize ::
        forall sig sctx tvCount g lvl b e.
        foreach (a :: STy) ->
        SizeSub sig sctx tvCount lvl a b ->
        WfSTy sig tvCount lvl b ->
        SHasType sig sctx tvCount g lvl e a ->
        SHasType sig sctx tvCount g lvl (SECoerceSize e) b
    STyCloseCo ::
        Lookup sig d (MkSDecl CoinductiveDecl arity cons) ->
        lenSTys args :~: arity ->
        WfSTys sig tvCount args ->
        SHasType sig sctx tvCount g SL0 e (STAllSize (STNu d (EFin (SVar Zero)) (shiftSTysSize Zero args))) ->
        SHasType sig sctx tvCount g SL0 (SECloseCo e) (STNu d EInfty args)
    STyAbsurdSize ::
        forall sig sctx tvCount g lvl a.
        foreach (j :: SizeExpr) ->
        SizeLt sctx j (EFin Size0) ->
        WfSTy sig tvCount lvl a ->
        SHasType sig sctx tvCount g lvl SEAbsurdSize a
    STyFixSize ::
        WfSTy sig tvCount SL0 bodyTy ->
        SHasType
            sig
            (shiftSizeCtx Zero sctx)
            tvCount
            (fixHandleTy bodyTy : shiftSTysSize Zero g)
            SL0
            body
            bodyTy ->
        SHasType sig sctx tvCount g SL0 (SEFixSize body) (STAllSize bodyTy)
    STyTLam ::
        SHasType sig sctx (Succ tvCount) (shiftSTysType Zero g) SL1 body b ->
        SHasType sig sctx tvCount g SL1 (SETLam body) (STAllType b)
    STyTApp ::
        forall sig sctx tvCount g f.
        foreach (b :: STy) (u :: STy) ->
        WfSTy sig tvCount SL0 u ->
        SHasType sig sctx tvCount g SL1 f (STAllType b) ->
        SHasType sig sctx tvCount g SL1 (SETApp f) (substSTyType Zero u b)

-- | Pointwise 'SL0' typing of constructor field expressions.
type SHasTypes :: SSig -> SizeCtx -> Nat -> STyCtx -> List SExpr -> List STy -> Type
data SHasTypes sig sctx tvCount g es ts where
    STysNil :: SHasTypes sig sctx tvCount g [] []
    STysCons ::
        SHasType sig sctx tvCount g SL0 e t ->
        SHasTypes sig sctx tvCount g es ts ->
        SHasTypes sig sctx tvCount g (e : es) (t : ts)

-- | Well-typed case alternatives matching every constructor in @cons@.
type SAltsOk :: SSig -> SizeCtx -> Nat -> STyCtx -> SLevel -> List STy -> ExtSizeExpr -> List SConSpec -> List SExpr -> STy -> Type
data SAltsOk sig sctx tvCount g lvl args s cons alts r where
    SAltsNil :: SAltsOk sig sctx tvCount g lvl args s [] [] r
    SAltsCons ::
        SHasType sig sctx tvCount g lvl alt (conAltTy args s con r) ->
        SAltsOk sig sctx tvCount g lvl args s cs alts r ->
        SAltsOk sig sctx tvCount g lvl args s (con : cs) (alt : alts) r

-- | Result of looking up constructor @c@ inside 'SAltsOk'.
data AltLookup (sig :: SSig) (sctx :: SizeCtx) (tvCount :: Nat) (g :: STyCtx) (lvl :: SLevel) (args :: List STy) (s :: ExtSizeExpr) (con :: SConSpec) (alts :: List SExpr) (c :: Nat) (r :: STy) where
    MkAltLookup ::
        forall sig sctx tvCount g lvl args s con alts c r.
        foreach (alt :: SExpr) ->
        Lookup alts c alt ->
        SHasType sig sctx tvCount g lvl alt (conAltTy args s con r) ->
        AltLookup sig sctx tvCount g lvl args s con alts c r

-- | Extract the matching alternative expression and typing derivation from 'SAltsOk'.
lookupSAltsOk ::
    foreach (alts :: List SExpr) ->
    Lookup cons c con ->
    SAltsOk sig sctx tvCount g lvl args s cons alts r ->
    AltLookup sig sctx tvCount g lvl args s con alts c r
lookupSAltsOk (alt : _) LHere (SAltsCons da _) = MkAltLookup alt LHere da
lookupSAltsOk (_ : alts) (LThere l) (SAltsCons _ rest) = case lookupSAltsOk alts l rest of
    MkAltLookup alt la da -> MkAltLookup alt (LThere la) da

--------------------------------------------------------------------------------
-- Call-by-name operational semantics and determinism
--------------------------------------------------------------------------------

-- | Weak-head values of the standalone sized calculus.
type SValue :: SExpr -> Type
data SValue e where
    SVUnit :: SValue SEUnit
    SVBool :: SValue (SEBool b)
    SVZero :: SValue SEZero
    SVSucc :: SValue (SESucc e)
    SVPair :: SValue (SEPair a b)
    SVLam :: SValue (SELam b)
    SVSLam :: SValue (SESLam b)
    SVLtLam :: SValue (SELtLam b)
    SVLeLam :: SValue (SELeLam b)
    SVDelay :: SValue (SEDelay b)
    SVNil :: SValue SENil
    SVCons :: SValue (SECons x xs)
    SVCon :: SValue (SECon d c hasEx es)
    SVTLam :: SValue (SETLam b)

-- | Single-step call-by-name reduction on 'SExpr'.
type SStep :: SExpr -> SExpr -> Type
data SStep e e' where
    SSIfScrut :: SStep e e' -> SStep (SEIf e t f) (SEIf e' t f)
    SSIfTrue :: SStep (SEIf (SEBool True) t f) t
    SSIfFalse :: SStep (SEIf (SEBool False) t f) f
    SSNatCaseScrut :: SStep e e' -> SStep (SENatCase e z s) (SENatCase e' z s)
    SSNatCaseZero :: SStep (SENatCase SEZero z s) z
    SSNatCaseSucc :: SStep (SENatCase (SESucc n) z s) (SEApp s n)
    SSFstScrut :: SStep p p' -> SStep (SEFst p) (SEFst p')
    SSFstBeta :: SStep (SEFst (SEPair a b)) a
    SSSndScrut :: SStep p p' -> SStep (SESnd p) (SESnd p')
    SSSndBeta :: SStep (SESnd (SEPair a b)) b
    SSAppL :: SStep f f' -> SStep (SEApp f e) (SEApp f' e)
    SSAppBeta :: SStep (SEApp (SELam b) e) (substSExpr Zero e b)
    SSLetBeta :: SStep (SELet e b) (substSExpr Zero e b)
    SSSAppCong :: SStep f f' -> SStep (SESApp f) (SESApp f')
    SSSLamBeta :: SStep (SESApp (SESLam b)) b
    SSLtAppCong :: SStep f f' -> SStep (SELtApp f) (SELtApp f')
    SSLtBeta :: SStep (SELtApp (SELtLam b)) b
    SSLeAppCong :: SStep f f' -> SStep (SELeApp f) (SELeApp f')
    SSLeBeta :: SStep (SELeApp (SELeLam b)) b
    SSForceCong :: SStep e e' -> SStep (SEForce e) (SEForce e')
    SSForceBeta :: SStep (SEForce (SEDelay b)) b
    SSListCaseScrut :: SStep e e' -> SStep (SEListCase e n cs) (SEListCase e' n cs)
    SSListCaseNil :: SStep (SEListCase SENil n cs) n
    SSListCaseCons :: SStep (SEListCase (SECons x xs) n cs) (SEApp (SEApp (SELtApp (SESApp cs)) x) xs)
    SSCaseScrut :: SStep e e' -> SStep (SECase e alts) (SECase e' alts)
    SSCaseBeta ::
        Lookup alts c alt ->
        SStep (SECase (SECon d c hasEx es) alts) (sApplyConAlt hasEx alt es)
    SSCoerceSize :: SStep (SECoerceSize e) e
    SSCloseCo :: SStep (SECloseCo e) (SESApp e)
    SSFixSize ::
        SStep
            (SEFixSize body)
            (SESLam (substSExpr Zero (SESLam (SELtLam (SESApp (SEFixSize body)))) body))
    SSTAppCong :: SStep f f' -> SStep (SETApp f) (SETApp f')
    SSTLamBeta :: SStep (SETApp (SETLam b)) b

-- | Reflexive-transitive closure of 'SStep'.
type SStepsTo = Star SStep

-- | Concatenate two multi-step 'SStep' reductions.
sStepsTrans :: SStepsTo a b -> SStepsTo b c -> SStepsTo a c
sStepsTrans StarRefl q = q
sStepsTrans (StarStep s p) q = StarStep s (sStepsTrans p q)

-- | Lift a single 'SStep' to 'SStepsTo'.
sStepsSingle :: SStep a b -> SStepsTo a b
sStepsSingle s = StarStep s StarRefl

-- | No 'SValue' can take an 'SStep'.
sValueNoStep :: SValue v -> SStep v e' -> a
sValueNoStep SVUnit s = case s of {}
sValueNoStep SVBool s = case s of {}
sValueNoStep SVZero s = case s of {}
sValueNoStep SVSucc s = case s of {}
sValueNoStep SVPair s = case s of {}
sValueNoStep SVLam s = case s of {}
sValueNoStep SVSLam s = case s of {}
sValueNoStep SVLtLam s = case s of {}
sValueNoStep SVLeLam s = case s of {}
sValueNoStep SVDelay s = case s of {}
sValueNoStep SVNil s = case s of {}
sValueNoStep SVCons s = case s of {}
sValueNoStep SVCon s = case s of {}
sValueNoStep SVTLam s = case s of {}

-- | Lookup uniqueness on lists.
lookupEq :: Lookup xs i a -> Lookup xs i b -> a :~: b
lookupEq LHere LHere = Refl
lookupEq (LThere l1) (LThere l2) = lookupEq l1 l2

-- | Single-step determinism of 'SStep'.
sStepUnique :: SStep e e1 -> SStep e e2 -> e1 :~: e2
sStepUnique (SSIfScrut s1) (SSIfScrut s2) = case sStepUnique s1 s2 of Refl -> Refl
sStepUnique (SSIfScrut s) SSIfTrue = sValueNoStep SVBool s
sStepUnique (SSIfScrut s) SSIfFalse = sValueNoStep SVBool s
sStepUnique SSIfTrue (SSIfScrut s) = sValueNoStep SVBool s
sStepUnique SSIfTrue SSIfTrue = Refl
sStepUnique SSIfFalse (SSIfScrut s) = sValueNoStep SVBool s
sStepUnique SSIfFalse SSIfFalse = Refl
sStepUnique (SSNatCaseScrut s1) (SSNatCaseScrut s2) = case sStepUnique s1 s2 of Refl -> Refl
sStepUnique (SSNatCaseScrut s) SSNatCaseZero = sValueNoStep SVZero s
sStepUnique (SSNatCaseScrut s) SSNatCaseSucc = sValueNoStep SVSucc s
sStepUnique SSNatCaseZero (SSNatCaseScrut s) = sValueNoStep SVZero s
sStepUnique SSNatCaseZero SSNatCaseZero = Refl
sStepUnique SSNatCaseSucc (SSNatCaseScrut s) = sValueNoStep SVSucc s
sStepUnique SSNatCaseSucc SSNatCaseSucc = Refl
sStepUnique (SSFstScrut s1) (SSFstScrut s2) = case sStepUnique s1 s2 of Refl -> Refl
sStepUnique (SSFstScrut s) SSFstBeta = sValueNoStep SVPair s
sStepUnique SSFstBeta (SSFstScrut s) = sValueNoStep SVPair s
sStepUnique SSFstBeta SSFstBeta = Refl
sStepUnique (SSSndScrut s1) (SSSndScrut s2) = case sStepUnique s1 s2 of Refl -> Refl
sStepUnique (SSSndScrut s) SSSndBeta = sValueNoStep SVPair s
sStepUnique SSSndBeta (SSSndScrut s) = sValueNoStep SVPair s
sStepUnique SSSndBeta SSSndBeta = Refl
sStepUnique (SSAppL s1) (SSAppL s2) = case sStepUnique s1 s2 of Refl -> Refl
sStepUnique (SSAppL s) SSAppBeta = sValueNoStep SVLam s
sStepUnique SSAppBeta (SSAppL s) = sValueNoStep SVLam s
sStepUnique SSAppBeta SSAppBeta = Refl
sStepUnique SSLetBeta SSLetBeta = Refl
sStepUnique (SSSAppCong s1) (SSSAppCong s2) = case sStepUnique s1 s2 of Refl -> Refl
sStepUnique (SSSAppCong s) SSSLamBeta = sValueNoStep SVSLam s
sStepUnique SSSLamBeta (SSSAppCong s) = sValueNoStep SVSLam s
sStepUnique SSSLamBeta SSSLamBeta = Refl
sStepUnique (SSLtAppCong s1) (SSLtAppCong s2) = case sStepUnique s1 s2 of Refl -> Refl
sStepUnique (SSLtAppCong s) SSLtBeta = sValueNoStep SVLtLam s
sStepUnique SSLtBeta (SSLtAppCong s) = sValueNoStep SVLtLam s
sStepUnique SSLtBeta SSLtBeta = Refl
sStepUnique (SSLeAppCong s1) (SSLeAppCong s2) = case sStepUnique s1 s2 of Refl -> Refl
sStepUnique (SSLeAppCong s) SSLeBeta = sValueNoStep SVLeLam s
sStepUnique SSLeBeta (SSLeAppCong s) = sValueNoStep SVLeLam s
sStepUnique SSLeBeta SSLeBeta = Refl
sStepUnique (SSForceCong s1) (SSForceCong s2) = case sStepUnique s1 s2 of Refl -> Refl
sStepUnique (SSForceCong s) SSForceBeta = sValueNoStep SVDelay s
sStepUnique SSForceBeta (SSForceCong s) = sValueNoStep SVDelay s
sStepUnique SSForceBeta SSForceBeta = Refl
sStepUnique (SSListCaseScrut s1) (SSListCaseScrut s2) = case sStepUnique s1 s2 of Refl -> Refl
sStepUnique (SSListCaseScrut s) SSListCaseNil = sValueNoStep SVNil s
sStepUnique (SSListCaseScrut s) SSListCaseCons = sValueNoStep SVCons s
sStepUnique SSListCaseNil (SSListCaseScrut s) = sValueNoStep SVNil s
sStepUnique SSListCaseNil SSListCaseNil = Refl
sStepUnique SSListCaseCons (SSListCaseScrut s) = sValueNoStep SVCons s
sStepUnique SSListCaseCons SSListCaseCons = Refl
sStepUnique (SSCaseScrut s1) (SSCaseScrut s2) = case sStepUnique s1 s2 of Refl -> Refl
sStepUnique (SSCaseScrut s) (SSCaseBeta _) = sValueNoStep SVCon s
sStepUnique (SSCaseBeta _) (SSCaseScrut s) = sValueNoStep SVCon s
sStepUnique (SSCaseBeta l1) (SSCaseBeta l2) = case lookupEq l1 l2 of Refl -> Refl
sStepUnique SSCoerceSize SSCoerceSize = Refl
sStepUnique SSCloseCo SSCloseCo = Refl
sStepUnique SSFixSize SSFixSize = Refl
sStepUnique (SSTAppCong s1) (SSTAppCong s2) = case sStepUnique s1 s2 of Refl -> Refl
sStepUnique (SSTAppCong s) SSTLamBeta = sValueNoStep SVTLam s
sStepUnique SSTLamBeta (SSTAppCong s) = sValueNoStep SVTLam s
sStepUnique SSTLamBeta SSTLamBeta = Refl

-- | Multi-step value uniqueness for 'SStepsTo'.
sStepsUniqueValue :: SStepsTo e v1 -> SValue v1 -> SStepsTo e v2 -> SValue v2 -> v1 :~: v2
sStepsUniqueValue StarRefl _ StarRefl _ = Refl
sStepsUniqueValue StarRefl val1 (StarStep s2 _) _ = sValueNoStep val1 s2
sStepsUniqueValue (StarStep s1 _) _ StarRefl val2 = sValueNoStep val2 s1
sStepsUniqueValue (StarStep s1 rest1) val1 (StarStep s2 rest2) val2 =
    case sStepUnique s1 s2 of
        Refl -> sStepsUniqueValue rest1 val1 rest2 val2

--------------------------------------------------------------------------------
-- Exact erasure simulation to DHCore.Dep.EraseThm.Runtime.RTerm
--------------------------------------------------------------------------------

-- | Lazy term slot tags matching an expression list.
tmTags :: List SExpr -> List SlotTag
tmTags [] = []
tmTags (_ : es) = TagTm : tmTags es

-- | Runtime slot tags for a user constructor @SECon d c hasEx es@.
conTags :: Bool -> List SExpr -> List SlotTag
conTags False es = tmTags es
conTags True es = TagTy : TagCo : tmTags es

-- | Erase a boolean literal into an 'RTerm' constructor.
eraseBool :: Bool -> RTerm
eraseBool False = RCon (Succ Zero) Zero [] []
eraseBool True = RCon (Succ Zero) (Succ Zero) [] []

-- | Erase a sized expression into "DHCore.Dep.EraseThm.Runtime.RTerm".
eraseSExpr :: SExpr -> RTerm
eraseSExpr (SEVar x) = RVar x
eraseSExpr SEUnit = RCon Zero Zero [] []
eraseSExpr (SEBool b) = eraseBool b
eraseSExpr (SEIf e t f) = RCase (eraseSExpr e) (eraseSExpr f : eraseSExpr t : [])
eraseSExpr SEZero = RCon (Succ (Succ Zero)) Zero [] []
eraseSExpr (SESucc e) = RCon (Succ (Succ Zero)) (Succ Zero) (TagTm : []) (eraseSExpr e : [])
eraseSExpr (SENatCase e z s) = RCase (eraseSExpr e) (eraseSExpr z : eraseSExpr s : [])
eraseSExpr (SEPair a b) = RCon (Succ (Succ (Succ Zero))) Zero (TagTm : TagTm : []) (eraseSExpr a : eraseSExpr b : [])
eraseSExpr (SEFst p) = RCase (eraseSExpr p) (RLam (RLam (RVar (Succ Zero))) : [])
eraseSExpr (SESnd p) = RCase (eraseSExpr p) (RLam (RLam (RVar Zero)) : [])
eraseSExpr (SELam b) = RLam (eraseSExpr b)
eraseSExpr (SEApp f e) = RApp (eraseSExpr f) (eraseSExpr e)
eraseSExpr (SELet e b) = RLet (eraseSExpr e) (eraseSExpr b)
eraseSExpr (SESLam b) = RBox (shiftRTerm Zero (eraseSExpr b))
eraseSExpr (SESApp e) = RUnbox (eraseSExpr e)
eraseSExpr (SELtLam b) = RCoLam (shiftRTerm Zero (eraseSExpr b))
eraseSExpr (SELtApp e) = RCoApp (eraseSExpr e)
eraseSExpr (SELeLam b) = RCoLam (shiftRTerm Zero (eraseSExpr b))
eraseSExpr (SELeApp e) = RCoApp (eraseSExpr e)
eraseSExpr (SEDelay b) = RBox (shiftRTerm Zero (eraseSExpr b))
eraseSExpr (SEForce e) = RUnbox (eraseSExpr e)
eraseSExpr SENil = RCon (Succ (Succ (Succ (Succ Zero)))) Zero [] []
eraseSExpr (SECons x xs) =
    RCon (Succ (Succ (Succ (Succ Zero)))) (Succ Zero) (TagTy : TagCo : TagTm : TagTm : []) (eraseSExpr x : eraseSExpr xs : [])
eraseSExpr (SEListCase e n cs) = RCase (eraseSExpr e) (eraseSExpr n : eraseSExpr cs : [])
eraseSExpr (SECon d c hasEx es) =
    RCon (Succ (Succ (Succ (Succ (Succ d))))) c (conTags hasEx es) (eraseSExprs es)
eraseSExpr (SECase e alts) = RCase (eraseSExpr e) (eraseSExprs alts)
eraseSExpr (SECoerceSize e) = eraseSExpr e
eraseSExpr (SECloseCo e) = RUnbox (eraseSExpr e)
eraseSExpr SEAbsurdSize = RAbsurd
eraseSExpr (SEFixSize body) =
    RFix (RBox (shiftRTerm Zero (substRTerm Zero (RBox (RCoLam (RUnbox (RVar (Succ (Succ Zero)))))) (shiftRTerm (Succ Zero) (eraseSExpr body)))))
eraseSExpr (SETLam b) = RBox (shiftRTerm Zero (eraseSExpr b))
eraseSExpr (SETApp e) = RUnbox (eraseSExpr e)

-- | Erase a list of sized expressions.
eraseSExprs :: List SExpr -> List RTerm
eraseSExprs [] = []
eraseSExprs (e : es) = eraseSExpr e : eraseSExprs es

-- | Every lazy term slot in 'tmTags' is immediately 'FieldsReady'.
fieldsReadyTm :: foreach (es :: List SExpr) -> FieldsReady RLit (tmTags es) (eraseSExprs es)
fieldsReadyTm [] = ReadyEnd
fieldsReadyTm (_ : es) = ReadyLazy LazyTm (fieldsReadyTm es)

-- | Every user constructor is immediately 'FieldsReady'.
fieldsReadyCon ::
    foreach (hasEx :: Bool) (es :: List SExpr) ->
    FieldsReady RLit (conTags hasEx es) (eraseSExprs es)
fieldsReadyCon False es = fieldsReadyTm es
fieldsReadyCon True es = ReadyErased EraseTy (ReadyErased EraseCo (fieldsReadyTm es))

-- | Shifting preserves 'tmTags'.
tmTagsShift :: foreach (c :: Nat) (es :: List SExpr) -> tmTags (shiftSExprs c es) :~: tmTags es
tmTagsShift _ [] = Refl
tmTagsShift c (_ : es) = case tmTagsShift c es of Refl -> Refl

-- | Shifting preserves 'conTags'.
conTagsShift :: foreach (hasEx :: Bool) (c :: Nat) (es :: List SExpr) -> conTags hasEx (shiftSExprs c es) :~: conTags hasEx es
conTagsShift False c es = tmTagsShift c es
conTagsShift True c es = case tmTagsShift c es of Refl -> Refl

-- | Substitution preserves 'tmTags'.
tmTagsSubst :: foreach (c :: Nat) (s :: SExpr) (es :: List SExpr) -> tmTags (substSExprs c s es) :~: tmTags es
tmTagsSubst _ _ [] = Refl
tmTagsSubst c s (_ : es) = case tmTagsSubst c s es of Refl -> Refl

-- | Substitution preserves 'conTags'.
conTagsSubst :: foreach (hasEx :: Bool) (c :: Nat) (s :: SExpr) (es :: List SExpr) -> conTags hasEx (substSExprs c s es) :~: conTags hasEx es
conTagsSubst False c s es = tmTagsSubst c s es
conTagsSubst True c s es = case tmTagsSubst c s es of Refl -> Refl

-- | Erasure commutes with term shifting.
eraseShiftSExpr :: foreach (c :: Nat) (e :: SExpr) -> eraseSExpr (shiftSExpr c e) :~: shiftRTerm c (eraseSExpr e)
eraseShiftSExpr _ (SEVar _) = Refl
eraseShiftSExpr _ SEUnit = Refl
eraseShiftSExpr _ (SEBool False) = Refl
eraseShiftSExpr _ (SEBool True) = Refl
eraseShiftSExpr c (SEIf e t f) = case eraseShiftSExpr c e of
    Refl -> case eraseShiftSExpr c t of
        Refl -> case eraseShiftSExpr c f of Refl -> Refl
eraseShiftSExpr _ SEZero = Refl
eraseShiftSExpr c (SESucc e) = case eraseShiftSExpr c e of Refl -> Refl
eraseShiftSExpr c (SENatCase e z s) = case eraseShiftSExpr c e of
    Refl -> case eraseShiftSExpr c z of
        Refl -> case eraseShiftSExpr c s of Refl -> Refl
eraseShiftSExpr c (SEPair a b) = case eraseShiftSExpr c a of
    Refl -> case eraseShiftSExpr c b of Refl -> Refl
eraseShiftSExpr c (SEFst p) = case eraseShiftSExpr c p of Refl -> Refl
eraseShiftSExpr c (SESnd p) = case eraseShiftSExpr c p of Refl -> Refl
eraseShiftSExpr c (SELam b) = case eraseShiftSExpr (Succ c) b of Refl -> Refl
eraseShiftSExpr c (SEApp f e) = case eraseShiftSExpr c f of
    Refl -> case eraseShiftSExpr c e of Refl -> Refl
eraseShiftSExpr c (SELet e b) = case eraseShiftSExpr c e of
    Refl -> case eraseShiftSExpr (Succ c) b of Refl -> Refl
eraseShiftSExpr c (SESLam b) = case eraseShiftSExpr c b of
    Refl -> case shiftShiftRTerm @Zero @c LEZero (eraseSExpr b) of Refl -> Refl
eraseShiftSExpr c (SESApp e) = case eraseShiftSExpr c e of Refl -> Refl
eraseShiftSExpr c (SELtLam b) = case eraseShiftSExpr c b of
    Refl -> case shiftShiftRTerm @Zero @c LEZero (eraseSExpr b) of Refl -> Refl
eraseShiftSExpr c (SELtApp e) = case eraseShiftSExpr c e of Refl -> Refl
eraseShiftSExpr c (SELeLam b) = case eraseShiftSExpr c b of
    Refl -> case shiftShiftRTerm @Zero @c LEZero (eraseSExpr b) of Refl -> Refl
eraseShiftSExpr c (SELeApp e) = case eraseShiftSExpr c e of Refl -> Refl
eraseShiftSExpr c (SEDelay b) = case eraseShiftSExpr c b of
    Refl -> case shiftShiftRTerm @Zero @c LEZero (eraseSExpr b) of Refl -> Refl
eraseShiftSExpr c (SEForce e) = case eraseShiftSExpr c e of Refl -> Refl
eraseShiftSExpr _ SENil = Refl
eraseShiftSExpr c (SECons x xs) = case eraseShiftSExpr c x of
    Refl -> case eraseShiftSExpr c xs of Refl -> Refl
eraseShiftSExpr c (SEListCase e n cs) = case eraseShiftSExpr c e of
    Refl -> case eraseShiftSExpr c n of
        Refl -> case eraseShiftSExpr c cs of Refl -> Refl
eraseShiftSExpr c (SECon _ _ hasEx es) = case conTagsShift hasEx c es of
    Refl -> case eraseShiftSExprs c es of Refl -> Refl
eraseShiftSExpr c (SECase e alts) = case eraseShiftSExpr c e of
    Refl -> case eraseShiftSExprs c alts of Refl -> Refl
eraseShiftSExpr c (SECoerceSize e) = eraseShiftSExpr c e
eraseShiftSExpr c (SECloseCo e) = case eraseShiftSExpr c e of Refl -> Refl
eraseShiftSExpr _ SEAbsurdSize = Refl
eraseShiftSExpr c (SEFixSize body) =
    let wrapR = RBox (RCoLam (RUnbox (RVar (Succ (Succ Zero)))))
     in case eraseShiftSExpr (Succ c) body of
            Refl ->
                case shiftShiftRTerm @Zero @(Succ c) LEZero (substRTerm Zero wrapR (shiftRTerm (Succ Zero) (eraseSExpr body))) of
                    Refl ->
                        case shiftInstRTerm Zero (Succ c) LEZero wrapR (shiftRTerm (Succ Zero) (eraseSExpr body)) of
                            Refl ->
                                case shiftShiftRTerm @(Succ Zero) @(Succ c) (LESucc LEZero) (eraseSExpr body) of
                                    Refl -> Refl
eraseShiftSExpr c (SETLam b) = case eraseShiftSExpr c b of
    Refl -> case shiftShiftRTerm @Zero @c LEZero (eraseSExpr b) of Refl -> Refl
eraseShiftSExpr c (SETApp e) = case eraseShiftSExpr c e of Refl -> Refl

-- | Erasure commutes with term shifting on lists.
eraseShiftSExprs :: foreach (c :: Nat) (es :: List SExpr) -> eraseSExprs (shiftSExprs c es) :~: shiftRTerms c (eraseSExprs es)
eraseShiftSExprs _ [] = Refl
eraseShiftSExprs c (e : es) = case eraseShiftSExpr c e of
    Refl -> case eraseShiftSExprs c es of Refl -> Refl

-- | Variable substitution commutes with erasure.
eraseSubstSExprVar ::
    foreach (s :: SExpr) (m :: Maybe Nat) ->
    eraseSExpr (substSExprVar s m) :~: substRVar (eraseSExpr s) m
eraseSubstSExprVar _ Nothing = Refl
eraseSubstSExprVar _ (Just _) = Refl

-- | Substituting above index @Zero@ leaves the closed fixpoint wrapper unchanged.
substWrapR ::
    foreach (c :: Nat) (s :: RTerm) ->
    substRTerm (Succ c) s (RBox (RCoLam (RUnbox (RVar (Succ (Succ Zero))))))
        :~: RBox (RCoLam (RUnbox (RVar (Succ (Succ Zero)))))
substWrapR _ _ = Refl

-- | Push a substitution past the erased @SEFixSize@ wrapper.
substFixR ::
    foreach (c :: Nat) (sR :: RTerm) (bR :: RTerm) ->
    substRTerm
        (Succ (Succ c))
        (shiftRTerm Zero (shiftRTerm Zero sR))
        (shiftRTerm Zero (substRTerm Zero (RBox (RCoLam (RUnbox (RVar (Succ (Succ Zero)))))) (shiftRTerm (Succ Zero) bR)))
        :~: shiftRTerm
                Zero
                ( substRTerm
                    Zero
                    (RBox (RCoLam (RUnbox (RVar (Succ (Succ Zero))))))
                    (shiftRTerm (Succ Zero) (substRTerm (Succ c) (shiftRTerm Zero sR) bR))
                )
substFixR c sR bR =
    case shiftSubstRTerm Zero (Succ c) LEZero (shiftRTerm Zero sR) (substRTerm Zero (RBox (RCoLam (RUnbox (RVar (Succ (Succ Zero)))))) (shiftRTerm (Succ Zero) bR)) of
        Refl ->
            case substSubstRTerm Zero (Succ c) LEZero (shiftRTerm Zero sR) (RBox (RCoLam (RUnbox (RVar (Succ (Succ Zero)))))) (shiftRTerm (Succ Zero) bR) of
                Refl ->
                    case substWrapR c (shiftRTerm Zero sR) of
                        Refl ->
                            case shiftShiftRTerm @Zero @Zero LEZero sR of
                                Refl ->
                                    case shiftSubstRTerm (Succ Zero) (Succ c) (LESucc LEZero) (shiftRTerm Zero sR) bR of
                                        Refl -> Refl

-- | Erasure commutes with term substitution.
eraseSubstSExpr ::
    foreach (c :: Nat) (s :: SExpr) (e :: SExpr) ->
    eraseSExpr (substSExpr c s e) :~: substRTerm c (eraseSExpr s) (eraseSExpr e)
eraseSubstSExpr c s (SEVar x) = eraseSubstSExprVar s (thick c x)
eraseSubstSExpr _ _ SEUnit = Refl
eraseSubstSExpr _ _ (SEBool False) = Refl
eraseSubstSExpr _ _ (SEBool True) = Refl
eraseSubstSExpr c s (SEIf e t f) = case eraseSubstSExpr c s e of
    Refl -> case eraseSubstSExpr c s t of
        Refl -> case eraseSubstSExpr c s f of Refl -> Refl
eraseSubstSExpr _ _ SEZero = Refl
eraseSubstSExpr c s (SESucc e) = case eraseSubstSExpr c s e of Refl -> Refl
eraseSubstSExpr c s (SENatCase e z sn) = case eraseSubstSExpr c s e of
    Refl -> case eraseSubstSExpr c s z of
        Refl -> case eraseSubstSExpr c s sn of Refl -> Refl
eraseSubstSExpr c s (SEPair a b) = case eraseSubstSExpr c s a of
    Refl -> case eraseSubstSExpr c s b of Refl -> Refl
eraseSubstSExpr c s (SEFst p) = case eraseSubstSExpr c s p of Refl -> Refl
eraseSubstSExpr c s (SESnd p) = case eraseSubstSExpr c s p of Refl -> Refl
eraseSubstSExpr c s (SELam b) = case eraseShiftSExpr Zero s of
    Refl -> case eraseSubstSExpr (Succ c) (shiftSExpr Zero s) b of Refl -> Refl
eraseSubstSExpr c s (SEApp f e) = case eraseSubstSExpr c s f of
    Refl -> case eraseSubstSExpr c s e of Refl -> Refl
eraseSubstSExpr c s (SELet e b) = case eraseSubstSExpr c s e of
    Refl -> case eraseShiftSExpr Zero s of
        Refl -> case eraseSubstSExpr (Succ c) (shiftSExpr Zero s) b of Refl -> Refl
eraseSubstSExpr c s (SESLam b) = case eraseSubstSExpr c s b of
    Refl -> case shiftSubstRTerm Zero c LEZero (eraseSExpr s) (eraseSExpr b) of Refl -> Refl
eraseSubstSExpr c s (SESApp e) = case eraseSubstSExpr c s e of Refl -> Refl
eraseSubstSExpr c s (SELtLam b) = case eraseSubstSExpr c s b of
    Refl -> case shiftSubstRTerm Zero c LEZero (eraseSExpr s) (eraseSExpr b) of Refl -> Refl
eraseSubstSExpr c s (SELtApp e) = case eraseSubstSExpr c s e of Refl -> Refl
eraseSubstSExpr c s (SELeLam b) = case eraseSubstSExpr c s b of
    Refl -> case shiftSubstRTerm Zero c LEZero (eraseSExpr s) (eraseSExpr b) of Refl -> Refl
eraseSubstSExpr c s (SELeApp e) = case eraseSubstSExpr c s e of Refl -> Refl
eraseSubstSExpr c s (SEDelay b) = case eraseSubstSExpr c s b of
    Refl -> case shiftSubstRTerm Zero c LEZero (eraseSExpr s) (eraseSExpr b) of Refl -> Refl
eraseSubstSExpr c s (SEForce e) = case eraseSubstSExpr c s e of Refl -> Refl
eraseSubstSExpr _ _ SENil = Refl
eraseSubstSExpr c s (SECons x xs) = case eraseSubstSExpr c s x of
    Refl -> case eraseSubstSExpr c s xs of Refl -> Refl
eraseSubstSExpr c s (SEListCase e n cs) = case eraseSubstSExpr c s e of
    Refl -> case eraseSubstSExpr c s n of
        Refl -> case eraseSubstSExpr c s cs of Refl -> Refl
eraseSubstSExpr c s (SECon _ _ hasEx es) = case conTagsSubst hasEx c s es of
    Refl -> case eraseSubstSExprs c s es of Refl -> Refl
eraseSubstSExpr c s (SECase e alts) = case eraseSubstSExpr c s e of
    Refl -> case eraseSubstSExprs c s alts of Refl -> Refl
eraseSubstSExpr c s (SECoerceSize e) = eraseSubstSExpr c s e
eraseSubstSExpr c s (SECloseCo e) = case eraseSubstSExpr c s e of Refl -> Refl
eraseSubstSExpr _ _ SEAbsurdSize = Refl
eraseSubstSExpr c s (SEFixSize body) =
    case eraseShiftSExpr Zero s of
        Refl -> case eraseSubstSExpr (Succ c) (shiftSExpr Zero s) body of
            Refl -> case substFixR c (eraseSExpr s) (eraseSExpr body) of Refl -> Refl
eraseSubstSExpr c s (SETLam b) = case eraseSubstSExpr c s b of
    Refl -> case shiftSubstRTerm Zero c LEZero (eraseSExpr s) (eraseSExpr b) of Refl -> Refl
eraseSubstSExpr c s (SETApp e) = case eraseSubstSExpr c s e of Refl -> Refl

-- | Erasure commutes with term substitution on lists.
eraseSubstSExprs ::
    foreach (c :: Nat) (s :: SExpr) (es :: List SExpr) ->
    eraseSExprs (substSExprs c s es) :~: substRTerms c (eraseSExpr s) (eraseSExprs es)
eraseSubstSExprs _ _ [] = Refl
eraseSubstSExprs c s (e : es) = case eraseSubstSExpr c s e of
    Refl -> case eraseSubstSExprs c s es of Refl -> Refl

-- | Erasure maps 'sApplyFields' to 'rApplyOrd' over 'tmTags'.
eraseApplyFields ::
    foreach (alt :: SExpr) (es :: List SExpr) ->
    eraseSExpr (sApplyFields alt es) :~: rApplyOrd (tmTags es) (eraseSExpr alt) (eraseSExprs es)
eraseApplyFields _ [] = Refl
eraseApplyFields alt (e : es) = eraseApplyFields (SEApp alt e) es

-- | Erasure maps 'sApplyConAlt' to 'rApplyOrd' over 'conTags'.
eraseApplyConAlt ::
    foreach (hasEx :: Bool) (alt :: SExpr) (es :: List SExpr) ->
    eraseSExpr (sApplyConAlt hasEx alt es) :~: rApplyOrd (conTags hasEx es) (eraseSExpr alt) (eraseSExprs es)
eraseApplyConAlt False alt es = eraseApplyFields alt es
eraseApplyConAlt True alt es = eraseApplyFields (SELtApp (SESApp alt)) es

-- | Erasure preserves 'Lookup' in expression lists.
lookupEraseSExprs :: Lookup alts c alt -> Lookup (eraseSExprs alts) c (eraseSExpr alt)
lookupEraseSExprs LHere = LHere
lookupEraseSExprs (LThere l) = LThere (lookupEraseSExprs l)

-- | Concatenate two 'RStepsTo' traces.
rStepsTrans :: RStepsTo a b -> RStepsTo b c -> RStepsTo a c
rStepsTrans StarRefl q = q
rStepsTrans (StarStep s p) q = StarStep s (rStepsTrans p q)

-- | Lift 'RStepsTo' into the function position of 'RApp'.
rStepsAppL :: RStepsTo f f' -> RStepsTo (RApp f e) (RApp f' e)
rStepsAppL StarRefl = StarRefl
rStepsAppL (StarStep s p) = StarStep (RSAppL s) (rStepsAppL p)

-- | Lift 'RStepsTo' into 'RUnbox'.
rStepsUnbox :: RStepsTo e e' -> RStepsTo (RUnbox e) (RUnbox e')
rStepsUnbox StarRefl = StarRefl
rStepsUnbox (StarStep s p) = StarStep (RSUnboxCong s) (rStepsUnbox p)

-- | Lift 'RStepsTo' into 'RCoApp'.
rStepsCoApp :: RStepsTo e e' -> RStepsTo (RCoApp e) (RCoApp e')
rStepsCoApp StarRefl = StarRefl
rStepsCoApp (StarStep s p) = StarStep (RSCoAppCong s) (rStepsCoApp p)

-- | Lift 'RStepsTo' into the scrutinee of 'RCase'.
rStepsCaseScrut :: RStepsTo e e' -> RStepsTo (RCase e alts) (RCase e' alts)
rStepsCaseScrut StarRefl = StarRefl
rStepsCaseScrut (StarStep s p) = StarStep (RSCaseScrut s) (rStepsCaseScrut p)

-- | Every 'SValue' erases to an 'RValue'.
eraseSValue :: foreach (e :: SExpr) -> SValue e -> RValue (eraseSExpr e)
eraseSValue SEUnit SVUnit = RVCon ReadyEnd
eraseSValue (SEBool False) SVBool = RVCon ReadyEnd
eraseSValue (SEBool True) SVBool = RVCon ReadyEnd
eraseSValue SEZero SVZero = RVCon ReadyEnd
eraseSValue (SESucc _) SVSucc = RVCon (ReadyLazy LazyTm ReadyEnd)
eraseSValue (SEPair _ _) SVPair = RVCon (ReadyLazy LazyTm (ReadyLazy LazyTm ReadyEnd))
eraseSValue (SELam _) SVLam = RVLam
eraseSValue (SESLam _) SVSLam = RVBox
eraseSValue (SELtLam _) SVLtLam = RVCoLam
eraseSValue (SELeLam _) SVLeLam = RVCoLam
eraseSValue (SEDelay _) SVDelay = RVBox
eraseSValue SENil SVNil = RVCon ReadyEnd
eraseSValue (SECons _ _) SVCons =
    RVCon (ReadyErased EraseTy (ReadyErased EraseCo (ReadyLazy LazyTm (ReadyLazy LazyTm ReadyEnd))))
eraseSValue (SECon _ _ hasEx es) SVCon = RVCon (fieldsReadyCon hasEx es)
eraseSValue (SETLam _) SVTLam = RVBox

-- | Single-step erasure simulation: every 'SStep' simulates as zero or more 'RStep's.
eraseSStep :: foreach (e :: SExpr) (e' :: SExpr) -> SStep e e' -> RStepsTo (eraseSExpr e) (eraseSExpr e')
eraseSStep e e' st = case st of
    SSIfScrut s -> case e of
        SEIf scrut _ _ -> case e' of
            SEIf scrut' _ _ -> rStepsCaseScrut (eraseSStep scrut scrut' s)
    SSIfTrue -> StarStep (RSCase ReadyEnd (LThere LHere)) StarRefl
    SSIfFalse -> StarStep (RSCase ReadyEnd LHere) StarRefl
    SSNatCaseScrut s -> case e of
        SENatCase scrut _ _ -> case e' of
            SENatCase scrut' _ _ -> rStepsCaseScrut (eraseSStep scrut scrut' s)
    SSNatCaseZero -> StarStep (RSCase ReadyEnd LHere) StarRefl
    SSNatCaseSucc -> StarStep (RSCase (ReadyLazy LazyTm ReadyEnd) (LThere LHere)) StarRefl
    SSFstScrut s -> case e of
        SEFst p -> case e' of
            SEFst p' -> rStepsCaseScrut (eraseSStep p p' s)
    SSFstBeta -> case e of
        SEFst (SEPair a b) ->
            case substShiftRTerm Zero (eraseSExpr b) (eraseSExpr a) of
                Refl ->
                    StarStep
                        (RSCase (ReadyLazy LazyTm (ReadyLazy LazyTm ReadyEnd)) LHere)
                        (StarStep (RSAppL RSBeta) (StarStep RSBeta StarRefl))
    SSSndScrut s -> case e of
        SESnd p -> case e' of
            SESnd p' -> rStepsCaseScrut (eraseSStep p p' s)
    SSSndBeta ->
        StarStep
            (RSCase (ReadyLazy LazyTm (ReadyLazy LazyTm ReadyEnd)) LHere)
            (StarStep (RSAppL RSBeta) (StarStep RSBeta StarRefl))
    SSAppL s -> case e of
        SEApp f _ -> case e' of
            SEApp f' _ -> rStepsAppL (eraseSStep f f' s)
    SSAppBeta -> case e of
        SEApp (SELam b) arg -> case eraseSubstSExpr Zero arg b of
            Refl -> StarStep RSBeta StarRefl
    SSLetBeta -> case e of
        SELet arg b -> case eraseSubstSExpr Zero arg b of
            Refl -> StarStep RSLet StarRefl
    SSSAppCong s -> case e of
        SESApp f -> case e' of
            SESApp f' -> rStepsUnbox (eraseSStep f f' s)
    SSSLamBeta -> case e of
        SESApp (SESLam b) -> case substShiftRTerm Zero RAbsurd (eraseSExpr b) of
            Refl -> StarStep RSUnbox StarRefl
    SSLtAppCong s -> case e of
        SELtApp f -> case e' of
            SELtApp f' -> rStepsCoApp (eraseSStep f f' s)
    SSLtBeta -> case e of
        SELtApp (SELtLam b) -> case substShiftRTerm Zero RAbsurd (eraseSExpr b) of
            Refl -> StarStep RSCoBeta StarRefl
    SSLeAppCong s -> case e of
        SELeApp f -> case e' of
            SELeApp f' -> rStepsCoApp (eraseSStep f f' s)
    SSLeBeta -> case e of
        SELeApp (SELeLam b) -> case substShiftRTerm Zero RAbsurd (eraseSExpr b) of
            Refl -> StarStep RSCoBeta StarRefl
    SSForceCong s -> case e of
        SEForce f -> case e' of
            SEForce f' -> rStepsUnbox (eraseSStep f f' s)
    SSForceBeta -> case e of
        SEForce (SEDelay b) -> case substShiftRTerm Zero RAbsurd (eraseSExpr b) of
            Refl -> StarStep RSUnbox StarRefl
    SSListCaseScrut s -> case e of
        SEListCase scrut _ _ -> case e' of
            SEListCase scrut' _ _ -> rStepsCaseScrut (eraseSStep scrut scrut' s)
    SSListCaseNil -> StarStep (RSCase ReadyEnd LHere) StarRefl
    SSListCaseCons ->
        StarStep
            (RSCase (ReadyErased EraseTy (ReadyErased EraseCo (ReadyLazy LazyTm (ReadyLazy LazyTm ReadyEnd)))) (LThere LHere))
            StarRefl
    SSCaseScrut s -> case e of
        SECase scrut _ -> case e' of
            SECase scrut' _ -> rStepsCaseScrut (eraseSStep scrut scrut' s)
    SSCaseBeta l -> case e of
        SECase (SECon _ _ hasEx es) alts -> case lookupAtAlt alts l of
            Is alt -> case eraseApplyConAlt hasEx alt es of
                Refl -> StarStep (RSCase (fieldsReadyCon hasEx es) (lookupEraseSExprs l)) StarRefl
    SSCoerceSize -> StarRefl
    SSCloseCo -> StarRefl
    SSFixSize -> case e of
        SEFixSize body ->
            let fixS = SEFixSize body
                fixR = eraseSExpr fixS
                bR = eraseSExpr body
                wrapS = SESLam (SELtLam (SESApp fixS))
                wrapR = RBox (RCoLam (RUnbox (RVar (Succ (Succ Zero)))))
             in case eraseSubstSExpr Zero wrapS body of
                    Refl ->
                        case shiftSubstRTerm Zero Zero LEZero fixR (substRTerm Zero wrapR (shiftRTerm (Succ Zero) bR)) of
                            Refl ->
                                case substSubstRTerm Zero Zero LEZero fixR wrapR (shiftRTerm (Succ Zero) bR) of
                                    Refl ->
                                        case substShiftRTerm (Succ Zero) (shiftRTerm Zero fixR) bR of
                                            Refl ->
                                                case shiftShiftRTerm @Zero @Zero LEZero (RUnbox fixR) of
                                                    Refl -> StarStep RSFix StarRefl
    SSTAppCong s -> case e of
        SETApp f -> case e' of
            SETApp f' -> rStepsUnbox (eraseSStep f f' s)
    SSTLamBeta -> case e of
        SETApp (SETLam b) -> case substShiftRTerm Zero RAbsurd (eraseSExpr b) of
            Refl -> StarStep RSUnbox StarRefl

-- | Extract the target alternative from a 'Lookup' witness.
lookupAtAlt :: foreach (alts :: List SExpr) -> Lookup alts c alt -> Is alt
lookupAtAlt (a : _) LHere = Is a
lookupAtAlt (_ : alts) (LThere l) = lookupAtAlt alts l

-- | Extract the target expression of a single 'SStep'.
sStepTarget :: foreach (e :: SExpr) -> SStep e e' -> Is e'
sStepTarget e st = case st of
    SSIfScrut s -> case e of
        SEIf scrut t f -> case sStepTarget scrut s of Is scrut' -> Is (SEIf scrut' t f)
    SSIfTrue -> case e of SEIf _ t _ -> Is t
    SSIfFalse -> case e of SEIf _ _ f -> Is f
    SSNatCaseScrut s -> case e of
        SENatCase scrut z sn -> case sStepTarget scrut s of Is scrut' -> Is (SENatCase scrut' z sn)
    SSNatCaseZero -> case e of SENatCase _ z _ -> Is z
    SSNatCaseSucc -> case e of SENatCase (SESucc n) _ sn -> Is (SEApp sn n)
    SSFstScrut s -> case e of
        SEFst p -> case sStepTarget p s of Is p' -> Is (SEFst p')
    SSFstBeta -> case e of SEFst (SEPair a _) -> Is a
    SSSndScrut s -> case e of
        SESnd p -> case sStepTarget p s of Is p' -> Is (SESnd p')
    SSSndBeta -> case e of SESnd (SEPair _ b) -> Is b
    SSAppL s -> case e of
        SEApp f arg -> case sStepTarget f s of Is f' -> Is (SEApp f' arg)
    SSAppBeta -> case e of SEApp (SELam b) arg -> Is (substSExpr Zero arg b)
    SSLetBeta -> case e of SELet arg b -> Is (substSExpr Zero arg b)
    SSSAppCong s -> case e of
        SESApp f -> case sStepTarget f s of Is f' -> Is (SESApp f')
    SSSLamBeta -> case e of SESApp (SESLam b) -> Is b
    SSLtAppCong s -> case e of
        SELtApp f -> case sStepTarget f s of Is f' -> Is (SELtApp f')
    SSLtBeta -> case e of SELtApp (SELtLam b) -> Is b
    SSLeAppCong s -> case e of
        SELeApp f -> case sStepTarget f s of Is f' -> Is (SELeApp f')
    SSLeBeta -> case e of SELeApp (SELeLam b) -> Is b
    SSForceCong s -> case e of
        SEForce arg -> case sStepTarget arg s of Is arg' -> Is (SEForce arg')
    SSForceBeta -> case e of SEForce (SEDelay b) -> Is b
    SSListCaseScrut s -> case e of
        SEListCase scrut n cs -> case sStepTarget scrut s of Is scrut' -> Is (SEListCase scrut' n cs)
    SSListCaseNil -> case e of SEListCase _ n _ -> Is n
    SSListCaseCons -> case e of SEListCase (SECons x xs) _ cs -> Is (SEApp (SEApp (SELtApp (SESApp cs)) x) xs)
    SSCaseScrut s -> case e of
        SECase scrut alts -> case sStepTarget scrut s of Is scrut' -> Is (SECase scrut' alts)
    SSCaseBeta l -> case e of
        SECase (SECon _ _ hasEx es) alts -> case lookupAtAlt alts l of
            Is alt -> Is (sApplyConAlt hasEx alt es)
    SSCoerceSize -> case e of SECoerceSize arg -> Is arg
    SSCloseCo -> case e of SECloseCo arg -> Is (SESApp arg)
    SSFixSize -> case e of
        SEFixSize body ->
            Is (SESLam (substSExpr Zero (SESLam (SELtLam (SESApp (SEFixSize body)))) body))
    SSTAppCong s -> case e of
        SETApp f -> case sStepTarget f s of Is f' -> Is (SETApp f')
    SSTLamBeta -> case e of SETApp (SETLam b) -> Is b

-- | Multi-step erasure simulation from 'SStepsTo' into 'RStepsTo'.
eraseSSteps :: foreach (e :: SExpr) (v :: SExpr) -> SStepsTo e v -> RStepsTo (eraseSExpr e) (eraseSExpr v)
eraseSSteps _ _ StarRefl = StarRefl
eraseSSteps e v (StarStep s rest) = case sStepTarget e s of
    Is e1 -> rStepsTrans (eraseSStep e e1 s) (eraseSSteps e1 v rest)
