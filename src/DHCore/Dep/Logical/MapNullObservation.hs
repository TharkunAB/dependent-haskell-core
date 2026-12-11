{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | The demanded Boolean observation in a call to reportEmpty.
module DHCore.Dep.Logical.MapNullObservation (
    MapHead (..),
    observeMapNull,
    eraseReportEmpty,
    bottomMapObservation,
    discardMapObservation,
) where

import DHCore.Dep.EraseThm.RuntimeLemmas (substShiftRTerm)
import DHCore.Dep.EraseThm.Step (Absurd, RStep (..), RStepsTo, RTerm (..), RValue, rApplyOrd (..), rStepUnique, rValueNoStep, shiftRTerm)
import DHCore.Dep.Logical.MobileEnum (enumLogicalConstructor)
import DHCore.Dep.Logical.Typing (Level (L0), LogicalHasType)
import DHCore.Dep.Sig (Con (MkCon), Decl (MkDecl), Lookup (..))
import DHCore.Dep.StrictFields (FieldsReady (..), LazySlot (..))
import DHCore.Dep.Syntax (Expr (ECon), PrimLit, SlotTag (..), Ty (TCon))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..), starTrans)
import Data.Type.Equality ((:~:) (Refl))
import GHC.Tuple (Tuple2, Tuple3)

{- Note [Demand for a Boolean observation]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The unoptimized caller first inspects Map.null m. The selected arm
passes its Boolean constructor to reportEmpty. The optimized caller
inspects Bin or Tip and selects the corresponding call directly.

MapHead represents a Map value after it has reached its outer
constructor. Any forcing needed to produce that constructor precedes
the observation. In particular, the model starts after the constructor
and Map.Strict API have enforced their strictness. None of the five
fields is used by this match. The payload can contain a divergent
element or tail.

The provider model links its closed, type-erased body at the call site.
The call's lambda discards the argument. Its type application reduces
to a Boolean through one unbox step. The preceding case stays in both
caller forms.
-}

type BinSlots = [TagPrim, TagTm, TagTm, TagTm, TagTm]

-- | The outer constructor and the result tag of its null observation.
type MapHead :: Nat -> RTerm -> Nat -> Type
data MapHead mapId head tag where
    MapBin ::
        forall {mapId} {ready}.
        foreach (size :: PrimLit) (key :: RTerm) (payload :: RTerm) (left :: RTerm) (right :: RTerm) ->
        (ready ~ RCon mapId Zero BinSlots [RLit size, key, payload, left, right]) =>
        MapHead mapId ready Zero
    MapTip :: MapHead mapId (RCon mapId (Succ Zero) [] []) (Succ Zero)

-- | A runtime Boolean of the selected datatype and tag.
bool :: Nat -> Nat -> RTerm
bool d tag = RCon d tag [] []

-- | A provider call with a literal constructor argument.
report :: Nat -> Nat -> RTerm
report d tag = RApp (RLam (RUnbox (RBox (bool d (Succ Zero))))) (bool d tag)

-- | A lambda whose body ignores the bound argument.
ignore :: RTerm -> RTerm
ignore body = RLam (shiftRTerm Zero body)

-- | The Bin alternative discards the size, key, payload, and two children.
binArm :: RTerm -> RTerm
binArm body = ignore (ignore (ignore (ignore (ignore body))))

-- | The null test from the desugared caller.
mapNull :: Nat -> RTerm -> RTerm
mapNull d m = RCase m [binArm (bool d Zero), bool d (Succ Zero)]

-- | The caller with the intermediate Boolean match.
unfused :: Nat -> RTerm -> RTerm
unfused d m = RCase (mapNull d m) [report d Zero, report d (Succ Zero)]

-- | The caller with the direct map match.
fused :: Nat -> RTerm -> RTerm
fused d m = RCase m [binArm (report d Zero), report d (Succ Zero)]

-- | Beta reduction does not need a value for an unused argument.
dropArgument :: foreach (arg :: RTerm) (body :: RTerm) -> RStep (RApp (ignore body) arg) body
dropArgument arg body = case substShiftRTerm Zero arg body of
    Refl -> RSBeta

-- | Applying the Bin alternative uses neither the size nor the other fields.
dropBinFields ::
    foreach (size :: PrimLit) (key :: RTerm) (payload :: RTerm) (left :: RTerm) (right :: RTerm) (body :: RTerm) ->
    RStepsTo (rApplyOrd BinSlots (binArm body) [RLit size, key, payload, left, right]) body
dropBinFields size key payload left right body =
    let afterLeft = ignore body
        afterPayload = ignore afterLeft
        afterKey = ignore afterPayload
        afterSize = ignore afterKey
     in StarStep (RSAppL (RSAppL (RSAppL (RSAppL (dropArgument (RLam (RLit size)) afterSize)))))
            $ StarStep (RSAppL (RSAppL (RSAppL (dropArgument key afterKey))))
            $ StarStep (RSAppL (RSAppL (dropArgument payload afterPayload)))
            $ StarStep (RSAppL (dropArgument left afterLeft))
            $ StarStep (dropArgument right body) StarRefl

-- | Lift a complete scrutinee trace under an ordinary case.
liftCase :: RStepsTo src dst -> RStepsTo (RCase src alts) (RCase dst alts)
liftCase StarRefl = StarRefl
liftCase (StarStep step rest) = StarStep (RSCaseScrut step) (liftCase rest)

-- | Both callers select the same constructor, which has a logical derivation.
observeMapNull ::
    foreach (d :: Nat) ->
    Lookup sig d (MkDecl [] cs) ->
    Lookup cs tag (MkCon []) ->
    RStepsTo m ready ->
    MapHead mapId ready tag ->
    Tuple3
        (LogicalHasType sig g L0 (ECon d tag [] [] [] [] []) (TCon d))
        (RStepsTo (unfused (Succ d) m) (report (Succ d) tag))
        (RStepsTo (fused (Succ d) m) (report (Succ d) tag))
observeMapNull d decl con trace headValue =
    let selected = enumLogicalConstructor decl con
        b = Succ d
     in case headValue of
            MapTip ->
                ( selected
                , starTrans (liftCase (liftCase trace))
                    $ StarStep (RSCaseScrut (RSCase ReadyEnd (LThere LHere)))
                    $ StarStep (RSCase ReadyEnd (LThere LHere)) StarRefl
                , starTrans (liftCase trace) $
                    StarStep (RSCase ReadyEnd (LThere LHere)) StarRefl
                )
            MapBin size key payload left right ->
                let ready = ReadyPrim (ReadyLazy LazyTm (ReadyLazy LazyTm (ReadyLazy LazyTm (ReadyLazy LazyTm ReadyEnd))))
                 in ( selected
                    , starTrans (liftCase (liftCase trace))
                        $ StarStep (RSCaseScrut (RSCase ready LHere))
                        $ starTrans (liftCase (dropBinFields size key payload left right (bool b Zero)))
                        $ StarStep (RSCase ReadyEnd LHere) StarRefl
                    , starTrans (liftCase trace)
                        $ StarStep (RSCase ready LHere)
                        $ dropBinFields size key payload left right (report b Zero)
                    )

-- | The provider reads no part of the selected constructor at runtime.
eraseReportEmpty :: RStepsTo (report d tag) (bool d (Succ Zero))
eraseReportEmpty = StarStep RSBeta (StarStep RSUnbox StarRefl)

-- | Determinism excludes a finite trace from a self-step to a value.
loopNoValue :: RStep term term -> RStepsTo term v -> RValue v -> Absurd
loopNoValue loop StarRefl value = rValueNoStep value loop
loopNoValue loop (StarStep step rest) value = case rStepUnique step loop of
    Refl -> loopNoValue loop rest value

-- | Reaching either caller on a divergent map cannot produce a value.
bottomMapObservation ::
    Tuple2
        (RStepsTo (unfused d (RFix (RVar Zero))) v -> RValue v -> Absurd)
        (RStepsTo (fused d (RFix (RVar Zero))) w -> RValue w -> Absurd)
bottomMapObservation =
    ( loopNoValue (RSCaseScrut (RSCaseScrut RSFix))
    , loopNoValue (RSCaseScrut RSFix)
    )

-- | Ignoring the call needs no step from the map, including a divergent map.
discardMapObservation ::
    foreach (d :: Nat) (m :: RTerm) ->
    Tuple2
        (RStep (RApp (ignore (bool d (Succ Zero))) (unfused d m)) (bool d (Succ Zero)))
        (RStep (RApp (ignore (bool d (Succ Zero))) (fused d m)) (bool d (Succ Zero)))
discardMapObservation d m =
    ( dropArgument (unfused d m) (bool d (Succ Zero))
    , dropArgument (fused d m) (bool d (Succ Zero))
    )
