{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Semantic substitutions of the open relation of Slice 13b-3 (step
13b-3d). This module has the action of a weakening on a list ('wkSL')
and list D. See Note [List D].
-}
module DHCore.Dep.Logical.Open.SemSub (
    wkRArgAt (..),
    wkSL (..),
    wkSLId (..),
    wkSLStep (..),
    wkActE (..),
    wkActTy (..),
    wkActKind (..),
    wkActEntry (..),
) where

import DHCore.Dep.Logical.NbE (SubList (..), lenEntries (..))
import DHCore.Dep.Logical.Open.Relation (extTarget)
import DHCore.Dep.Logical.SubAction (actEAt (..), actEntryAt (..), actKindAt (..), actTyAt (..))
import DHCore.Dep.Logical.SubActionWk (actEShiftSL (..), actEntryShift (..), actKindShiftSL (..), actTyShiftSL (..), shiftSL (..))
import DHCore.Dep.Logical.Wk (Wk (..), WkExt (..), wkEAt (..), wkEntryAt (..), wkExtOk, wkKindAt (..), wkOkWk (..), wkTyAt (..))
import DHCore.Dep.Sig
import DHCore.Dep.Syntax
import DHCore.Dep.Typing (Entry)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [List D]
~~~~~~~~~~~~~~~~
The replacements of a list live in its target. A weakening @w@ of the
target therefore acts on a list by the weakening of each replacement at
cutoff 'Zero' ('wkSL'). This composes the list with the renaming of the
target, and it is correct for each 'Wk'.

List D commutes an extension of the target with the list action of Slice
13b-4 (Note [Slice 13b-3 design] in "DHCore.Dep.Logical.KripkeProbe", part
5). For a list @sl@ with target @gt@ and an extension @WkExt w gt' gt@:

  wkXAt w c (actXAt (lenEntries gt) c sl x) = actXAt (lenEntries gt') c (wkSL w sl) x

The proof is by induction on the extension. 'ExtId' uses 'wkSLId'.
'ExtStep' uses the induction hypothesis, 'wkSLStep', and then the law for
one entry at the head of the target ('actTyShiftSL' and the other laws of
"DHCore.Dep.Logical.SubActionWk"). Only the commutation law is restricted
to extensions. An extension has no lifted step, so the law needs no
insertion below the head of the target.

'wkSL' is not defined by recursion on 'WkExt'. The compiler does not
reduce a promoted function on a 'WkExt' value in a type, not even on a
known constructor (repros/PromotedGadtFunction.hs).
-}

{- | The action of a weakening on one 'RArg', in the style of 'wkRArgsAt'.
It belongs next to 'wkRArgsAt' in "DHCore.Dep.Logical.Wk" at a later
cleanup.
-}
wkRArgAt :: Wk -> Nat -> RArg -> RArg
wkRArgAt WkId _ k = k
wkRArgAt (WkStep w) c k = shiftRArg c (wkRArgAt w c k)
wkRArgAt (WkLift w) c k = wkRArgAt w (Succ c) k

-- | The action of a weakening of the target on a list. See Note [List D].
wkSL :: Wk -> SubList -> SubList
wkSL _ SLNil = SLNil
wkSL w (SLCons k0 e0 rest) = SLCons (wkRArgAt w Zero k0) (wkEAt w Zero e0) (wkSL w rest)

-- | 'wkSL' at 'WkId' is the identity.
wkSLId :: foreach (sl :: SubList) -> wkSL WkId sl :~: sl
wkSLId SLNil = Refl
wkSLId (SLCons _ _ rest) = case wkSLId rest of Refl -> Refl

-- | 'wkSL' at one more 'WkStep' is one more 'shiftSL'.
wkSLStep :: foreach (w :: Wk) (sl :: SubList) -> wkSL (WkStep w) sl :~: shiftSL (wkSL w sl)
wkSLStep _ SLNil = Refl
wkSLStep w (SLCons _ _ rest) = case wkSLStep w rest of Refl -> Refl

-- | List D for 'Expr'. See Note [List D].
wkActE ::
    forall w gt'.
    foreach (gt :: List Entry) (c :: Nat) (sl :: SubList) (x :: Expr) ->
    WkExt w gt' gt ->
    wkEAt w c (actEAt (lenEntries gt) c sl x) :~: actEAt (lenEntries gt') c (wkSL w sl) x
wkActE _ _ sl _ ExtId = case wkSLId sl of Refl -> Refl
wkActE gt c sl x (ExtStep _ we) = case wkOkWk (wkExtOk we) of
    Is w1 -> case extTarget gt we of
        Is g1 -> case wkActE gt c sl x we of
            Refl -> case wkSLStep w1 sl of
                Refl -> case actEShiftSL c (lenEntries g1) (wkSL w1 sl) x of
                    Refl -> Refl

-- | List D for 'Ty'. See Note [List D].
wkActTy ::
    forall w gt'.
    foreach (gt :: List Entry) (c :: Nat) (sl :: SubList) (x :: Ty) ->
    WkExt w gt' gt ->
    wkTyAt w c (actTyAt (lenEntries gt) c sl x) :~: actTyAt (lenEntries gt') c (wkSL w sl) x
wkActTy _ _ sl _ ExtId = case wkSLId sl of Refl -> Refl
wkActTy gt c sl x (ExtStep _ we) = case wkOkWk (wkExtOk we) of
    Is w1 -> case extTarget gt we of
        Is g1 -> case wkActTy gt c sl x we of
            Refl -> case wkSLStep w1 sl of
                Refl -> case actTyShiftSL c (lenEntries g1) (wkSL w1 sl) x of
                    Refl -> Refl

-- | List D for 'Kind'. See Note [List D].
wkActKind ::
    forall w gt'.
    foreach (gt :: List Entry) (c :: Nat) (sl :: SubList) (x :: Kind) ->
    WkExt w gt' gt ->
    wkKindAt w c (actKindAt (lenEntries gt) c sl x) :~: actKindAt (lenEntries gt') c (wkSL w sl) x
wkActKind _ _ sl _ ExtId = case wkSLId sl of Refl -> Refl
wkActKind gt c sl x (ExtStep _ we) = case wkOkWk (wkExtOk we) of
    Is w1 -> case extTarget gt we of
        Is g1 -> case wkActKind gt c sl x we of
            Refl -> case wkSLStep w1 sl of
                Refl -> case actKindShiftSL c (lenEntries g1) (wkSL w1 sl) x of
                    Refl -> Refl

-- | List D for 'Entry'. See Note [List D].
wkActEntry ::
    forall w gt'.
    foreach (gt :: List Entry) (c :: Nat) (sl :: SubList) (en :: Entry) ->
    WkExt w gt' gt ->
    wkEntryAt w c (actEntryAt (lenEntries gt) c sl en) :~: actEntryAt (lenEntries gt') c (wkSL w sl) en
wkActEntry _ _ sl _ ExtId = case wkSLId sl of Refl -> Refl
wkActEntry gt c sl en (ExtStep _ we) = case wkOkWk (wkExtOk we) of
    Is w1 -> case extTarget gt we of
        Is g1 -> case wkActEntry gt c sl en we of
            Refl -> case wkSLStep w1 sl of
                Refl -> case actEntryShift c (lenEntries g1) (wkSL w1 sl) en of
                    Refl -> Refl
