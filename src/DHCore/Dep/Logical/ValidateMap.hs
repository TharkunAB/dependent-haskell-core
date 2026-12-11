{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | The field order and the reconstructed result of a map validation.
module DHCore.Dep.Logical.ValidateMap (
    MapValidation (..),
    TipPrelude,
    BinPrelude,
    ValidateUnder,
    validateMapTrace,
    rebuiltMap,
    validateBinTrace,
) where

import DHCore.Dep.EraseThm.RuntimeLemmas (substShiftRTerm)
import DHCore.Dep.EraseThm.Step (RStep (..), RStepsTo, RTerm (..), shiftRTerm)
import DHCore.Dep.Logical.ValidateBits (BitResult, BitsValidation, bit (..), cancelThree, cancelTwo, rebuiltBit, rebuiltBits, validateBits (..), validateBitsTrace)
import DHCore.Dep.Syntax (PrimLit, SlotTag (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..), starTrans)
import Data.Type.Equality ((:~:) (Refl))

{- Note [Validated map fields]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This branch begins after the map case, the size binding, and the key
case. The size is represented by its runtime literal. The Boolean tag
identifies the key constructor selected by the key case. The validator
then calls the list validator, the left subtree validator, and the
right subtree validator in this order.

The final call uses the original size, the selected key, and the three
validated fields. The two subtree hypotheses are each valid for any
continuation. They refer to their respective input subtrees.
-}

-- | The Bin worker with a known primitive size and a selected key.
bin :: Nat -> Nat -> PrimLit -> Nat -> RTerm -> RTerm -> RTerm -> RTerm
bin boolId mapId size tag payload left right = mapBin mapId size (bit boolId tag) payload left right

-- | A ready Bin before observing the key.
mapBin :: Nat -> PrimLit -> RTerm -> RTerm -> RTerm -> RTerm -> RTerm
mapBin mapId size key payload left right =
    RCon mapId Zero [TagPrim, TagTm, TagTm, TagTm, TagTm] [RLit size, key, payload, left, right]

-- | The empty map constructor.
tip :: Nat -> RTerm
tip mapId = RCon mapId (Succ Zero) [] []

-- | A finite input validation derivation with its reconstructed map.
type MapValidation :: Nat -> Nat -> Nat -> RTerm -> RTerm -> Type
data MapValidation boolId listId mapId input rebuilt where
    ValidTip :: RStepsTo input (tip mapId) -> MapValidation boolId listId mapId input (tip mapId)
    ValidBin ::
        forall {boolId} {listId} {mapId} {input} {rebuilt}.
        foreach
            (size :: PrimLit)
            (tag :: Nat)
            (key :: RTerm)
            (payload :: RTerm)
            (left :: RTerm)
            (right :: RTerm)
            (bs :: RTerm)
            (leftVal :: RTerm)
            (rightVal :: RTerm) ->
        (rebuilt ~ bin boolId mapId size tag bs leftVal rightVal) =>
        RStepsTo input (mapBin mapId size key payload left right) ->
        BitResult boolId key tag ->
        BitsValidation boolId listId payload bs ->
        MapValidation boolId listId mapId left leftVal ->
        MapValidation boolId listId mapId right rightVal ->
        MapValidation boolId listId mapId input rebuilt

-- | The finite output revalidates with reflexive observations at all fields.
rebuiltMap ::
    foreach (boolId :: Nat) (listId :: Nat) (mapId :: Nat) ->
    MapValidation boolId listId mapId input rebuilt ->
    MapValidation boolId listId mapId rebuilt rebuilt
rebuiltMap _ _ _ (ValidTip _) = ValidTip StarRefl
rebuiltMap boolId listId mapId (ValidBin size tag _ _ _ _ bs leftVal rightVal _ key bits left right) =
    ValidBin
        size
        tag
        (bit boolId tag)
        bs
        leftVal
        rightVal
        bs
        leftVal
        rightVal
        StarRefl
        (rebuiltBit key)
        (rebuiltBits boolId listId bits)
        (rebuiltMap boolId listId mapId left)
        (rebuiltMap boolId listId mapId right)

-- | The recursive validator reaches its continuation on the rebuilt input.
type ValidateUnder :: RTerm -> RTerm -> RTerm -> Type
type ValidateUnder self input rebuilt =
    foreach (done :: RTerm) ->
    RStepsTo (RApp (RApp self input) done) (RApp done rebuilt)

-- | Return the Bin after validating the right subtree.
afterRight :: Nat -> Nat -> PrimLit -> Nat -> RTerm -> RTerm -> RTerm -> RTerm
afterRight boolId mapId size tag payload left done =
    RLam (RApp (shiftRTerm Zero done) (bin boolId mapId size tag (shiftRTerm Zero payload) (shiftRTerm Zero left) (RVar Zero)))

-- | Start validation of the right subtree after the left subtree returns.
afterLeft :: Nat -> Nat -> PrimLit -> Nat -> RTerm -> RTerm -> RTerm -> RTerm -> RTerm
afterLeft boolId mapId size tag payload right self done =
    RLam
        ( RApp
            (RApp (shiftRTerm Zero self) (shiftRTerm Zero right))
            (afterRight boolId mapId size tag (shiftRTerm Zero payload) (RVar Zero) (shiftRTerm Zero done))
        )

-- | Start validation of the left subtree after the payload returns.
afterPayload :: Nat -> Nat -> PrimLit -> Nat -> RTerm -> RTerm -> RTerm -> RTerm -> RTerm
afterPayload boolId mapId size tag left right self done =
    RLam
        ( RApp
            (RApp (shiftRTerm Zero self) (shiftRTerm Zero left))
            (afterLeft boolId mapId size tag (RVar Zero) (shiftRTerm Zero right) (shiftRTerm Zero self) (shiftRTerm Zero done))
        )

-- | Apply the payload continuation.
enterLeft ::
    foreach
        (boolId :: Nat)
        (mapId :: Nat)
        (size :: PrimLit)
        (tag :: Nat)
        (left :: RTerm)
        (right :: RTerm)
        (self :: RTerm)
        (done :: RTerm)
        (payload :: RTerm) ->
    RStep
        (RApp (afterPayload boolId mapId size tag left right self done) payload)
        (RApp (RApp self left) (afterLeft boolId mapId size tag payload right self done))
enterLeft _ _ _ _ left right self done payload =
    case substShiftRTerm Zero payload self of
        Refl -> case substShiftRTerm Zero payload left of
            Refl -> case cancelTwo payload self of
                Refl -> case cancelTwo payload right of
                    Refl -> case cancelThree payload done of Refl -> RSBeta

-- | Apply the left subtree continuation.
enterRight ::
    foreach
        (boolId :: Nat)
        (mapId :: Nat)
        (size :: PrimLit)
        (tag :: Nat)
        (payload :: RTerm)
        (right :: RTerm)
        (self :: RTerm)
        (done :: RTerm)
        (left :: RTerm) ->
    RStep
        (RApp (afterLeft boolId mapId size tag payload right self done) left)
        (RApp (RApp self right) (afterRight boolId mapId size tag payload left done))
enterRight _ _ _ _ payload right self done left =
    case substShiftRTerm Zero left self of
        Refl -> case substShiftRTerm Zero left right of
            Refl -> case cancelTwo left payload of
                Refl -> case cancelTwo left done of Refl -> RSBeta

-- | Apply the right subtree continuation to construct the result.
returnBin ::
    foreach
        (boolId :: Nat)
        (mapId :: Nat)
        (size :: PrimLit)
        (tag :: Nat)
        (payload :: RTerm)
        (left :: RTerm)
        (done :: RTerm)
        (right :: RTerm) ->
    RStep
        (RApp (afterRight boolId mapId size tag payload left done) right)
        (RApp done (bin boolId mapId size tag payload left right))
returnBin _ _ _ _ payload left done right =
    case substShiftRTerm Zero right payload of
        Refl -> case substShiftRTerm Zero right left of
            Refl -> case substShiftRTerm Zero right done of Refl -> RSBeta

-- | Complete validation of a Bin after observing its size and key.
validateBinTrace ::
    foreach
        (boolId :: Nat)
        (listId :: Nat)
        (mapId :: Nat)
        (size :: PrimLit)
        (tag :: Nat)
        (payload :: RTerm)
        (left :: RTerm)
        (right :: RTerm)
        (self :: RTerm)
        (done :: RTerm)
        (bs :: RTerm)
        (leftVal :: RTerm)
        (rightVal :: RTerm) ->
    BitsValidation boolId listId payload bs ->
    ValidateUnder self left leftVal ->
    ValidateUnder self right rightVal ->
    RStepsTo
        (RApp (RApp (validateBits boolId listId) payload) (afterPayload boolId mapId size tag left right self done))
        (RApp done (bin boolId mapId size tag bs leftVal rightVal))
validateBinTrace boolId listId mapId size tag payload left right self done bs leftVal rightVal bits runLeft runRight =
    starTrans (validateBitsTrace boolId listId payload (afterPayload boolId mapId size tag left right self done) bits)
        $ StarStep (enterLeft boolId mapId size tag left right self done bs)
        $ starTrans (runLeft (afterLeft boolId mapId size tag bs right self done))
        $ StarStep (enterRight boolId mapId size tag bs right self done leftVal)
        $ starTrans (runRight (afterRight boolId mapId size tag bs leftVal done))
        $ StarStep (returnBin boolId mapId size tag bs leftVal done rightVal) StarRefl

-- | The opening steps of a validator applied to a map that reaches Tip.
type TipPrelude :: Nat -> RTerm -> Type
type TipPrelude mapId self =
    foreach (input :: RTerm) (done :: RTerm) ->
    RStepsTo input (tip mapId) ->
    RStepsTo (RApp (RApp self input) done) (RApp done (tip mapId))

-- | The opening steps through the worker's size binding and key match.
type BinPrelude :: Nat -> Nat -> Nat -> RTerm -> Type
type BinPrelude boolId listId mapId self =
    foreach
        (size :: PrimLit)
        (tag :: Nat)
        (input :: RTerm)
        (done :: RTerm)
        (key :: RTerm)
        (payload :: RTerm)
        (left :: RTerm)
        (right :: RTerm) ->
    RStepsTo input (mapBin mapId size key payload left right) ->
    BitResult boolId key tag ->
    RStepsTo
        (RApp (RApp self input) done)
        (RApp (RApp (validateBits boolId listId) payload) (afterPayload boolId mapId size tag left right self done))

-- | Compose the opening steps with the exact field checks on each subtree.
validateMapTrace ::
    foreach (boolId :: Nat) (listId :: Nat) (mapId :: Nat) (self :: RTerm) (input :: RTerm) ->
    TipPrelude mapId self ->
    BinPrelude boolId listId mapId self ->
    MapValidation boolId listId mapId input rebuilt ->
    ValidateUnder self input rebuilt
validateMapTrace _ _ _ _ input openTip _ (ValidTip trace) =
    \done -> openTip input done trace
validateMapTrace boolId listId mapId self input openTip openBin (ValidBin size tag key payload left right bs leftVal rightVal trace keyBit bits leftProof rightProof) =
    \done ->
        starTrans (openBin size tag input done key payload left right trace keyBit) $
            validateBinTrace
                boolId
                listId
                mapId
                size
                tag
                payload
                left
                right
                self
                done
                bs
                leftVal
                rightVal
                bits
                (validateMapTrace boolId listId mapId self left openTip openBin leftProof)
                (validateMapTrace boolId listId mapId self right openTip openBin rightProof)
