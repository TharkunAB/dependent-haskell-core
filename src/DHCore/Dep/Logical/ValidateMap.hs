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
    mapValidator (..),
    validateConcreteMap,
    mapBottomBitNoValue,
    rebuiltMap,
    validateBinTrace,
) where

import DHCore.Dep.EraseThm.RuntimeLemmas (shiftSubstRTerm, substShiftRTerm)
import DHCore.Dep.EraseThm.Step (
    Absurd,
    RStep (..),
    RStepsTo,
    RTerm (..),
    RValue,
    rStepUnique,
    rValueNoStep,
    shiftRTerm (..),
    substRTerm (..),
 )
import DHCore.Dep.Logical.ValidateBits (BitResult (..), BitsValidation, bit (..), bottomBitNoValue, cancelThree, cancelTwo, rebuiltBit, rebuiltBits, validateBits (..), validateBitsTrace)
import DHCore.Dep.Sig (Lookup (..))
import DHCore.Dep.Step (Eq2 (..))
import DHCore.Dep.StrictFields (FieldsReady (..), LazySlot (..))
import DHCore.Dep.Syntax (PrimLit, SlotTag (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (LE (LEZero))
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
bin boolId mapId size tag payload left right = binWithSize boolId mapId (RLit size) tag payload left right

-- | Bin under a binder for the primitive size.
binWithSize :: Nat -> Nat -> RTerm -> Nat -> RTerm -> RTerm -> RTerm -> RTerm
binWithSize boolId mapId size tag payload left right =
    RCon mapId Zero [TagPrim, TagTm, TagTm, TagTm, TagTm] [size, bit boolId tag, payload, left, right]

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
afterRight :: Nat -> Nat -> RTerm -> Nat -> RTerm -> RTerm -> RTerm -> RTerm
afterRight boolId mapId size tag payload left done =
    RLam (RApp (shiftRTerm Zero done) (binWithSize boolId mapId (shiftRTerm Zero size) tag (shiftRTerm Zero payload) (shiftRTerm Zero left) (RVar Zero)))

-- | Start validation of the right subtree after the left subtree returns.
afterLeft :: Nat -> Nat -> RTerm -> Nat -> RTerm -> RTerm -> RTerm -> RTerm -> RTerm
afterLeft boolId mapId size tag payload right self done =
    RLam
        ( RApp
            (RApp (shiftRTerm Zero self) (shiftRTerm Zero right))
            (afterRight boolId mapId (shiftRTerm Zero size) tag (shiftRTerm Zero payload) (RVar Zero) (shiftRTerm Zero done))
        )

-- | Start validation of the left subtree after the payload returns.
afterPayload :: Nat -> Nat -> RTerm -> Nat -> RTerm -> RTerm -> RTerm -> RTerm -> RTerm
afterPayload boolId mapId size tag left right self done =
    RLam
        ( RApp
            (RApp (shiftRTerm Zero self) (shiftRTerm Zero left))
            (afterLeft boolId mapId (shiftRTerm Zero size) tag (RVar Zero) (shiftRTerm Zero right) (shiftRTerm Zero self) (shiftRTerm Zero done))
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
        (RApp (afterPayload boolId mapId (RLit size) tag left right self done) payload)
        (RApp (RApp self left) (afterLeft boolId mapId (RLit size) tag payload right self done))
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
        (RApp (afterLeft boolId mapId (RLit size) tag payload right self done) left)
        (RApp (RApp self right) (afterRight boolId mapId (RLit size) tag payload left done))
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
        (RApp (afterRight boolId mapId (RLit size) tag payload left done) right)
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
        (RApp (RApp (validateBits boolId listId) payload) (afterPayload boolId mapId (RLit size) tag left right self done))
        (RApp done (bin boolId mapId size tag bs leftVal rightVal))
validateBinTrace boolId listId mapId size tag payload left right self done bs leftVal rightVal bits runLeft runRight =
    starTrans (validateBitsTrace boolId listId payload (afterPayload boolId mapId (RLit size) tag left right self done) bits)
        $ StarStep (enterLeft boolId mapId size tag left right self done bs)
        $ starTrans (runLeft (afterLeft boolId mapId (RLit size) tag bs right self done))
        $ StarStep (enterRight boolId mapId size tag bs right self done leftVal)
        $ starTrans (runRight (afterRight boolId mapId (RLit size) tag bs leftVal done))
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
        (RApp (RApp (validateBits boolId listId) payload) (afterPayload boolId mapId (RLit size) tag left right self done))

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

-- | Shift across several newly introduced runtime binders.
weaken :: Nat -> RTerm -> RTerm
weaken Zero e = e
weaken (Succ n) e = shiftRTerm Zero (weaken n e)

-- | Cancel the substitution of one unused binder under several binders.
cancelWeakening ::
    foreach (n :: Nat) (arg :: RTerm) (e :: RTerm) ->
    substRTerm n (weaken n arg) (weaken (Succ n) e) :~: weaken n e
cancelWeakening Zero arg e = substShiftRTerm Zero arg e
cancelWeakening (Succ n) arg e =
    case shiftSubstRTerm Zero n LEZero (weaken n arg) (weaken (Succ n) e) of
        Refl -> case cancelWeakening n arg e of Refl -> Refl

-- | Inspect the key and start validation of the payload.
keyCase :: Nat -> Nat -> Nat -> RTerm -> RTerm -> RTerm -> RTerm -> RTerm -> RTerm -> RTerm -> RTerm
keyCase boolId listId mapId size key payload left right self done =
    RCase
        key
        [ RApp (RApp (validateBits boolId listId) payload) (afterPayload boolId mapId size Zero left right self done)
        , RApp (RApp (validateBits boolId listId) payload) (afterPayload boolId mapId size (Succ Zero) left right self done)
        ]

-- | Force the known primitive field before using its literal in the key arms.
unpackSize :: Nat -> Nat -> Nat -> RTerm -> RTerm -> RTerm -> RTerm -> RTerm -> RTerm -> RTerm -> RTerm
unpackSize boolId listId mapId sizeThunk key payload left right self done =
    RCaseLit
        (RApp sizeThunk RAbsurd)
        []
        []
        ( keyCase
            boolId
            listId
            mapId
            (RVar Zero)
            (shiftRTerm Zero key)
            (shiftRTerm Zero payload)
            (shiftRTerm Zero left)
            (shiftRTerm Zero right)
            (shiftRTerm Zero self)
            (shiftRTerm Zero done)
        )

-- | The dispatch on the map. The Bin arm receives the five worker fields.
mapCase :: Nat -> Nat -> Nat -> RTerm -> RTerm -> RTerm -> RTerm
mapCase boolId listId mapId input self done =
    RCase
        input
        [ RLam
            ( RLam
                ( RLam
                    ( RLam
                        ( RLam
                            ( unpackSize
                                boolId
                                listId
                                mapId
                                (RVar (Succ (Succ (Succ (Succ Zero)))))
                                (RVar (Succ (Succ (Succ Zero))))
                                (RVar (Succ (Succ Zero)))
                                (RVar (Succ Zero))
                                (RVar Zero)
                                (weaken (Succ (Succ (Succ (Succ (Succ Zero))))) self)
                                (weaken (Succ (Succ (Succ (Succ (Succ Zero))))) done)
                            )
                        )
                    )
                )
            )
        , RApp done (tip mapId)
        ]

-- | A recursive erased Map validator with an explicit size thunk binding.
mapValidator :: Nat -> Nat -> Nat -> RTerm
mapValidator boolId listId mapId =
    RFix
        ( RLam
            ( RLam
                ( mapCase
                    boolId
                    listId
                    mapId
                    (RVar (Succ Zero))
                    (RVar (Succ (Succ Zero)))
                    (RVar Zero)
                )
            )
        )

-- | Unfold a validation call to its outer map case.
{-# NOINLINE unfoldMap #-}
unfoldMap ::
    foreach (boolId :: Nat) (listId :: Nat) (mapId :: Nat) (input :: RTerm) (done :: RTerm) ->
    RStepsTo
        (RApp (RApp (mapValidator boolId listId mapId) input) done)
        (mapCase boolId listId mapId input (mapValidator boolId listId mapId) done)
unfoldMap _ _ _ input done = case substShiftRTerm Zero done input of
    Refl -> StarStep (RSAppL (RSAppL RSFix)) (StarStep (RSAppL RSBeta) (StarStep RSBeta StarRefl))

-- | Step within the map or Boolean scrutinee.
liftCase :: RStepsTo src dst -> RStepsTo (RCase src alts) (RCase dst alts)
liftCase StarRefl = StarRefl
liftCase (StarStep step rest) = StarStep (RSCaseScrut step) (liftCase rest)

-- | The empty map reaches the continuation immediately after matching.
{-# NOINLINE openTip #-}
openTip ::
    foreach (boolId :: Nat) (listId :: Nat) (mapId :: Nat) ->
    TipPrelude mapId (mapValidator boolId listId mapId)
openTip boolId listId mapId input done trace =
    starTrans (unfoldMap boolId listId mapId input done)
        $ starTrans (liftCase trace)
        $ StarStep (RSCase ReadyEnd (LThere LHere)) StarRefl

-- | Closing one field eliminates one weakening at the two recursive uses.
cancelSelf ::
    foreach (n :: Nat) (arg :: RTerm) (self :: RTerm) ->
    Eq2
        (substRTerm n (weaken n arg) (weaken (Succ n) self))
        (weaken n self)
        (substRTerm (Succ n) (weaken (Succ n) arg) (weaken (Succ (Succ n)) self))
        (weaken (Succ n) self)
cancelSelf n arg self =
    Eq2 (cancelWeakening n arg self) (cancelWeakening (Succ n) arg self)

-- | Match a ready Bin and apply its five arguments in worker slot order.
{-# NOINLINE applyBinWorker #-}
applyBinWorker ::
    foreach
        (boolId :: Nat)
        (listId :: Nat)
        (mapId :: Nat)
        (size :: PrimLit)
        (key :: RTerm)
        (payload :: RTerm)
        (left :: RTerm)
        (right :: RTerm)
        (self :: RTerm)
        (done :: RTerm) ->
    RStepsTo
        (mapCase boolId listId mapId (mapBin mapId size key payload left right) self done)
        (unpackSize boolId listId mapId (RLam (RLit size)) key payload left right self done)
applyBinWorker _ _ _ size key payload left right self done =
    let one = Succ Zero
        two = Succ one
        three = Succ two
        four = Succ three
        five = Succ four
        six = Succ five
        seven = Succ six
        eight = Succ seven
        ready = ReadyPrim (ReadyLazy LazyTm (ReadyLazy LazyTm (ReadyLazy LazyTm (ReadyLazy LazyTm ReadyEnd))))
     in case cancelSelf six (RLam (RLit size)) self of
            Eq2 Refl Refl -> case cancelSelf five key self of
                Eq2 Refl Refl -> case cancelSelf four payload self of
                    Eq2 Refl Refl -> case cancelSelf three left self of
                        Eq2 Refl Refl -> case cancelSelf two right self of
                            Eq2 Refl Refl -> case cancelWeakening eight (RLam (RLit size)) done of
                                Refl -> case cancelWeakening seven key done of
                                    Refl -> case cancelWeakening six payload done of
                                        Refl -> case cancelWeakening five left done of
                                            Refl -> case cancelWeakening four right done of
                                                Refl -> case cancelWeakening three payload key of
                                                    Refl -> case cancelWeakening two left key of
                                                        Refl -> case cancelWeakening one right key of
                                                            Refl -> case cancelWeakening two left payload of
                                                                Refl -> case cancelWeakening one right payload of
                                                                    Refl -> case cancelWeakening two right left of
                                                                        Refl ->
                                                                            StarStep (RSCase ready LHere)
                                                                                $ StarStep (RSAppL (RSAppL (RSAppL (RSAppL RSBeta))))
                                                                                $ StarStep (RSAppL (RSAppL (RSAppL RSBeta)))
                                                                                $ StarStep (RSAppL (RSAppL RSBeta))
                                                                                $ StarStep (RSAppL RSBeta)
                                                                                $ StarStep RSBeta StarRefl

-- | The kernel gives the primitive size field to the arm as a literal thunk.
{-# NOINLINE bindSize #-}
bindSize ::
    foreach
        (boolId :: Nat)
        (listId :: Nat)
        (mapId :: Nat)
        (size :: PrimLit)
        (key :: RTerm)
        (payload :: RTerm)
        (left :: RTerm)
        (right :: RTerm)
        (self :: RTerm)
        (done :: RTerm) ->
    RStepsTo
        (unpackSize boolId listId mapId (RLam (RLit size)) key payload left right self done)
        (keyCase boolId listId mapId (RLit size) key payload left right self done)
bindSize _ _ _ size key payload left right self done =
    case cancelSelf (Succ Zero) (RLit size) self of
        Eq2 Refl Refl -> case substShiftRTerm Zero (RLit size) key of
            Refl -> case substShiftRTerm Zero (RLit size) payload of
                Refl -> case cancelTwo (RLit size) left of
                    Refl -> case cancelThree (RLit size) right of
                        Refl -> case cancelWeakening (Succ (Succ (Succ Zero))) (RLit size) done of
                            Refl -> StarStep (RSCaseLitScrut RSBeta) (StarStep RSLitCase StarRefl)

-- | In the concrete kernel term, a ready Bin reaches its payload validator.
{-# NOINLINE openBin #-}
openBin ::
    foreach (boolId :: Nat) (listId :: Nat) (mapId :: Nat) ->
    BinPrelude boolId listId mapId (mapValidator boolId listId mapId)
openBin boolId listId mapId size _ input done key payload left right trace keyBit =
    starTrans (unfoldMap boolId listId mapId input done) $
        starTrans (liftCase trace) $
            starTrans (applyBinWorker boolId listId mapId size key payload left right (mapValidator boolId listId mapId) done) $
                starTrans (bindSize boolId listId mapId size key payload left right (mapValidator boolId listId mapId) done) $
                    case keyBit of
                        FalseBit traceBit -> starTrans (liftCase traceBit) (StarStep (RSCase ReadyEnd LHere) StarRefl)
                        TrueBit traceBit -> starTrans (liftCase traceBit) (StarStep (RSCase ReadyEnd (LThere LHere)) StarRefl)

-- | The concrete validator calls its continuation on the reconstructed map.
validateConcreteMap ::
    foreach (boolId :: Nat) (listId :: Nat) (mapId :: Nat) (input :: RTerm) ->
    MapValidation boolId listId mapId input rebuilt ->
    ValidateUnder (mapValidator boolId listId mapId) input rebuilt
validateConcreteMap boolId listId mapId input =
    validateMapTrace
        boolId
        listId
        mapId
        (mapValidator boolId listId mapId)
        input
        (openTip boolId listId mapId)
        (openBin boolId listId mapId)

-- | A trace to a value must follow the unique preceding steps.
afterPrefix ::
    (RStepsTo target result -> RValue result -> Absurd) ->
    RStepsTo source target ->
    RStepsTo source result ->
    RValue result ->
    Absurd
afterPrefix blocked StarRefl trace value = blocked trace value
afterPrefix _ (StarStep expected _) StarRefl value = rValueNoStep value expected
afterPrefix blocked (StarStep expected next) (StarStep actual rest) value = case rStepUnique actual expected of
    Refl -> afterPrefix blocked next rest value

-- | A ready list cell with a divergent element.
bottomPayload :: Nat -> RTerm -> RTerm
bottomPayload listId tl = RCon listId (Succ Zero) [TagTm, TagTm] [RFix (RVar Zero), tl]

-- | A ready map with a bottom list element cannot reach the continuation.
mapBottomBitNoValue ::
    foreach
        (boolId :: Nat)
        (listId :: Nat)
        (mapId :: Nat)
        (size :: PrimLit)
        (tag :: Nat)
        (key :: RTerm)
        (tl :: RTerm)
        (left :: RTerm)
        (right :: RTerm)
        (done :: RTerm) ->
    BitResult boolId key tag ->
    RStepsTo
        (RApp (RApp (mapValidator boolId listId mapId) (mapBin mapId size key (bottomPayload listId tl) left right)) done)
        result ->
    RValue result ->
    Absurd
mapBottomBitNoValue boolId listId mapId size tag key tl left right done reachedKey =
    let payload = bottomPayload listId tl
        input = mapBin mapId size key payload left right
        receivePayload = afterPayload boolId mapId (RLit size) tag left right (mapValidator boolId listId mapId) done
     in afterPrefix
            (bottomBitNoValue boolId listId tl receivePayload)
            (openBin boolId listId mapId size tag input done key payload left right StarRefl reachedKey)
