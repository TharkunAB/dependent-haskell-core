{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Validation of the rows supplied to the sequence builder.
module DHCore.Dep.Logical.ValidateRows (
    RowsValidation (..),
    RowsBottom (..),
    validateRows (..),
    validateRowsTrace,
    rowsBottomNoValue,
) where

import DHCore.Dep.EraseThm.RuntimeLemmas (substShiftRTerm)
import DHCore.Dep.EraseThm.Step (Absurd, RStep (..), RStepsTo, RTerm (..), RValue, shiftRTerm (..))
import DHCore.Dep.Logical.ValidateBits (BitsValidation, afterPrefix, bit (..), bottomTailNoValue, cancelThree, cancelTwo, cancelWeakening, cons (..), liftCase, nil (..), validateBits (..), validateBitsTrace, weaken (..))
import DHCore.Dep.Sig (Lookup (..))
import DHCore.Dep.StrictFields (FieldsReady (..), LazySlot (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..), starTrans)
import Data.Type.Equality ((:~:) (Refl))

-- | Each cons checks its row and the remaining rows before it calls the continuation.
type RowsValidation :: Nat -> Nat -> RTerm -> RTerm -> Type
data RowsValidation boolId listId input rebuilt where
    RowsNil :: RStepsTo input (nil listId) -> RowsValidation boolId listId input (nil listId)
    RowsCons ::
        forall {boolId} {listId} {input} {out}.
        foreach (row :: RTerm) (rest :: RTerm) (checked :: RTerm) (remaining :: RTerm) ->
        (out ~ cons listId checked remaining) =>
        RStepsTo input (cons listId row rest) ->
        BitsValidation boolId listId row checked ->
        RowsValidation boolId listId rest remaining ->
        RowsValidation boolId listId input out

-- | After checking the remaining rows, prepend the already checked row.
prependRow :: Nat -> RTerm -> RTerm -> RTerm
prependRow listId row done =
    RLam (RApp (shiftRTerm Zero done) (cons listId (shiftRTerm Zero row) (RVar Zero)))

-- | Checking one row continues by checking the remaining rows.
afterRow :: Nat -> RTerm -> RTerm -> RTerm -> RTerm
afterRow listId rest self done =
    RLam (RApp (RApp (shiftRTerm Zero self) (shiftRTerm Zero rest)) (prependRow listId (RVar Zero) (shiftRTerm Zero done)))

-- | Start validation on the row selected by the outer case.
rowCall :: Nat -> Nat -> RTerm -> RTerm -> RTerm -> RTerm -> RTerm
rowCall boolId listId row rest self done =
    RApp (RApp (validateBits boolId listId) row) (afterRow listId rest self done)

-- | The dispatch of the source CPS validator on its outer list.
rowsCase :: Nat -> Nat -> RTerm -> RTerm -> RTerm -> RTerm
rowsCase boolId listId input self done =
    RCase input
        [ RApp done (nil listId)
        , RLam (RLam (rowCall boolId listId (RVar (Succ Zero)) (RVar Zero) (weaken (Succ (Succ Zero)) self) (weaken (Succ (Succ Zero)) done)))
        ]

-- | The erased recursive row validator.
validateRows :: Nat -> Nat -> RTerm
validateRows boolId listId =
    RFix (RLam (RLam (rowsCase boolId listId (RVar (Succ Zero)) (RVar (Succ (Succ Zero))) (RVar Zero))))

-- | Unfold the validator at its supplied input and continuation.
unfoldRows ::
    forall boolId listId.
    foreach (input :: RTerm) (done :: RTerm) ->
    RStepsTo (RApp (RApp (validateRows boolId listId) input) done) (rowsCase boolId listId input (validateRows boolId listId) done)
unfoldRows input done = case substShiftRTerm Zero done input of
    Refl -> StarStep (RSAppL (RSAppL RSFix)) (StarStep (RSAppL RSBeta) (StarStep RSBeta StarRefl))

-- | Opening a ready cons starts the row validator before the tail call.
openRow ::
    foreach (boolId :: Nat) (listId :: Nat) (row :: RTerm) (rest :: RTerm) (self :: RTerm) (done :: RTerm) ->
    RStepsTo (rowsCase boolId listId (cons listId row rest) self done) (rowCall boolId listId row rest self done)
openRow _ _ row rest self done = case cancelThree row self of
    Refl -> case cancelWeakening (Succ (Succ (Succ Zero))) row done of
        Refl -> case cancelTwo rest self of
            Refl -> case cancelThree rest done of
                Refl -> case substShiftRTerm Zero rest row of
                    Refl ->
                        StarStep (RSCase (ReadyLazy LazyTm (ReadyLazy LazyTm ReadyEnd)) (LThere LHere)) $
                            StarStep (RSAppL RSBeta) (StarStep RSBeta StarRefl)

-- | The row continuation receives the reconstructed row and validates the tail.
enterRows ::
    foreach (listId :: Nat) (row :: RTerm) (rest :: RTerm) (self :: RTerm) (done :: RTerm) ->
    RStep (RApp (afterRow listId rest self done) row) (RApp (RApp self rest) (prependRow listId row done))
enterRows _ row rest self done = case substShiftRTerm Zero row self of
    Refl -> case substShiftRTerm Zero row rest of
        Refl -> case cancelTwo row done of
            Refl -> RSBeta

-- | The reconstructed row and tail reach the original continuation in order.
validateRowsTrace ::
    foreach (boolId :: Nat) (listId :: Nat) (input :: RTerm) (done :: RTerm) ->
    RowsValidation boolId listId input rebuilt ->
    RStepsTo (RApp (RApp (validateRows boolId listId) input) done) (RApp done rebuilt)
validateRowsTrace _ _ input done (RowsNil trace) =
    starTrans (unfoldRows input done) (starTrans (liftCase trace) (StarStep (RSCase ReadyEnd LHere) StarRefl))
validateRowsTrace boolId listId input done (RowsCons row rest checked remaining trace headProof tailProof) =
    let self = validateRows boolId listId
     in starTrans (unfoldRows input done) $
            starTrans (liftCase trace) $
                starTrans (openRow boolId listId row rest self done) $
                    starTrans (validateBitsTrace boolId listId row (afterRow listId rest self done) headProof) $
                        StarStep (enterRows listId checked rest self done) $
                            starTrans (validateRowsTrace boolId listId rest (prependRow listId checked done) tailProof) $
                                case substShiftRTerm Zero remaining checked of
                                    Refl -> case substShiftRTerm Zero remaining done of
                                        Refl -> StarStep RSBeta StarRefl

-- | The bad row can follow any number of rows that validate successfully.
type RowsBottom :: Nat -> Nat -> RTerm -> Type
data RowsBottom boolId listId input where
    BadRow ::
        foreach (rest :: RTerm) ->
        RStepsTo input (cons listId (cons listId (bit boolId (Succ Zero)) (RFix (RVar Zero))) rest) ->
        RowsBottom boolId listId input
    LaterBadRow ::
        foreach (row :: RTerm) (rest :: RTerm) (checked :: RTerm) ->
        RStepsTo input (cons listId row rest) ->
        BitsValidation boolId listId row checked ->
        RowsBottom boolId listId rest ->
        RowsBottom boolId listId input

-- | The bad row prevents a result even when the final continuation ignores its input.
rowsBottomNoValue ::
    foreach (boolId :: Nat) (listId :: Nat) (input :: RTerm) (done :: RTerm) ->
    RowsBottom boolId listId input ->
    RStepsTo (RApp (RApp (validateRows boolId listId) input) done) result ->
    RValue result ->
    Absurd
rowsBottomNoValue boolId listId input done (BadRow rest trace) =
    let self = validateRows boolId listId
     in afterPrefix
            (bottomTailNoValue boolId listId (afterRow listId rest self done))
            ( starTrans (unfoldRows input done) $
                starTrans (liftCase trace) $
                    openRow boolId listId (cons listId (bit boolId (Succ Zero)) (RFix (RVar Zero))) rest self done
            )
rowsBottomNoValue boolId listId input done (LaterBadRow row rest checked trace headProof tailProof) =
    let self = validateRows boolId listId
        prefix =
            starTrans (unfoldRows input done) $
                starTrans (liftCase trace) $
                    starTrans (openRow boolId listId row rest self done) $
                        starTrans (validateBitsTrace boolId listId row (afterRow listId rest self done) headProof) $
                            StarStep (enterRows listId checked rest self done) StarRefl
     in afterPrefix (rowsBottomNoValue boolId listId rest (prependRow listId checked done) tailProof) prefix
