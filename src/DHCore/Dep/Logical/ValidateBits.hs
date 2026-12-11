{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Validation of a Boolean list before a logical continuation.
module DHCore.Dep.Logical.ValidateBits (
    BitResult (..),
    BitsValidation (..),
    bit (..),
    nil (..),
    cons (..),
    liftCase,
    validateBits (..),
    rebuiltBit,
    rebuiltBits,
    validateBitsTrace,
    bottomBitNoValue,
    bottomTailNoValue,
    cancelTwo,
    cancelThree,
    weaken (..),
    cancelWeakening,
    afterPrefix,
) where

import DHCore.Dep.EraseThm.RuntimeLemmas (shiftSubstRTerm, substShiftRTerm)
import DHCore.Dep.EraseThm.Step (Absurd, RStep (..), RStepsTo, RTerm (..), RValue, rStepUnique, rValueNoStep, shiftRTerm (..), substRTerm (..))
import DHCore.Dep.Sig (Lookup (..))
import DHCore.Dep.StrictFields (FieldsReady (..), LazySlot (..))
import DHCore.Dep.Syntax (SlotTag (TagTm))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (LE (LEZero))
import Data.Relation.Rewriting.Dependent (Star (..), starTrans)
import Data.Type.Equality ((:~:) (Refl))

{- Note [The list validator's continuation]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A nil calls the continuation with nil. A cons first selects a Boolean
constructor from its head, then validates the tail. The tail
continuation adds the selected Boolean to the rebuilt tail. Thus the
recursive calls stay on the reduction path even when the final
continuation ignores its argument.
-}

-- | A Boolean constructor in the erased runtime.
bit :: Nat -> Nat -> RTerm
bit boolId tag = RCon boolId tag [] []

-- | The nil constructor.
nil :: Nat -> RTerm
nil listId = RCon listId Zero [] []

-- | The cons constructor, with two lazy term fields.
cons :: Nat -> RTerm -> RTerm -> RTerm
cons listId hd tl = RCon listId (Succ Zero) [TagTm, TagTm] [hd, tl]

-- | The selected head constructor and its demand trace.
type BitResult :: Nat -> RTerm -> Nat -> Type
data BitResult boolId hd tag where
    FalseBit :: RStepsTo hd (bit boolId Zero) -> BitResult boolId hd Zero
    TrueBit :: RStepsTo hd (bit boolId (Succ Zero)) -> BitResult boolId hd (Succ Zero)

-- | Finite validation checks every cell and head and reconstructs the same list.
type BitsValidation :: Nat -> Nat -> RTerm -> RTerm -> Type
data BitsValidation boolId listId input rebuilt where
    ValidNil :: RStepsTo input (nil listId) -> BitsValidation boolId listId input (nil listId)
    ValidCons ::
        forall {boolId} {listId} {input} {rebuilt} {tag}.
        foreach (hd :: RTerm) (tl :: RTerm) (rest :: RTerm) ->
        (rebuilt ~ cons listId (bit boolId tag) rest) =>
        RStepsTo input (cons listId hd tl) ->
        BitResult boolId hd tag ->
        BitsValidation boolId listId tl rest ->
        BitsValidation boolId listId input rebuilt

-- | Revalidating the selected Boolean uses no further steps.
rebuiltBit :: BitResult boolId hd tag -> BitResult boolId (bit boolId tag) tag
rebuiltBit (FalseBit _) = FalseBit StarRefl
rebuiltBit (TrueBit _) = TrueBit StarRefl

-- | The finite rebuilt list requires no additional demand in any field.
rebuiltBits ::
    foreach (boolId :: Nat) (listId :: Nat) ->
    BitsValidation boolId listId input rebuilt ->
    BitsValidation boolId listId rebuilt rebuilt
rebuiltBits _ _ (ValidNil _) = ValidNil StarRefl
rebuiltBits boolId listId (ValidCons _ _ rest _ hd tl) = case hd of
    FalseBit _ -> ValidCons (bit boolId Zero) rest rest StarRefl (rebuiltBit hd) (rebuiltBits boolId listId tl)
    TrueBit _ -> ValidCons (bit boolId (Succ Zero)) rest rest StarRefl (rebuiltBit hd) (rebuiltBits boolId listId tl)

-- | The tail continuation reconstructs the cons before calling its parent.
prependBit :: Nat -> Nat -> Nat -> RTerm -> RTerm
prependBit boolId listId tag done =
    RLam (RApp (shiftRTerm Zero done) (cons listId (bit boolId tag) (RVar Zero)))

-- | The recursive validator from the ordinary CPS list source.
validateBits :: Nat -> Nat -> RTerm
validateBits boolId listId =
    RFix (RLam (RLam (bitsCase boolId listId (RVar (Succ Zero)) (RVar (Succ (Succ Zero))) (RVar Zero))))

-- | The body of one validation call.
bitsCase :: Nat -> Nat -> RTerm -> RTerm -> RTerm -> RTerm
bitsCase boolId listId input self done =
    RCase
        input
        [ RApp done (nil listId)
        , RLam
            ( RLam
                ( bitCase
                    boolId
                    listId
                    (RVar (Succ Zero))
                    (RVar Zero)
                    (shiftRTerm Zero (shiftRTerm Zero self))
                    (shiftRTerm Zero (shiftRTerm Zero done))
                )
            )
        ]

-- | The cons branch demands the head before its recursive call.
bitCase :: Nat -> Nat -> RTerm -> RTerm -> RTerm -> RTerm -> RTerm
bitCase boolId listId hd tl self done =
    RCase
        hd
        [ RApp (RApp self tl) (prependBit boolId listId Zero done)
        , RApp (RApp self tl) (prependBit boolId listId (Succ Zero) done)
        ]

-- | Unfold the fix and apply the input and continuation.
unfold ::
    forall boolId listId.
    foreach (input :: RTerm) (done :: RTerm) ->
    RStepsTo
        (RApp (RApp (validateBits boolId listId) input) done)
        (bitsCase boolId listId input (validateBits boolId listId) done)
unfold input done = case substShiftRTerm Zero done input of
    Refl -> StarStep (RSAppL (RSAppL RSFix)) (StarStep (RSAppL RSBeta) (StarStep RSBeta StarRefl))

-- | Substitution under one additional binder cancels weakening.
cancelTwo ::
    foreach (arg :: RTerm) (term :: RTerm) ->
    substRTerm (Succ Zero) (shiftRTerm Zero arg) (shiftRTerm Zero (shiftRTerm Zero term)) :~: shiftRTerm Zero term
cancelTwo arg term = case shiftSubstRTerm Zero Zero LEZero arg (shiftRTerm Zero term) of
    Refl -> case substShiftRTerm Zero arg term of Refl -> Refl

-- | Substitution under two additional binders cancels weakening.
cancelThree ::
    foreach (arg :: RTerm) (term :: RTerm) ->
    substRTerm (Succ (Succ Zero)) (shiftRTerm Zero (shiftRTerm Zero arg)) (shiftRTerm Zero (shiftRTerm Zero (shiftRTerm Zero term)))
        :~: shiftRTerm Zero (shiftRTerm Zero term)
cancelThree arg term = case shiftSubstRTerm Zero (Succ Zero) LEZero (shiftRTerm Zero arg) (shiftRTerm Zero (shiftRTerm Zero term)) of
    Refl -> case cancelTwo arg term of Refl -> Refl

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

-- | A ready cons exposes the head case without evaluating the tail.
openCons ::
    foreach (boolId :: Nat) (listId :: Nat) (hd :: RTerm) (tl :: RTerm) (done :: RTerm) ->
    RStepsTo
        (bitsCase boolId listId (cons listId hd tl) (validateBits boolId listId) done)
        (bitCase boolId listId hd tl (validateBits boolId listId) done)
openCons _ _ hd tl done =
    case cancelThree hd done of
        Refl -> case cancelTwo tl done of
            Refl -> case substShiftRTerm Zero tl hd of
                Refl ->
                    StarStep (RSCase (ReadyLazy LazyTm (ReadyLazy LazyTm ReadyEnd)) (LThere LHere)) $
                        StarStep (RSAppL RSBeta) (StarStep RSBeta StarRefl)

-- | Lift all head steps beneath the Boolean case.
liftCase :: RStepsTo src dst -> RStepsTo (RCase src alts) (RCase dst alts)
liftCase StarRefl = StarRefl
liftCase (StarStep step rest) = StarStep (RSCaseScrut step) (liftCase rest)

-- | Reach the recursive tail call after validation of the head.
selectBit ::
    foreach (done :: RTerm) ->
    BitResult boolId hd tag ->
    RStepsTo
        (bitCase boolId listId hd tl (validateBits boolId listId) done)
        (RApp (RApp (validateBits boolId listId) tl) (prependBit boolId listId tag done))
selectBit _ (FalseBit trace) = starTrans (liftCase trace) (StarStep (RSCase ReadyEnd LHere) StarRefl)
selectBit _ (TrueBit trace) = starTrans (liftCase trace) (StarStep (RSCase ReadyEnd (LThere LHere)) StarRefl)

-- | The continuation receives the rebuilt list after every demand step.
validateBitsTrace ::
    foreach (boolId :: Nat) (listId :: Nat) (input :: RTerm) (done :: RTerm) ->
    BitsValidation boolId listId input rebuilt ->
    RStepsTo (RApp (RApp (validateBits boolId listId) input) done) (RApp done rebuilt)
validateBitsTrace _ _ input done (ValidNil trace) =
    starTrans (unfold input done) (starTrans (liftCase trace) (StarStep (RSCase ReadyEnd LHere) StarRefl))
validateBitsTrace boolId listId input done (ValidCons hd tl rest trace headBit tailBits) =
    starTrans (unfold input done) $
        starTrans (liftCase trace) $
            starTrans (openCons boolId listId hd tl done) $
                starTrans (selectBit done headBit) $
                    case headBit of
                        FalseBit _ -> finish Zero
                        TrueBit _ -> finish (Succ Zero)
  where
    finish ::
        foreach (tag :: Nat) ->
        RStepsTo
            (RApp (RApp (validateBits boolId listId) tl) (prependBit boolId listId tag done))
            (RApp done (cons listId (bit boolId tag) rest))
    finish tag = case substShiftRTerm Zero rest done of
        Refl -> starTrans (validateBitsTrace boolId listId tl (prependBit boolId listId tag done) tailBits) (StarStep RSBeta StarRefl)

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

-- | The demanded prefix and a subsequent self-step preclude a value.
cannotFinish ::
    RStep target target ->
    RStepsTo source target ->
    RStepsTo source result ->
    RValue result ->
    Absurd
cannotFinish loop StarRefl StarRefl value = rValueNoStep value loop
cannotFinish loop StarRefl (StarStep step rest) value = case rStepUnique step loop of
    Refl -> cannotFinish loop StarRefl rest value
cannotFinish _ (StarStep next _) StarRefl value = rValueNoStep value next
cannotFinish loop (StarStep expected more) (StarStep step rest) value = case rStepUnique step expected of
    Refl -> cannotFinish loop more rest value

-- | A recursive suspension used as the demanded head or tail of the list.
bottom :: RTerm
bottom = RFix (RVar Zero)

-- | A bottom in a present cons cell prevents the final continuation.
bottomBitNoValue ::
    foreach (boolId :: Nat) (listId :: Nat) (tl :: RTerm) (done :: RTerm) ->
    RStepsTo (RApp (RApp (validateBits boolId listId) (cons listId bottom tl)) done) result ->
    RValue result ->
    Absurd
bottomBitNoValue boolId listId tl done =
    cannotFinish (RSCaseScrut RSFix) $
        starTrans (unfold (cons listId bottom tl) done) (openCons boolId listId bottom tl done)

-- | A finite head does not let the validator skip a bottom tail.
bottomTailNoValue ::
    foreach (boolId :: Nat) (listId :: Nat) (done :: RTerm) ->
    RStepsTo (RApp (RApp (validateBits boolId listId) (cons listId (bit boolId (Succ Zero)) bottom)) done) result ->
    RValue result ->
    Absurd
bottomTailNoValue boolId listId done =
    let hd = bit boolId (Succ Zero)
     in cannotFinish (RSCaseScrut RSFix)
            $ starTrans (unfold (cons listId hd bottom) done)
            $ starTrans (openCons boolId listId hd bottom done)
            $ starTrans (selectBit done (TrueBit StarRefl))
            $ unfold bottom (prependBit boolId listId (Succ Zero) done)
