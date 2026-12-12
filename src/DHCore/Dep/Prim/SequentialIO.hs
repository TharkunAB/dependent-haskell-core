{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Sequential character I/O with one register for the last character read.
module DHCore.Dep.Prim.SequentialIO (
    Event (..),
    ActionRun,
    EchoTrace,
    echoRun,
    echoTrace,
    EchoBody (..),
    CheckedEcho,
    checkEchoBody,
    StopReason (..),
    Request (..),
    ReadReply (..),
    WriteReply (..),
    EchoResult (..),
    EchoExecution (..),
    completedEchoAction,
    completedEchoTrace,
) where

import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Proxy (Proxy)
import GHC.List (List)

data Operand = LastRead | Literal Char
data Command = Get | Put Operand
data Event = Input Char | Output Char

-- | Resolve a write operand using the most recent read.
data Character (operand :: Operand) (latest :: Maybe Char) (c :: Char) where
    Recent :: Character 'LastRead ('Just c) c
    Constant :: Character ('Literal c) latest c

-- | A successful run relates a sequence of commands to its observable events.
data ActionRun (program :: List Command) (latest :: Maybe Char) (events :: List Event) where
    Done :: ActionRun [] latest []
    Read :: ActionRun rest ('Just c) events -> ActionRun ('Get ': rest) latest ('Input c ': events)
    Write :: Character operand latest c -> ActionRun rest latest events -> ActionRun ('Put operand ': rest) latest ('Output c ': events)

type Echo = ['Get, 'Put 'LastRead]

-- | The character written by a completed echo is the character read.
data EchoTrace events where
    EchoTrace :: EchoTrace ['Input c, 'Output c]

-- | Every possible input character admits this completed trace.
echoRun :: forall (c :: Char). Proxy c -> ActionRun Echo 'Nothing ['Input c, 'Output c]
echoRun _ = Read (Write Recent Done)

-- | Invert an arbitrary completed run of echo.
echoTrace :: ActionRun Echo 'Nothing events -> EchoTrace events
echoTrace (Read (Write Recent Done)) = EchoTrace

{- Note [State and character in the echo worker]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In the outer scope the state, write callback and read callback occupy
slots zero, one and two. The strict pair match adds the whole pair,
the state returned by the read, and the character. In its arm the
character and new state occupy slots zero and one. The write callback
is then at slot four. The arm does not use the pair or original state.
-}

-- | Scoped operands of the read and then the write under a strict pair match.
data EchoBody = ReadThenWrite Nat Nat Nat Nat Nat

-- | The read uses the input state. The write uses both fields of its result.
type CheckedEcho :: EchoBody -> Type
data CheckedEcho body where
    CheckedEcho ::
        CheckedEcho (ReadThenWrite (Succ (Succ Zero)) Zero (Succ (Succ (Succ (Succ Zero)))) Zero (Succ Zero))

-- | Validate the read callback, its input, and the three write operands.
checkEchoBody :: foreach (body :: EchoBody) -> Maybe (CheckedEcho body)
checkEchoBody (ReadThenWrite (Succ (Succ Zero)) Zero (Succ (Succ (Succ (Succ Zero)))) Zero (Succ Zero)) =
    Just CheckedEcho
checkEchoBody _ = Nothing

-- | Why an abstract request did not complete successfully.
data StopReason = Blocked | Failed

-- | The request that was reached.
data Request = ReadRequest | WriteRequest

-- | The outcome of reading at the input state.
data ReadReply = ReadStopped StopReason | ReadCharacter Nat Char

-- | The outcome of writing a character at the state returned by the read.
data WriteReply = WriteStopped StopReason | WroteCharacter Nat

-- | The phase and reason for a stop, or the state after successful completion.
data EchoResult = EchoStopped Request StopReason | EchoDone Nat

{- Note [Completed requests]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The read relation and write relation are separate premises for the
callbacks. Each event records one successful abstract request. A
failed write has no successful Output event. It can still have physical
effects, including buffered output or a partial write.
-}

-- | Run the checked worker under its two callback relations.
type EchoExecution ::
    EchoBody ->
    (Nat -> ReadReply -> Type) ->
    (Char -> Nat -> WriteReply -> Type) ->
    Nat ->
    EchoResult ->
    List Event ->
    Type
data EchoExecution body readContract writeContract initial result events where
    StopRead ::
        CheckedEcho body ->
        readContract initial (ReadStopped reason) ->
        EchoExecution body readContract writeContract initial (EchoStopped ReadRequest reason) []
    StopWrite ::
        CheckedEcho body ->
        readContract initial (ReadCharacter next c) ->
        writeContract c next (WriteStopped reason) ->
        EchoExecution body readContract writeContract initial (EchoStopped WriteRequest reason) ['Input c]
    CompleteEcho ::
        CheckedEcho body ->
        readContract initial (ReadCharacter next c) ->
        writeContract c next (WroteCharacter final) ->
        EchoExecution body readContract writeContract initial (EchoDone final) ['Input c, 'Output c]

-- | Extract the abstract read and write from any completed checked execution.
completedEchoAction ::
    EchoExecution body readContract writeContract initial (EchoDone final) events ->
    ActionRun Echo Nothing events
completedEchoAction (CompleteEcho _ _ _) = Read (Write Recent Done)

-- | A completed checked worker has the existing ordered, character-preserving trace.
completedEchoTrace ::
    EchoExecution body readContract writeContract initial (EchoDone final) events ->
    EchoTrace events
completedEchoTrace execution = echoTrace (completedEchoAction execution)
