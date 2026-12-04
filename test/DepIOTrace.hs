{-# LANGUAGE DataKinds #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeOperators #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Sequential character I/O with one register for the last character read.
module DepIOTrace (Event (..), ActionRun, EchoTrace, echoRun, echoTrace) where

import Data.Proxy (Proxy)

data Operand = LastRead | Literal Char
data Command = Get | Put Operand
data Event = Input Char | Output Char

-- | Resolve a write operand using the most recent read.
data Character (operand :: Operand) (latest :: Maybe Char) (c :: Char) where
    Recent :: Character 'LastRead ('Just c) c
    Constant :: Character ('Literal c) latest c

-- | A successful run relates a sequence of commands to its observable events.
data ActionRun (program :: [Command]) (latest :: Maybe Char) (events :: [Event]) where
    Done :: ActionRun '[] latest '[]
    Read :: ActionRun rest ('Just c) events -> ActionRun ('Get ': rest) latest ('Input c ': events)
    Write :: Character operand latest c -> ActionRun rest latest events -> ActionRun ('Put operand ': rest) latest ('Output c ': events)

type Echo = '[ 'Get, 'Put 'LastRead]

-- | The character written by a completed echo is the character read.
data EchoTrace events where
    EchoTrace :: EchoTrace '[ 'Input c, 'Output c]

-- | Every possible input character admits this completed trace.
echoRun :: forall (c :: Char). Proxy c -> ActionRun Echo 'Nothing '[ 'Input c, 'Output c]
echoRun _ = Read (Write Recent Done)

-- | Invert an arbitrary completed run of echo.
echoTrace :: ActionRun Echo 'Nothing events -> EchoTrace events
echoTrace (Read (Write Recent Done)) = EchoTrace
