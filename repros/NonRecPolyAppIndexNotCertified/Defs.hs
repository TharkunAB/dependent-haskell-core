{-# LANGUAGE DependentTypes, NoListTuplePuns #-}

-- A non-recursive function whose argument is a polymorphic datatype applied
-- to a Nat-indexed type (Maybe (Fin n)) gets no source table in its
-- interface, even for the identity function. The identical function on
-- Maybe a or on a specialized MaybeFin n gets a source table.
--
-- Expected: Client.hs compiles (okPoly, okMF, badId and badSucc succeed).
-- Actual:   okPoly and okMF compile; badId and badSucc fail with GHC-83865
--           (both at -O0 and at -O2).
module Defs (
    Nat (..),
    Fin (..),
    MaybeFin (..),
    maybeId (..),
    maybeFinSuccMF (..),
    maybeFinId (..),
    maybeFinSucc (..),
) where

data Nat = Z | S Nat

data Fin (n :: Nat) where
    FZ :: Fin (S n)
    FS :: Fin n -> Fin (S n)

data MaybeFin (n :: Nat) where
    MFNone :: MaybeFin n
    MFJust :: Fin n -> MaybeFin n

-- Control 1: polymorphic Maybe a (certified).
maybeId :: Maybe a -> Maybe a
maybeId Nothing = Nothing
maybeId (Just x) = Just x

-- Control 2: specialized indexed MaybeFin n (certified).
maybeFinSuccMF :: MaybeFin n -> MaybeFin (S n)
maybeFinSuccMF MFNone = MFNone
maybeFinSuccMF (MFJust x) = MFJust (FS x)

-- Bug 1: non-recursive identity on Maybe (Fin n) (not certified).
maybeFinId :: Maybe (Fin n) -> Maybe (Fin n)
maybeFinId Nothing = Nothing
maybeFinId (Just x) = Just x

-- Bug 2: non-recursive index shift on Maybe (Fin n) (not certified).
maybeFinSucc :: Maybe (Fin n) -> Maybe (Fin (S n))
maybeFinSucc Nothing = Nothing
maybeFinSucc (Just x) = Just (FS x)
