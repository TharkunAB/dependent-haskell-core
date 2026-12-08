{-# LANGUAGE DependentTypes, NoListTuplePuns #-}

{- | Structural recursion on the result of an applied function field is
tracked only when the declared type of the field returns the datatype
itself. It is not tracked through a wrapper datatype whose field returns a
type parameter, and not through a callback that a map applies under a
lambda.

  * 'walkA' recurses on @f Base@, where @f@ is the field of the wrapper
    'Arr' and 'MuA' passes itself as the parameter @pb@. Reported
    unknown ("recursion does not decrease").
  * 'walkB' is the same recursion with the field inline in 'MuB'. Total.
  * 'walkC' / 'walkPosC': the field of 'Pos' returns 'Pos', and 'MuC' is
    reached through the parameter @self@. Total.
  * 'idMuC' passes itself as the @self@ callback to the total map
    'mapPosC', which applies the callback under the lambda of the 'PArr'
    case. Reported unknown.
  * 'idMuC2' / 'idPosC2' is the same map with direct mutual recursion.
    Total.

All five functions terminate: each recursive call is on a strict subterm
in the order of strictly positive inductive types, where @f x@ is a
subterm of @C f@ (Abel and Altenkirch, JFP 2002). The wrapper and the
callback forms are the shapes of a Kripke logical relation that keeps the
function predicate in one datatype with predicate parameters: a map that
changes the predicate environment of a whole data value (Slice 13b-2,
@DHCore.Dep.Logical.KripkeProbe@, which omits the map for this reason).

GHC.Tc.Gen.Totality.Subterm, Note [Higher-order structural subterms and
Acc], requires the declared field type to return a datatype in the same
strictly positive SCC. The field of 'Arr' returns the parameter @pb@.

Compiler: dependent-haskell f70e121ca1 (GHC 10.1.20261206).
Command: ghc -O0 -fno-code -ddump-totality KripkeHoDescentNotTracked.hs
-}
module KripkeHoDescentNotTracked where

import Data.Kind (Type)

data N = Z | S N

data Expr = EVar N | EApp Expr Expr

type Base :: Expr -> Type
data Base e where
    Base :: Base e

-- | A function predicate with the codomain predicate as a parameter.
type Arr :: (Expr -> Type) -> Expr -> Type
data Arr pb e where
    Arr :: (forall u. Base u -> pb (EApp e u)) -> Arr pb e

type MuA :: Expr -> Type
data MuA e where
    MuALeaf :: MuA e
    MuAArr :: Arr MuA e -> MuA e

walkA :: MuA e -> N
walkA MuALeaf = Z
walkA (MuAArr (Arr f)) = S (walkA (f Base))

type MuB :: Expr -> Type
data MuB e where
    MuBLeaf :: MuB e
    MuBArr :: (forall u. Base u -> MuB (EApp e u)) -> MuB e

walkB :: MuB e -> N
walkB MuBLeaf = Z
walkB (MuBArr f) = S (walkB (f Base))

-- | A field interpretation with a partially applied @self@.
type Pos :: (Expr -> Type) -> Expr -> Type
data Pos self e where
    PSelf :: self e -> Pos self e
    PArr :: (forall u. Base u -> Pos self (EApp e u)) -> Pos self e

type MuC :: Expr -> Type
data MuC e where
    MuCLeaf :: MuC e
    MuCNode :: Pos MuC e -> MuC e

walkC :: MuC e -> N
walkC MuCLeaf = Z
walkC (MuCNode p) = S (walkPosC p)

walkPosC :: Pos MuC e -> N
walkPosC (PSelf m) = walkC m
walkPosC (PArr f) = walkPosC (f Base)

mapPosC :: (forall x. s1 x -> s2 x) -> Pos s1 e -> Pos s2 e
mapPosC h (PSelf m) = PSelf (h m)
mapPosC h (PArr f) = PArr (\b -> mapPosC h (f b))

idMuC :: MuC e -> MuC e
idMuC MuCLeaf = MuCLeaf
idMuC (MuCNode p) = MuCNode (mapPosC (\x -> idMuC x) p)

idMuC2 :: MuC e -> MuC e
idMuC2 MuCLeaf = MuCLeaf
idMuC2 (MuCNode p) = MuCNode (idPosC2 p)

idPosC2 :: Pos MuC e -> Pos MuC e
idPosC2 (PSelf m) = PSelf (idMuC2 m)
idPosC2 (PArr f) = PArr (\b -> idPosC2 (f b))
