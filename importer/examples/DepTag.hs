{-# LANGUAGE DependentTypes #-}

{- | Dependent Core for the second kernel: a datatype with an index
parameter, retained arguments, retained matches with refinement coercions
and casts, dependent applications, an erased index variable, and recursion
through a retained argument. Each binding is in the subset of the importer
at -O0.
-}
module DepTag where

data Nat = Z | S Nat

data Tag (n :: Nat) = MkTag Bool

tag :: foreach (n :: Nat) -> Tag n
tag Z = MkTag True
tag (S _) = MkTag False

tagSucc :: foreach (n :: Nat) -> Tag (S n)
tagSucc n = tag (S n)

keep :: foreach (n :: Nat) -> Tag n -> Tag n
keep Z t = t
keep (S _) t = t

twice :: foreach (n :: Nat) -> Tag n
twice n = keep n (tag n)

-- | An erased index variable.
retag :: forall (n :: Nat). Tag n -> Tag n
retag (MkTag b) = MkTag b

-- | Recursion through a retained argument.
deep :: foreach (n :: Nat) -> Tag n
deep Z = MkTag True
deep (S m) = case deep m of
    MkTag b -> MkTag b

tagTwo :: Tag (S (S Z))
tagTwo = tag (S (S Z))

twiceOne :: Tag (S Z)
twiceOne = twice (S Z)

deepTwo :: Tag (S (S Z))
deepTwo = deep (S (S Z))

{- | A retained binder that GHC types with an ordinary arrow: the fork
compiles the match to an ordinary case.
-}
isZero :: foreach (n :: Nat) -> Bool
isZero Z = True
isZero (S _) = False
