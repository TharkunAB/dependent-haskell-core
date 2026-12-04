{-# LANGUAGE DependentTypes #-}

{- | Retained constructor telescopes for the second kernel (slice 4): an
equation after a retained field mentions the field, in the order of Pico
(thesis, chapter 5). The worker binds the coercion between the fields
(@dcTeleBndrs@), and a match binds it in the same place.
-}
module DepTele where

data Nat = Z | S Nat

data Tag (n :: Nat) = MkTag Bool

{- | GHC casts the visible function to the invisible type ('DepFunCo').
The kernel has one retained function type, so the cast checks.
-}
tagHidden :: forall. foreach (n :: Nat). Tag n
tagHidden @Z = MkTag True
tagHidden @(S _) = MkTag False

data Cmp (n :: Nat) where
    MkLt :: foreach (z :: Nat) -> (n ~ S z) => Bool -> Cmp n

mkOne :: Cmp (S Z)
mkOne = MkLt Z True

unLt :: Cmp n -> Bool
unLt (MkLt _ b) = b

oneB :: Bool
oneB = unLt mkOne

{- | A dependent record: the second field has the index of the retained
first field.
-}
data Sigma where
    MkSigma :: foreach (n :: Nat) -> Tag n -> Sigma

pairOne :: Sigma
pairOne = MkSigma (S Z) (MkTag True)

pairTag :: Sigma -> Bool
pairTag (MkSigma _ (MkTag b)) = b

pairB :: Bool
pairB = pairTag pairOne

{- | Two constructors over one index: at a successor the second is
impossible, and at zero the first (its contradictory equation sits
after its retained field) is. GHC omits the second alternative and
keeps a @patError@ alternative for the first. Its branch equation
contradicts the zero index. The kernel checks this in both modes.
-}
data C2 (n :: Nat) where
    MkSucc :: foreach (z :: Nat) -> (n ~ S z) => C2 n
    MkZero2 :: C2 Z

isSucc2 :: C2 (S Z) -> Bool
isSucc2 (MkSucc _) = True

isZero2 :: C2 Z -> Bool
isZero2 MkZero2 = True

anyLt :: Cmp n -> Bool
anyLt _ = True

{- | An existential binder after a retained field (flip 7 C1.2: a type
variable in @dcTeleBndrs@).
-}
data IxR where
    MkIxR :: foreach (n :: Nat) -> forall (i :: Nat). Tag n -> Tag i -> IxR

mkIxR :: IxR
mkIxR = MkIxR Z @Z (MkTag True) (MkTag False)

unIxR :: IxR -> Bool
unIxR (MkIxR _ (MkTag b) _) = b

ixB :: Bool
ixB = unIxR mkIxR

{- | An ordinary field before a retained field and an equation: exercises
shifting under 'ELam' in @DEFAULT@ and omitted alternatives.
-}
data BeforeR (n :: Nat) where
    MkBR :: Bool -> foreach (z :: Nat) -> (n ~ S z) => Tag z -> BeforeR n
    MkBRZ :: BeforeR Z
    MkBRZ2 :: BeforeR Z

anyBR :: forall (n :: Nat). BeforeR n -> Tag n -> Tag n
anyBR x t = case x of
    MkBRZ -> t
    _ -> t

onlyBRZ :: forall (n :: Nat). BeforeR Z -> Tag n -> Tag n
onlyBRZ x t = case x of
    MkBRZ -> t
    MkBRZ2 -> t
