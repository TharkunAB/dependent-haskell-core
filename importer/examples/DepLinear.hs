{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE LinearTypes #-}
{-# LANGUAGE NoImplicitPrelude #-}

{- | Self-contained linear Dependent Haskell example exercising graded
multiplicities across vectors, regions, pools, linear state transformers,
budgets, session-typed channels, multiplicity polymorphism, and directed
sub-multiplicity weakening ('SubMultProv').
-}
module DepLinear (
    Unit (..),
    Nat (..),
    plus (..),
    Ur (..),
    LPair (..),
    LVec (..),
    Region (..),
    Handle (..),
    Pool (..),
    Lease (..),
    LTrans (..),
    Budget (..),
    Proto (..),
    Channel (..),
    idLin,
    idBoolLin,
    swapLin,
    dupUr,
    consumeUr,
    weakenLin,
    weakenBool,
    useWeakenedBool,
    applyMult,
    idMult,
    lHeadTail,
    lSnoc,
    lAppend,
    lMap,
    lZip,
    lUnzip,
    lReplicate,
    allocHandle,
    swapHandle,
    freeHandle,
    withRegion,
    checkoutPool,
    checkinPool,
    withPool,
    runLTrans,
    lReturn,
    lBind,
    lMapTrans,
    spendOne,
    splitBudget,
    mergeBudget,
    finishBudget,
    withBudget,
    sendChannel,
    ackChannel,
    closeChannel,
    withChannel,
    roundTripRegion,
    roundTripPool,
    roundTripBudget,
    roundTripChannel,
) where

import Data.Bool (Bool (..))
import Data.Kind (Type)
import GHC.Types (Multiplicity)

-- | Unit datatype.
data Unit = MkUnit

-- | Peano natural numbers.
data Nat = Z | S Nat

-- | Addition on Peano naturals.
plus :: Nat -> Nat -> Nat
plus Z n = n
plus (S m) n = S (plus m n)

-- | Unrestricted wrapper with a @Many@-multiplicity field.
data Ur (a :: Type) where
    MkUr :: a -> Ur a

-- | Strict linear pair.
data LPair (a :: Type) (b :: Type) where
    MkLPair :: a %1 -> b %1 -> LPair a b

-- | Length-indexed linear vector.
data LVec (a :: Type) (n :: Nat) where
    LNil :: LVec a Z
    LCons :: a %1 -> LVec a n %1 -> LVec a (S n)

-- | Linear identity.
idLin :: a %1 -> a
idLin x = x

-- | Monomorphic linear identity on 'Bool'.
idBoolLin :: Bool %1 -> Bool
idBoolLin b = b

-- | Swap components of a linear pair.
swapLin :: LPair a b %1 -> LPair b a
swapLin (MkLPair x y) = MkLPair y x

-- | Duplicate an unrestricted value inside 'Ur'.
dupUr :: Ur a %1 -> LPair (Ur a) (Ur a)
dupUr (MkUr x) = MkLPair (MkUr x) (MkUr x)

-- | Discard an unrestricted 'Ur' value while preserving a linear payload.
consumeUr :: Ur a %1 -> b %1 -> b
consumeUr (MkUr _) y = y

-- | Directed sub-multiplicity weakening (@One <= Many@) via GHC @SubMultProv@.
weakenLin :: (a %1 -> b) -> a -> b
weakenLin f x = f x

-- | Monomorphic directed sub-multiplicity weakening on 'Bool'.
weakenBool :: (Bool %1 -> Bool) -> Bool -> Bool
weakenBool f x = f x

-- | Apply 'weakenBool' to 'idBoolLin' to exercise @SubMultProv@ in Core.
useWeakenedBool :: Bool -> Bool
useWeakenedBool b = weakenBool idBoolLin b

-- | Multiplicity-polymorphic function application.
applyMult :: forall (m :: Multiplicity) (a :: Type) (b :: Type). (a %m -> b) %1 -> a %m -> b
applyMult f x = f x

-- | Multiplicity-polymorphic identity.
idMult :: forall (m :: Multiplicity) (a :: Type). a %m -> a
idMult x = x

-- | Split a non-empty linear vector into head and tail.
lHeadTail :: LVec a (S n) %1 -> LPair a (LVec a n)
lHeadTail (LCons x xs) = MkLPair x xs

-- | Append one linear element to the end of a linear vector.
lSnoc :: LVec a n %1 -> a %1 -> LVec a (plus n (S Z))
lSnoc LNil x = LCons x LNil
lSnoc (LCons y ys) x = LCons y (lSnoc ys x)

-- | Concatenate two linear vectors.
lAppend :: LVec a n %1 -> LVec a m %1 -> LVec a (plus n m)
lAppend LNil ys = ys
lAppend (LCons x xs) ys = LCons x (lAppend xs ys)

-- | Map a linear function over a linear vector.
lMap :: (a %1 -> b) -> LVec a n %1 -> LVec b n
lMap _ LNil = LNil
lMap f (LCons x xs) = LCons (f x) (lMap f xs)

-- | Zip two equal-length linear vectors into a linear vector of pairs.
lZip :: LVec a n %1 -> LVec b n %1 -> LVec (LPair a b) n
lZip LNil LNil = LNil
lZip (LCons x xs) (LCons y ys) = LCons (MkLPair x y) (lZip xs ys)

-- | Unzip a linear vector of pairs into a pair of linear vectors.
lUnzip :: LVec (LPair a b) n %1 -> LPair (LVec a n) (LVec b n)
lUnzip LNil = MkLPair LNil LNil
lUnzip (LCons (MkLPair x y) rest) = case lUnzip rest of
    MkLPair xs ys -> MkLPair (LCons x xs) (LCons y ys)

-- | Replicate an unrestricted payload into a length-indexed linear vector.
lReplicate :: foreach (n :: Nat) -> Ur a %1 -> LVec a n
lReplicate Z (MkUr _) = LNil
lReplicate (S k) (MkUr x) = LCons x (lReplicate k (MkUr x))

-- | Region token indexed by the number of live handles.
data Region (n :: Nat) where
    MkRegion :: Region n

-- | Linear handle owning one value inside a region.
data Handle (a :: Type) where
    MkHandle :: a %1 -> Handle a

-- | Allocate a linear handle in a region.
allocHandle :: Region n %1 -> a %1 -> LPair (Region (S n)) (Handle a)
allocHandle MkRegion x = MkLPair MkRegion (MkHandle x)

-- | Replace the value stored in a linear handle.
swapHandle :: Handle a %1 -> b %1 -> LPair a (Handle b)
swapHandle (MkHandle old) new = MkLPair old (MkHandle new)

-- | Free a linear handle and release its owned value.
freeHandle :: Region (S n) %1 -> Handle a %1 -> LPair (Region n) a
freeHandle MkRegion (MkHandle x) = MkLPair MkRegion x

-- | Run a linear region computation that frees every allocated handle.
withRegion :: (Region Z %1 -> LPair (Region Z) (Ur a)) %1 -> Ur a
withRegion k = case k MkRegion of
    MkLPair MkRegion res -> res

-- | Resource pool indexed by available and checked-out counts.
data Pool (avail :: Nat) (out :: Nat) where
    MkPool :: Pool avail out

-- | Linear lease token checked out from a pool.
data Lease where
    MkLease :: Lease

-- | Check out one lease from a non-empty pool.
checkoutPool :: Pool (S n) k %1 -> LPair (Pool n (S k)) Lease
checkoutPool MkPool = MkLPair MkPool MkLease

-- | Return a checked-out lease to its pool.
checkinPool :: Pool n (S k) %1 -> Lease %1 -> Pool (S n) k
checkinPool MkPool MkLease = MkPool

-- | Run a pool computation that returns all checked-out leases.
withPool :: foreach (n :: Nat) -> (Pool n Z %1 -> LPair (Pool n Z) (Ur a)) %1 -> Ur a
withPool _ k = case k MkPool of
    MkLPair MkPool res -> res

-- | Indexed linear state transformer newtype.
newtype LTrans (f :: k -> Type) (s1 :: k) (s2 :: k) (a :: Type) = MkLTrans (f s1 %1 -> LPair a (f s2))

-- | Run an indexed linear state transformer.
runLTrans :: LTrans f s1 s2 a %1 -> f s1 %1 -> LPair a (f s2)
runLTrans (MkLTrans g) st = g st

-- | Lift a linear value into 'LTrans'.
lReturn :: a %1 -> LTrans f s s a
lReturn x = MkLTrans (\st -> MkLPair x st)

-- | Sequence two indexed linear state transformers.
lBind :: LTrans f s1 s2 a %1 -> (a %1 -> LTrans f s2 s3 b) %1 -> LTrans f s1 s3 b
lBind (MkLTrans g) k = MkLTrans (\s1 -> case g s1 of MkLPair x s2 -> runLTrans (k x) s2)

-- | Map a linear function over the result of an 'LTrans'.
lMapTrans :: (a %1 -> b) %1 -> LTrans f s1 s2 a %1 -> LTrans f s1 s2 b
lMapTrans f (MkLTrans g) = MkLTrans (\s1 -> case g s1 of MkLPair x s2 -> MkLPair (f x) s2)

-- | Fuel-indexed linear budget token.
data Budget (n :: Nat) where
    MkBudget :: Budget n

-- | Spend one unit of budget.
spendOne :: Budget (S n) %1 -> Budget n
spendOne MkBudget = MkBudget

-- | Split a budget of size @plus m n@ into parts of size @m@ and @n@.
splitBudget :: foreach (m :: Nat) -> Budget (plus m n) %1 -> LPair (Budget m) (Budget n)
splitBudget _ MkBudget = MkLPair MkBudget MkBudget

-- | Merge two linear budgets.
mergeBudget :: Budget m %1 -> Budget n %1 -> Budget (plus m n)
mergeBudget MkBudget MkBudget = MkBudget

-- | Consume an exhausted budget.
finishBudget :: Budget Z %1 -> Unit
finishBudget MkBudget = MkUnit

-- | Run a computation that spends all @n@ units of its budget.
withBudget :: foreach (n :: Nat) -> (Budget n %1 -> LPair (Budget Z) (Ur a)) %1 -> Ur a
withBudget _ k = case k MkBudget of
    MkLPair MkBudget res -> res

-- | Session-type protocol states for a linear channel.
data Proto = PEmpty | PSend Proto | PAck Proto

-- | Linear channel indexed by its remaining session protocol.
data Channel (p :: Proto) where
    MkChannel :: Channel p

-- | Send one linear value on a channel in state 'PSend'.
sendChannel :: Channel (PSend p) %1 -> a %1 -> LPair (Channel p) a
sendChannel MkChannel x = MkLPair MkChannel x

-- | Receive an acknowledgement on a channel in state 'PAck'.
ackChannel :: Channel (PAck p) %1 -> Channel p
ackChannel MkChannel = MkChannel

-- | Close a channel in state 'PEmpty'.
closeChannel :: Channel PEmpty %1 -> Unit
closeChannel MkChannel = MkUnit

-- | Run a linear send-then-ack protocol to completion.
withChannel :: (Channel (PSend (PAck PEmpty)) %1 -> LPair (Channel PEmpty) (Ur a)) %1 -> Ur a
withChannel k = case k MkChannel of
    MkLPair MkChannel res -> res

-- | End-to-end linear region round-trip.
roundTripRegion :: Bool -> Ur Bool
roundTripRegion b =
    withRegion
        ( \r0 ->
            case allocHandle r0 (MkUr b) of
                MkLPair r1 h1 -> case swapHandle h1 (MkUr False) of
                    MkLPair uOld h2 -> case freeHandle r1 h2 of
                        MkLPair r2 uNew -> MkLPair r2 (consumeUr uNew uOld)
        )

-- | End-to-end linear pool checkout and checkin round-trip.
roundTripPool :: Ur Bool
roundTripPool =
    withPool
        (S Z)
        ( \p0 ->
            case checkoutPool p0 of
                MkLPair p1 lease -> MkLPair (checkinPool p1 lease) (MkUr True)
        )

-- | End-to-end linear budget split, spend, merge, and finish round-trip.
roundTripBudget :: Ur Unit
roundTripBudget =
    withBudget
        (S (S Z))
        ( \b2 ->
            case splitBudget (S Z) b2 of
                MkLPair ba bb ->
                    let ba0 = spendOne ba
                        bb0 = spendOne bb
                     in MkLPair (mergeBudget ba0 bb0) (MkUr MkUnit)
        )

-- | End-to-end linear channel send, ack, and close round-trip.
roundTripChannel :: Bool -> Ur Bool
roundTripChannel b =
    withChannel
        ( \c0 ->
            case sendChannel c0 (MkUr b) of
                MkLPair c1 u -> MkLPair (ackChannel c1) u
        )
