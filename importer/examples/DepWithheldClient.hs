{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}

{- | Client of "DepWithheldUp": exercises published reductions, -O2 CSE alias
unfolding (@plusV = plusW@), and -O2 inlined @D:T:plusW@ casts from 'ownUse'.
-}
module DepWithheldClient (
    stuck,
    reduced,
    viaPub,
    viaHidUse,
    useOwn,
    useOwnTag,
) where

import DepWithheldUp

-- | @plusW (S Z) Z@ stays stuck in a client type.
stuck :: Tag (plusW (S Z) Z) -> Tag (plusW (S Z) Z)
stuck t = t

-- | @plusV@ reduces in a client, including through the -O2 CSE alias @plusV = plusW@.
reduced :: Tag (plusV (S Z) Z) -> Tag (S Z)
reduced t = t

-- | @dbl@ reduces one step and stops at @plusW@.
viaPub :: Tag (dbl (S Z)) -> Tag (plusW (S Z) (S Z))
viaPub t = t

-- | @viaHid@ reduces through the unexported helper @hid@.
viaHidUse :: Tag (viaHid Z) -> Tag (S Z)
viaHidUse t = t

-- | Re-exports 'ownUse'; at -O2, GHC inlines 'ownUse' and emits a @D:T:plusW@ cast.
useOwn :: Tag (plusW (S Z) Z) -> Tag (S Z)
useOwn = ownUse

-- | Applies 'ownUse' to 'MkTag'; at -O2, GHC emits a @D:T:plusW@ cast directly on 'MkTag'.
useOwnTag :: Tag (S Z)
useOwnTag = ownUse MkTag
