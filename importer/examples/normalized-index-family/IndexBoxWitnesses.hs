{-# LANGUAGE DataKinds #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE PolyKinds #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}

-- | Compare bare and applied constructors at literal and normalized indices.
module IndexBoxWitnesses where

import Data.Coerce (coerce)
import Data.Kind (Type)

data Form = Bit Bool

data TrueOps

data FalseOps

type Index :: forall a. Type -> a
type family Index tag

type instance Index @Form TrueOps = 'Bit 'True

type instance Index @Form FalseOps = 'Bit 'False

type role Box nominal
data Box (f :: Form) = Box Bool

{-# OPAQUE literalBareTrue #-}
literalBareTrue :: Bool -> Box ('Bit 'True)
literalBareTrue = Box

{-# OPAQUE literalAppliedTrue #-}
literalAppliedTrue :: Bool -> Box ('Bit 'True)
literalAppliedTrue value = Box value

{-# OPAQUE familyBareTrue #-}
familyBareTrue :: Bool -> Box (Index @Form TrueOps)
familyBareTrue = Box

{-# OPAQUE familyAppliedTrue #-}
familyAppliedTrue :: Bool -> Box (Index @Form TrueOps)
familyAppliedTrue value = Box value

{-# OPAQUE literalBareFalse #-}
literalBareFalse :: Bool -> Box ('Bit 'False)
literalBareFalse = Box

{-# OPAQUE literalAppliedFalse #-}
literalAppliedFalse :: Bool -> Box ('Bit 'False)
literalAppliedFalse value = Box value

{-# OPAQUE familyBareFalse #-}
familyBareFalse :: Bool -> Box (Index @Form FalseOps)
familyBareFalse = Box

{-# OPAQUE familyAppliedFalse #-}
familyAppliedFalse :: Bool -> Box (Index @Form FalseOps)
familyAppliedFalse value = Box value

-- This coercion uses the separate phantom and representational argument rules.
data Mixed (f :: Form) a = Mixed a

newtype Wrapped = Wrapped Bool

{-# OPAQUE mixedRoles #-}
mixedRoles :: Mixed ('Bit 'True) Wrapped -> Mixed ('Bit 'False) Bool
mixedRoles = coerce
