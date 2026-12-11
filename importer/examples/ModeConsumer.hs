{-# LANGUAGE DependentTypes, LogicalTypes #-}

module ModeConsumer (pass, legacyFinite) where

import ModeProvider

{-# NOINLINE pass #-}
pass :: Bool %P -> Bool
pass b = ignoreP b

legacyFinite :: Bool
legacyFinite = idP True
