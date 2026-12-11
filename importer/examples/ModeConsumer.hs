{-# LANGUAGE DependentTypes, Logical #-}
module ModeConsumer (pass, legacyFinite) where

import ModeProvider

pass :: %L Bool %P -> Bool
pass b = ignoreP b

legacyFinite :: Bool
legacyFinite = idP True
