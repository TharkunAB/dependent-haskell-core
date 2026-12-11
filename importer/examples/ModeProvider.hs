{-# LANGUAGE DependentTypes, LogicalTypes #-}

module ModeProvider (ignoreP, idP (..), idL) where

{-# NOINLINE ignoreP #-}
ignoreP :: Bool %P -> Bool
ignoreP _ = True

{-# NOINLINE idP #-}
idP :: Bool %P -> Bool
idP b = b

{-# NOINLINE idL #-}
idL :: Bool %L -> Bool
idL b = b
