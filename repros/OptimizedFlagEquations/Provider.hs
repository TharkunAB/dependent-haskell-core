{-# LANGUAGE CPP #-}
{-# LANGUAGE DependentTypes #-}

module Provider (tag (..), singleton (..)) where

#ifdef KEEP_TAG
{-# NOINLINE tag #-}
#endif
tag :: Bool -> Bool
tag False = True
tag True = False

singleton :: Maybe Bool -> [Bool]
singleton (Just f) = [tag f]
singleton Nothing = []
