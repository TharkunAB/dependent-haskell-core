{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE PatternSynonyms #-}

{- | Minimal repro: GHC rejects the interface unfolding of a pattern synonym
builder whose argument has an existential type. Compile the client with
@--make -O1 Client.hs@. The client loads the unfolding of @$bQ@ and stops with
"Native interface unfolding does not match its declared type". The declared
type and the unfolding type print the same. With @-O0@ the client compiles.
-}
module Provider where

data T where
    MkT :: (exists a. [a]) -> T

pattern Q :: (exists a. [a]) -> T
pattern Q xs = MkT xs
