{-# LANGUAGE CPP #-}
{-# LANGUAGE LogicalTypes #-}
module Main where

import Control.Exception (ErrorCall (..), evaluate, try)
import ModeConsumer (pass)
import ModeProvider (idP)

{-# NOINLINE uses #-}
uses :: Bool %L -> Bool
uses _b = True

finite :: Bool
finite = uses (idP True)

#ifdef CHECK_OBSERVATION
observe :: Bool -> Bool
observe b = uses b
#endif

#ifdef CHECK_BOTTOM
reached :: Bool
reached = uses (idP (error "legacy programmatic bottom"))

discarded :: Bool
discarded = const True (uses (idP (error "discarded legacy input")))
#endif

main :: IO ()
main = do
    print (pass (error "unused input"), finite)
#ifdef CHECK_BOTTOM
    result <- try (evaluate reached)
    case result of
        Left (ErrorCall "legacy programmatic bottom") -> putStrLn "legacy programmatic bottom demanded"
        Left (ErrorCall other) -> fail ("unexpected error: " ++ other)
        Right _ -> fail "legacy programmatic bottom was ignored"
    print discarded
#endif
