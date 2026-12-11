module Main (main) where

import Control.Exception (ErrorCall, displayException, evaluate, try)
import Control.Monad (unless)
import Data.List (isPrefixOf)
import SoloConsumer (discardCall, ignoreField, keepFlag, readField)

main :: IO ()
main = do
    print (ignoreField False (error "lazy payload"), readField False True, discardCall (error "discarded") True)
    unless (not (keepFlag True (error "unused field") False)) (fail "the independent flag changed")
    report "producer demanded" (ignoreField (error "producer demanded") True)
    report "producer demanded despite independent flag" (keepFlag (error "producer demanded despite independent flag") True True)
    report "payload demanded" (readField False (error "payload demanded"))
  where
    report expected result = do
        observed <- try (evaluate result) :: IO (Either ErrorCall Bool)
        case observed of
            Left e | expected `isPrefixOf` displayException e -> putStrLn expected
            _ -> fail ("unexpected result for " ++ expected)
