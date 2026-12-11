module Main (main) where

import Control.Exception (ErrorCall, displayException, evaluate, try)
import Data.Combinator.Dependent (andBool, orBool)
import Data.List (isPrefixOf)
import MixedProvider (first, second)

expect :: String -> Bool -> Bool -> IO ()
expect label expected actual
    | actual == expected = pure ()
    | otherwise = fail label

expectError :: String -> Bool -> IO ()
expectError label expr = do
    outcome <- try (evaluate expr)
    case outcome of
        Left err | label `isPrefixOf` displayException (err :: ErrorCall) -> pure ()
        _ -> fail ("expected " ++ label)

main :: IO ()
main = do
    let pairs = [(False, False), (False, True), (True, False), (True, True)]
        at f = map (uncurry f) pairs
    expect "and finite" True (at andBool == [False, False, False, True])
    expect "or finite" True (at orBool == [False, True, True, True])
    expect "first projection" False (first False (error "unused second"))
    expect "second projection" True (second (error "unused first") True)
    expect "and short circuit" False (andBool False (error "unselected and"))
    expect "or short circuit" True (orBool True (error "unselected or"))
    expectError "selected and" (andBool True (error "selected and"))
    expectError "selected or" (orBool False (error "selected or"))
    expectError "and first input" (andBool (error "and first input") False)
    expectError "or first input" (orBool (error "or first input") True)
    expect "discarded saturated call" True (const True (andBool (error "discarded and") True))
    expect "partial and reaches lambda" True (andBool (error "partial and") `seq` True)
    expect "partial or reaches lambda" True (orBool (error "partial or") `seq` True)
    putStrLn "PASS source-hidden binary premises and real branch demand"
