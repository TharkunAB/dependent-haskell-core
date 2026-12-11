{-# LANGUAGE CPP #-}
{-# LANGUAGE Logical #-}

module MixedStatic where

import Data.Combinator.Dependent (andBool, orBool)
import MixedProvider (first, second)

logical :: Bool %L -> Bool
logical x = x

firstFinite :: Bool
firstFinite = first False (error "unused second")

secondFinite :: Bool
secondFinite = second (error "unused first") True

legacyFinite :: Bool
legacyFinite = logical (andBool False (orBool True False))

#ifdef CHECK_BOTTOM
badFirst :: Bool
badFirst = first (error "logical first") False

badSecond :: Bool
badSecond = second True (error "logical second")

badAnd :: Bool
badAnd = logical (andBool True (error "reached legacy and"))

badOr :: Bool
badOr = logical (orBool False (error "reached legacy or"))
#endif
