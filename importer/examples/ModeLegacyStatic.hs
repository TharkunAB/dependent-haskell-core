{-# LANGUAGE CPP #-}
{-# LANGUAGE Logical #-}
module ModeLegacyStatic where

import ModeProvider (idP)

uses :: Bool %L -> Bool
uses b = b

finite :: Bool
finite = uses (idP True)

#ifdef CHECK_BOTTOM
invalid :: Bool
invalid = uses (idP (error "legacy static bottom"))
#endif
