{-# LANGUAGE DependentTypes, Logical #-}
module ModeProvider (ignoreP, idP (..), idL, advisoryOnly) where

ignoreP :: %L Bool %P -> Bool
ignoreP _ = True

idP :: %P Bool %P -> Bool
idP b = b

idL :: %L Bool %L -> Bool
idL b = b

advisoryOnly :: %P Bool %P -> Bool
advisoryOnly b = if b then b else False
