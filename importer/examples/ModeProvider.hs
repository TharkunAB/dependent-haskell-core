{-# LANGUAGE DependentTypes, Logical #-}
module ModeProvider (ignoreP, idP (..), idL, advisoryOnly, strictP, strictL) where

ignoreP :: %L Bool %P -> Bool
ignoreP _ = True

idP :: %P Bool %P -> Bool
idP b = b

idL :: %L Bool %L -> Bool
idL b = b

advisoryOnly :: %P Bool %P -> Bool
advisoryOnly b = if b then b else False

strictP :: %P Bool %P -> Bool
strictP b = case b of
    False -> True
    True -> False

strictL :: %L Bool %L -> Bool
strictL b = case b of
    False -> True
    True -> False
