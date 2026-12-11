{-# LANGUAGE Logical #-}

module MixedProvider (first, second, mixedAdvisory) where

first :: %L Bool %L -> Bool %P -> Bool
first x _ = x

second :: %L Bool %P -> Bool %L -> Bool
second _ y = y

mixedAdvisory :: %P Bool %L -> Bool %P -> Bool
mixedAdvisory _x y = y
