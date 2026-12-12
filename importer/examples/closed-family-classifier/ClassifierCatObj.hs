{-# LANGUAGE ConstraintKinds #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE TypeFamilies #-}

module ClassifierCatObj (preorderObject) where

import Data.Category.Dependent (PreorderMor)
import Data.Category.Functor.Dependent (CatObj, Dict)
import Data.Kind (Constraint)
import Data.Nat.Dependent (LE, Nat (Zero))

preorderObject :: Dict (() :: Constraint) -> Dict (CatObj (PreorderMor LE) 'Zero)
preorderObject d = d
