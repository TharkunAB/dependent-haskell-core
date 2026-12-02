{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

module Client where

import Def

use :: Star TStep (Node Z Z) (Node Z Z)
use = liftNode Z StarRefl
