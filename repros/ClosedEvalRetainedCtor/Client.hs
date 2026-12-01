{-# LANGUAGE DependentTypes, NoListTuplePuns #-}

module Client where

import Data.Type.Equality ((:~:) (Refl))
import Defs

okE :: acceptsE (ELam (EVar FZ)) :~: True
okE = Refl

badD :: acceptsD (MkDecl Z (ELam (EVar FZ))) :~: True
badD = Refl
