{-# LANGUAGE ConstraintKinds #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE PolyKinds #-}
{-# LANGUAGE TypeFamilies #-}

module ClassifierCollision (typeClassifier, constraintClassifier) where

import Data.Kind (Constraint, Type)

data TypeH (a :: Type) (b :: Type) = TypeH

data ConstraintH (a :: Constraint) (b :: Constraint) = ConstraintH

type family Obj (h :: obj -> obj -> Type) (a :: obj) :: Type

type instance Obj TypeH a = Bool

type instance Obj ConstraintH a = Int

typeClassifier :: Bool -> Obj TypeH Int
typeClassifier b = b

constraintClassifier :: Int -> Obj ConstraintH (Show Int)
constraintClassifier n = n
