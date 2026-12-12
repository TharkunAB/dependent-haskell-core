{-# LANGUAGE DataKinds #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}

-- | Change the morphism classifier while preserving the explicit family classifier.
module ClassifierWrong (wrongClassifier) where

import ClassifierProvider (BoolH, FlipH, Nat (Zero), Obj)

wrongClassifier :: Int -> Obj @Nat (FlipH @Bool BoolH) 'Zero
wrongClassifier n = n
