{-# LANGUAGE DependentTypes #-}
-- A function whose right-hand side uses a top-level constant gets no
-- source table. With the constant written out, it gets one. See Client.hs.
module Provider where

data T = A | B

-- A top-level constant.
c :: T
c = A

viaConstant :: T -> T
viaConstant A = c
viaConstant B = B

writtenOut :: T -> T
writtenOut A = A
writtenOut B = B
