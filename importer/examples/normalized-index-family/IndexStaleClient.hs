{-# LANGUAGE DataKinds #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}

module IndexStaleClient where

import Data.Type.Equality ((:~:))
import IndexProvider

useProvider :: Top @Form Ops :~: ExpectedTop
useProvider = providerTop
