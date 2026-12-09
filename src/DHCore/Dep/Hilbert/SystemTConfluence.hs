{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- | Re-export of "Data.Logic.SystemT.Confluence.Dependent", which holds the definitions.
module DHCore.Dep.Hilbert.SystemTConfluence (
    starAppL (..),
    starAppR (..),
    fullTOpenRootS (..),
    fullTOpenRootK (..),
    fullTOpenRootRecZ (..),
    fullTOpenRootRecS (..),
    fullTOpenLocalConfl (..),
    fullTOpenConfluentSN (..),
    fullTOpenTypedConfluent (..),
) where

import Data.Logic.SystemT.Confluence.Dependent
