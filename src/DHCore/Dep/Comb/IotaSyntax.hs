{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

{- | Compilers from Dependent Core to Barker Iota, and a re-export of
"Data.Combinator.Iota.Dependent", which holds the Iota syntax.
-}
module DHCore.Dep.Comb.IotaSyntax (
    IotaTerm (..),
    iotaOp (..),
    skiToIota (..),
    skToIota (..),
    appSpineI (..),
    probeListI (..),
    appProbesI (..),
    devIota (..),
    iotaSIIOf (..),
    iotaOmega,
    wrapIotaHalt (..),
    wrapIotaTotal (..),
    substProbeNat (..),
    substProbeNatSucc (..),
    substProbes2I (..),
    iotaToLam (..),
    devBetaApp (..),
    devBeta (..),
    compileMhs (..),
    compileSKIY (..),
    compileSKI (..),
    compileSK (..),
    compileIota (..),
    compileIotaViaSK (..),
    compileIotaHalt (..),
    compileIotaTotal (..),
) where

import DHCore.Dep.Comb.Lambda (rtermToLam (..))
import DHCore.Dep.EraseThm.Step (eraseTerm (..))
import DHCore.Dep.Sig (Sig)
import DHCore.Dep.Syntax (Expr)
import Data.Combinator.Dependent (CombTerm, compileOpt (..), lowerToSK (..), lowerToSKI (..), lowerToSKIY (..))
import Data.Combinator.Iota.Dependent

-- | Compile a Dependent Core expression to the full 20-combinator MicroHs basis.
compileMhs :: Sig -> Expr -> CombTerm
compileMhs sig e = compileOpt (rtermToLam sig (eraseTerm e))

-- | Compile a Dependent Core expression to the @{S, K, I, Y}@ basis (Passes 2..17).
compileSKIY :: Sig -> Expr -> CombTerm
compileSKIY sig e = lowerToSKIY (compileMhs sig e)

-- | Compile a Dependent Core expression to pure @{S, K, I}@ (Passes 2..18, matching @DHCoreHost.Iota@).
compileSKI :: Sig -> Expr -> CombTerm
compileSKI sig e = lowerToSKI (compileMhs sig e)

-- | Compile a Dependent Core expression to pure @{S, K}@ (Passes 2..19).
compileSK :: Sig -> Expr -> CombTerm
compileSK sig e = lowerToSK (compileMhs sig e)

-- | Compile a Dependent Core expression to a pure Barker Iota tree via @{S, K, I}@.
compileIota :: Sig -> Expr -> IotaTerm
compileIota sig e = skiToIota (compileSKI sig e)

-- | Compile a Dependent Core expression to a pure Barker Iota tree via pure @{S, K}@.
compileIotaViaSK :: Sig -> Expr -> IotaTerm
compileIotaViaSK sig e = skToIota (compileSK sig e)

-- | Compile a Dependent Core expression to a single-@ι@ halt-wrapped Barker Iota tree.
compileIotaHalt :: Sig -> Expr -> IotaTerm
compileIotaHalt sig e = wrapIotaHalt (compileIota sig e)

-- | Compile a Dependent Core expression to a total two-normal-form Barker Iota tree.
compileIotaTotal :: Sig -> Expr -> IotaTerm
compileIotaTotal sig e = wrapIotaTotal (compileIota sig e)
