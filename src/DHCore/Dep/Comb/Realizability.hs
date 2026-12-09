{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Realizability of Gödel's System T types over the combinator term model
("DHCore.Dep.Comb.Algebra").

See Note [Realizability over the combinator term model].
-}
module DHCore.Dep.Comb.Realizability (
    -- * Realizers of System T types
    numeralC (..),
    NatReal (..),
    Realizes,
    realizesConv,

    -- * System T structure on the term model
    IsSysTAlgebra (..),

    -- * The MicroHs instance
    recStepMhs (..),
    recMhs (..),
    recMhsStepsZ,
    recMhsStepsS,
    mhsSysT,

    -- * The pure {S, K} instance
    skSysT,

    -- * The fundamental theorem
    tToComb (..),
    realizeK,
    realizeS,
    realizeSucc,
    realizeRecAt,
    realizeRec,
    realizeSysT,

    -- * Compiled System T programs in {S, K}
    tToSKBasis,
    CompiledRealizer (..),
    compiledRealizes,

    -- * Link to full System T reduction
    tToCombFullStep,
    tToCombFullSteps,
    realizedNumeral,

    -- * The compiled lambda program
    compiledK,
    compiledS,
    compiledZ,
    compiledSucc,
    compiledRec,
    compiledLamSysT,
    skibcyToSKJoin,
    skibcyToSKConv,
    improveTSoundSK,
    tToCombImage,
    compiledBridge,
    compiledBridgeProbe,
    compiledLamRealizes,

    -- * Realizers of closed logical derivations
    logicalRealizes,
) where

import DHCore.Dep.Comb.Algebra (IsCombinatoryAlgebra (..))
import DHCore.Dep.Comb.Confluence (CombConv (..), CombStep (..))
import DHCore.Dep.Comb.Elim (BasisSK, InBasis (..), MemOp (..))
import DHCore.Dep.Comb.Lambda (LTerm (..))
import DHCore.Dep.Comb.Syntax (CombOp (..), CombTerm (..), compileOpen (..), compileOpt (..), defOf (..), elimOp (..), improveT (..), lowerToSK (..), lowerToSKIBCY (..), psubstComb (..))
import DHCore.Dep.EraseThm.Step (eraseTerm (..))
import DHCore.Dep.Hilbert.BetaSyntax (TTerm (..), TTy (..), eraseTTermToLam (..), natToScottBoolLam (..))
import DHCore.Dep.Hilbert.SystemT (HasSysT (..), IsNumeral (..))
import DHCore.Dep.Hilbert.SystemTCompile (CompiledSysT (..), SystemTFragment, compileSystemT)
import DHCore.Dep.Hilbert.SystemTCompileCore (RAdeq)
import DHCore.Dep.Hilbert.SystemTCompileSN (FullTStep (..))
import DHCore.Dep.Hilbert.SystemTCompileSyntax (SysTTyDesc, descToSkel (..), descToTTy (..))
import DHCore.Dep.Logical.Skeleton (skel0 (..))
import DHCore.Dep.Logical.Typing (Level (..), LogicalHasType)
import DHCore.Dep.Sig (RoleTable, Sig)
import DHCore.Dep.Syntax (Expr, Ty)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Realizability.SystemT.Dependent
import Data.Relation.Rewriting.Dependent (Join (..), Star (..))
import Data.Retained.Dependent (Is (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..))

{- | A compiled System T program, with two @{S, K}@ realizers of its System T
type: the image 'tToComb' over 'skSysT', and the literal compiled lambda
program. The skeleton equation ties the System T type to @ty@. See
Note [The compiled lambda constants and the bridge].
-}
type CompiledRealizer :: Sig -> Expr -> Ty -> Type
data CompiledRealizer sig e ty where
    MkCompiledRealizer ::
        foreach (rt :: RoleTable) (desc :: SysTTyDesc) (tt :: TTerm) ->
        descToSkel desc :~: skel0 sig rt ty ->
        HasSysT tt (descToTTy desc) ->
        RAdeq desc tt (eraseTerm e) ->
        InBasis BasisSK (tToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) tt) ->
        Realizes
            (CComb CK)
            (lowerToSK (CComb CJ))
            (descToTTy desc)
            (tToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) tt) ->
        Realizes (CComb CK) (lowerToSK (CComb CJ)) (descToTTy desc) (lowerToSK (compileOpt (eraseTTermToLam tt))) ->
        CompiledRealizer sig e ty

-- | The @{S, K}@ image and the compiled lambda program of every compiled System T program realize its type.
compiledRealizes :: CompiledSysT sig e ty -> CompiledRealizer sig e ty
compiledRealizes (MkCompiledSysT rt desc tt skel hSys ad) =
    MkCompiledRealizer
        rt
        desc
        tt
        skel
        hSys
        ad
        (tToSKBasis tt)
        ( realizeSysT
            (CComb CK)
            (CComb CS)
            (CComb CK)
            (lowerToSK (CComb CJ))
            (lowerToSK recMhs)
            skSysT
            tt
            (descToTTy desc)
            hSys
        )
        (compiledLamRealizes tt (descToTTy desc) hSys)

{- | Each closed Layer-1 derivation that 'compileSystemT' accepts has the
realizers of 'CompiledRealizer'. See
Note [The compiled lambda constants and the bridge].
-}
logicalRealizes ::
    foreach (sig :: Sig) (e :: Expr) (ty :: Ty) ->
    LogicalHasType sig [] L0 e ty ->
    SystemTFragment sig [] e ty ->
    CompiledRealizer sig e ty
logicalRealizes sig e ty dl frag = compiledRealizes (compileSystemT sig e ty dl frag)
