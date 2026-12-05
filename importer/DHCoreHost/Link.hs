{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE LambdaCase #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | GHC-free multi-module @.ohs@ linking and independent verification.

This module links a topological list of upstream @.ohs@ artifacts together
with a target @.ohs@ module without any @-package ghc@ dependency:

1. Merges all module signatures ('Sig') into one combined signature, building
   an injective declaration-index map per module and remapping all declaration
   references across 'Decl', 'Kind', 'Ty', 'Co', 'RCo', 'RArg', and 'Expr'.
2. Re-indexes de Bruijn variables in every binding so upstream bindings sit at
   the base of one shared 'CheckedEnv' telescope in dependency order.
3. Independently verifies every upstream @.ohs@ artifact from scratch into
   'CheckedEnv', never trusting the advisory 'ohsKernelChecked' flag on disk.

Each import must match the fingerprint of the linked upstream module (see
Note [Pinned .ohs imports] in "DHCoreHost.OHS"). @dhcore-export@,
@dhcore-check@ and @dhcore-comb@ share this check through 'linkOneModule'.

See Note [Multi-module .ohs signature merging] and
Note [Multi-module de Bruijn telescope re-indexing].
-}
module DHCoreHost.Link (
    LinkedModule (..),
    LinkedOhs (..),
    LinkedUpstream (..),
    bindingSlotWidth,
    moduleSlotWidth,
    traverseDeclsDecl,
    traverseDeclsCon,
    traverseDeclsSlot,
    traverseDeclsRule,
    traverseDeclsPat,
    traverseDeclsKind,
    traverseDeclsTy,
    traverseDeclsCo,
    traverseDeclsRCo,
    traverseDeclsRArg,
    traverseDeclsExpr,
    traverseVarsKind,
    traverseVarsTy,
    traverseVarsCo,
    traverseVarsRCo,
    traverseVarsRArg,
    traverseVarsExpr,
    declRefs,
    remapDecl,
    remapKind,
    remapTy,
    remapCo,
    remapRCo,
    remapRArg,
    remapExpr,
    remapBinding,
    reindexBinding,
    linkUpstreamOhs,
    linkOhsModules,
    verifyLinkedUpstreams,
    verifyUpstreamModules,
    checkLinkedOhs,
) where

import Control.Monad (foldM, unless)
import DHCore.Dep.Family.Equation (FamilyRule (..))
import DHCore.Dep.Family.Pattern (FamilyPat (..))
import DHCore.Dep.Sig (Con (..), Decl (..), Eqn (..), Sig, Slot (..))
import DHCore.Dep.Syntax (
    Co (..),
    Expr (..),
    Kind (..),
    RArg (..),
    RCo (..),
    Ty (..),
 )
import DHCoreHost.CheckedEnv (
    CheckOutcome (..),
    CheckedEnv,
    checkAndExtendEnv,
    extendAssumedInEnv,
    initCheckedEnv,
    setCheckedEnvEval,
 )
import DHCoreHost.OHS (
    OhsBinding (..),
    OhsImport (..),
    OhsModule (..),
    OhsStatus (..),
    ohsFingerprint,
 )
import Data.Array (Array, listArray, (!))
import Data.Functor.Identity (Identity (..))
import Data.Graph (SCC (..), stronglyConnComp)
import qualified Data.IntMap.Strict as IntMap
import qualified Data.IntSet as IntSet
import Data.List (permutations)
import qualified Data.Map.Strict as Map
import Data.Nat.Dependent (Nat (..), natToInt)
import Data.Word (Word8)
import GHC.Fingerprint (Fingerprint)

{- Note [Multi-module .ohs signature merging]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Following the decoupled binary-artifact architecture of Lean4Lean (Carneiro
2024, arXiv:2403.14064) and MetaCoq's global-environment checking (Sozeau et
al. 2020, POPL; DOI: 10.1145/3371076), each @.ohs@ file carries its own
0-indexed 'Sig' of anonymous 'Decl' values (following Pico's nominal
signatures; Eisenberg 2016, Ch. 5). In the kernel ("DHCore.Dep.Typing"),
datatypes, newtypes, and type families are nominal by their 'Sig' index. When
downstream module @B@ calls an upstream binding from module @A@, every shared
datatype in @B@ must map to the exact same declaration index in the combined
signature as in @A@. At the same time, two distinct datatypes with the same
structural shape (for example @Bool@ and a local two-constructor enumeration)
must never collide within the same module.

We preserve both invariants with two rules:

1. Exact import-prefix match. When module @M@ has non-empty 'ohsImports', we
   compute the linked signature @impSig@ of its declared imports in import
   order. If @ohsSig M@ starts with @impSig@ verbatim (which @dhcore-export
   --dep@ always guarantees), indices @0 .. length impSig - 1@ map directly to
   the corresponding merged indices of those imported modules. Because this
   prefix mapping is injective and verified against the merged signature, even
   structurally identical imported datatypes retain distinct indices.
2. Injective SCC-by-SCC structural matching. Any remaining declarations in @M@
   (or all declarations when @M@ has no matching prefix) are grouped into
   strongly connected components in topological dependency order. Each SCC is
   matched against unused indices in the merged signature so that:
     * self-recursive and mutually recursive declarations match modulo their
       internal index renaming;
     * the per-module map @oldDeclIdx -> mergedDeclIdx@ is always injective,
       preventing local structural twins from colliding with imported
       declarations;
     * unmatched declarations receive fresh indices at the end of the merged
       signature.
-}

{- Note [Multi-module de Bruijn telescope re-indexing]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Each binding in an @.ohs@ module extends 'CheckedEnv' by a fixed number of de
Bruijn slots ('bindingSlotWidth'):

  * 'OhsSkipped'     -> 0 slots
  * 'OhsAssumed'     -> 1 slot  (@ETerm a@)
  * 'OhsVerified'    -> 1 slot  (@ETerm a@)
  * 'OhsTransparent' -> 2 slots (@ERet a@ followed by @ECoer (TVar 0) ...@)

When module @M@ is exported with @ohsImports = [U_1, ..., U_r]@, its bindings
expect a base telescope of width @expectedBase = sum (width U_p)@ formed by
placing @U_1, ..., U_r@ at the bottom in that order. When linking a module
graph (including chains, diamond dependencies, or reordered independent
@--dep@ arguments), each upstream module @U_p@ occupies some actual level range
@[baseLevel U_p .. baseLevel U_p + width U_p - 1]@ in the combined telescope of
current depth @currentTotal@.

For a binding in @M@ after @localSlots@ local slots, at binder depth @c@:

  * @x < c + localSlots@ refers to a local binder or an earlier binding of @M@
    and stays unchanged.
  * @c + localSlots <= x < c + localSlots + expectedBase@ refers to an upstream
    slot at expected level @expLvl = expectedBase - 1 - (x - c - localSlots)@,
    which maps to @actualLvl = levelMap ! expLvl@ and re-indexes to
    @c + (currentTotal + localSlots - 1 - actualLvl)@.
  * @x >= c + localSlots + expectedBase@ is out of scope and shifts by
    @currentTotal@ so it remains strictly out of scope for the kernel to reject.
-}

-- | One remapped module ready for replay in a combined 'CheckedEnv'.
data LinkedModule = LinkedModule
    { lmName :: !String
    , lmOptLevel :: !Word8
    , lmSafeMode :: !String
    , lmImports :: ![String]
    , lmDeclMap :: !(IntMap.IntMap Int)
    , lmBaseLevel :: !Int
    , lmSlotWidth :: !Int
    , lmBindings :: ![OhsBinding]
    }
    deriving (Eq, Show)

-- | Result of linking upstream @.ohs@ modules together with a target @.ohs@ module.
data LinkedOhs = LinkedOhs
    { loSig :: !Sig
    , loUpstreams :: ![LinkedModule]
    , loTarget :: !LinkedModule
    }
    deriving (Eq, Show)

-- | Result of linking upstream @.ohs@ modules alone for exporter seeding.
data LinkedUpstream = LinkedUpstream
    { luSig :: !Sig
    , luModules :: ![LinkedModule]
    , luTotalSlots :: !Int
    }
    deriving (Eq, Show)

-- | Shared Peano 'Nat' spine cache to avoid repeated unary allocation.
natCacheSize :: Int
natCacheSize = 4096

natCache :: Array Int Nat
natCache = listArray (0, natCacheSize - 1) (iterate Succ Zero)

toNat :: Int -> Nat
toNat i
    | i <= 0 = Zero
    | i < natCacheSize = natCache ! i
    | otherwise = go (i - (natCacheSize - 1)) (natCache ! (natCacheSize - 1))
  where
    go 0 acc = acc
    go n acc = go (n - 1) (Succ acc)

-- | Number of de Bruijn telescope entries added to 'CheckedEnv' by one binding status.
bindingSlotWidth :: OhsStatus -> Int
bindingSlotWidth OhsSkipped = 0
bindingSlotWidth OhsAssumed = 1
bindingSlotWidth OhsVerified = 1
bindingSlotWidth OhsTransparent = 2

-- | Total number of de Bruijn telescope entries contributed by a module.
moduleSlotWidth :: OhsModule -> Int
moduleSlotWidth m = sum (map (bindingSlotWidth . ohbStatus) (ohsBindings m))

-- ---------------------------------------------------------------------------
-- Declaration-index traversal, collection, and remapping
-- ---------------------------------------------------------------------------

-- | Strict accumulator 'Applicative' for collecting 'IntSet.IntSet' indices.
newtype CollectIntSet a = CollectIntSet {runCollectIntSet :: IntSet.IntSet -> IntSet.IntSet}

instance Functor CollectIntSet where
    fmap _ (CollectIntSet g) = CollectIntSet g

instance Applicative CollectIntSet where
    pure _ = CollectIntSet id
    CollectIntSet f <*> CollectIntSet g = CollectIntSet (\ !s -> let !s1 = f s in g s1)

collectDecls ::
    ((Nat -> CollectIntSet Nat) -> a -> CollectIntSet a) ->
    a ->
    IntSet.IntSet
collectDecls trav x = runCollectIntSet (trav (\d -> CollectIntSet (IntSet.insert (natToInt d))) x) IntSet.empty

-- | Traverse all declaration indices inside a signature declaration.
traverseDeclsDecl :: (Applicative f) => (Nat -> f Nat) -> Decl -> f Decl
traverseDeclsDecl f (MkDecl ks cons) =
    MkDecl <$> traverse (traverseDeclsKind f) ks <*> traverse (traverseDeclsCon f) cons
traverseDeclsDecl f (MkNewDecl ks rep) =
    MkNewDecl <$> traverse (traverseDeclsKind f) ks <*> traverseDeclsTy f rep
traverseDeclsDecl f (MkFamilyDecl ks mode rules) =
    MkFamilyDecl <$> traverse (traverseDeclsKind f) ks <*> pure mode <*> traverse (traverseDeclsRule f) rules

-- | Traverse all declaration indices inside a constructor declaration.
traverseDeclsCon :: (Applicative f) => (Nat -> f Nat) -> Con -> f Con
traverseDeclsCon f (MkCon slots) = MkCon <$> traverse (traverseDeclsSlot f) slots

-- | Traverse all declaration indices inside a constructor slot.
traverseDeclsSlot :: (Applicative f) => (Nat -> f Nat) -> Slot -> f Slot
traverseDeclsSlot f (SEx k) = SEx <$> traverseDeclsKind f k
traverseDeclsSlot f (SEq (MkEqn l r)) = SEq <$> (MkEqn <$> traverseDeclsTy f l <*> traverseDeclsTy f r)
traverseDeclsSlot f (SEqR (MkEqn l r)) = SEqR <$> (MkEqn <$> traverseDeclsTy f l <*> traverseDeclsTy f r)
traverseDeclsSlot f (SField t) = SField <$> traverseDeclsTy f t
traverseDeclsSlot _ (SPrimField p) = pure (SPrimField p)
traverseDeclsSlot f (SRField t) = SRField <$> traverseDeclsTy f t

-- | Traverse all declaration indices inside a type-family rule.
traverseDeclsRule :: (Applicative f) => (Nat -> f Nat) -> FamilyRule -> f FamilyRule
traverseDeclsRule f (MkFamilyRule ks pats rhs) =
    MkFamilyRule <$> traverse (traverseDeclsKind f) ks <*> traverse (traverseDeclsPat f) pats <*> traverseDeclsTy f rhs

-- | Traverse all declaration indices inside a type-family pattern.
traverseDeclsPat :: (Applicative f) => (Nat -> f Nat) -> FamilyPat -> f FamilyPat
traverseDeclsPat _ Capture = pure Capture
traverseDeclsPat f (Constructor d ps) = Constructor <$> f d <*> traverse (traverseDeclsPat f) ps

-- | Traverse all declaration indices inside a kind.
traverseDeclsKind :: (Applicative f) => (Nat -> f Nat) -> Kind -> f Kind
traverseDeclsKind _ KType = pure KType
traverseDeclsKind _ (KUnboxed r) = pure (KUnboxed r)
traverseDeclsKind f (KTy t) = KTy <$> traverseDeclsTy f t
traverseDeclsKind f (KFun m k1 k2) =
    KFun <$> traverseDeclsTy f m <*> traverseDeclsKind f k1 <*> traverseDeclsKind f k2

-- | Traverse all declaration indices inside a type.
traverseDeclsTy :: (Applicative f) => (Nat -> f Nat) -> Ty -> f Ty
traverseDeclsTy _ (TVar x) = pure (TVar x)
traverseDeclsTy _ TMatchability = pure TMatchability
traverseDeclsTy f (TArr m a b) = TArr <$> traverseDeclsTy f m <*> traverseDeclsTy f a <*> traverseDeclsTy f b
traverseDeclsTy f (TAll m k b) = TAll <$> traverseDeclsTy f m <*> traverseDeclsKind f k <*> traverseDeclsTy f b
traverseDeclsTy f (TExists fl k b) = TExists fl <$> traverseDeclsKind f k <*> traverseDeclsTy f b
traverseDeclsTy f (TPi vis a b) = TPi vis <$> traverseDeclsTy f a <*> traverseDeclsTy f b
traverseDeclsTy f (TCoArr t1 t2 b) = TCoArr <$> traverseDeclsTy f t1 <*> traverseDeclsTy f t2 <*> traverseDeclsTy f b
traverseDeclsTy f (TCoArrR t1 t2 b) = TCoArrR <$> traverseDeclsTy f t1 <*> traverseDeclsTy f t2 <*> traverseDeclsTy f b
traverseDeclsTy f (TCon d) = TCon <$> f d
traverseDeclsTy f (TFam fam args) = TFam <$> f fam <*> traverse (traverseDeclsTy f) args
traverseDeclsTy f (THidden e) = THidden <$> traverseDeclsExpr f e
traverseDeclsTy _ (TPrim p) = pure (TPrim p)
traverseDeclsTy f (TApp fun a) = TApp <$> traverseDeclsTy f fun <*> traverseDeclsTy f a
traverseDeclsTy f (TCast u rco) = TCast <$> traverseDeclsTy f u <*> traverseDeclsRCo f rco
traverseDeclsTy f (TCo co) = TCo <$> traverseDeclsCo f co
traverseDeclsTy f (TPro d i ts fs) =
    TPro <$> f d <*> pure i <*> traverse (traverseDeclsTy f) ts <*> traverse (traverseDeclsTy f) fs
traverseDeclsTy f (TTm e) = TTm <$> traverseDeclsExpr f e

-- | Traverse all declaration indices inside a nominal coercion.
traverseDeclsCo :: (Applicative f) => (Nat -> f Nat) -> Co -> f Co
traverseDeclsCo _ (CoVar x) = pure (CoVar x)
traverseDeclsCo f (CoRefl t) = CoRefl <$> traverseDeclsTy f t
traverseDeclsCo f (CoSym c) = CoSym <$> traverseDeclsCo f c
traverseDeclsCo f (CoTrans c1 c2) = CoTrans <$> traverseDeclsCo f c1 <*> traverseDeclsCo f c2
traverseDeclsCo f (CoCon d cs) = CoCon <$> f d <*> traverse (traverseDeclsCo f) cs
traverseDeclsCo f (CoFamily fam br sub lhs) =
    CoFamily <$> f fam <*> pure br <*> traverse (traverseDeclsTy f) sub <*> traverse (traverseDeclsTy f) lhs
traverseDeclsCo f (CoFamilyCong fam cs) = CoFamilyCong <$> f fam <*> traverse (traverseDeclsCo f) cs
traverseDeclsCo f (CoApp c1 c2) = CoApp <$> traverseDeclsCo f c1 <*> traverseDeclsCo f c2
traverseDeclsCo f (CoAppL c) = CoAppL <$> traverseDeclsCo f c
traverseDeclsCo f (CoAppR c) = CoAppR <$> traverseDeclsCo f c
traverseDeclsCo f (CoPro d i ts cs) =
    CoPro <$> f d <*> pure i <*> traverse (traverseDeclsTy f) ts <*> traverse (traverseDeclsCo f) cs
traverseDeclsCo f (CoStep e1 e2) = CoStep <$> traverseDeclsExpr f e1 <*> traverseDeclsExpr f e2
traverseDeclsCo f (CoNth k c) = CoNth k <$> traverseDeclsCo f c
traverseDeclsCo f (CoField j k xs kos es c) =
    CoField j k
        <$> traverse (traverseDeclsTy f) xs
        <*> traverse (traverseDeclsRArg f) kos
        <*> traverse (traverseDeclsExpr f) es
        <*> traverseDeclsCo f c
traverseDeclsCo f (CoCall fun cs) = CoCall <$> traverseDeclsExpr f fun <*> traverse (traverseDeclsCo f) cs
traverseDeclsCo f (CoCase r s cs) = CoCase <$> traverseDeclsCo f r <*> traverseDeclsCo f s <*> traverse (traverseDeclsCo f) cs
traverseDeclsCo f (CoCaseR i k1 k2 r s cs) =
    CoCaseR
        <$> traverseDeclsCo f i
        <*> traverseDeclsCo f k1
        <*> traverseDeclsCo f k2
        <*> traverseDeclsCo f r
        <*> traverseDeclsCo f s
        <*> traverse (traverseDeclsCo f) cs
traverseDeclsCo f (CoFieldR j k xs kos es rco) =
    CoFieldR j k
        <$> traverse (traverseDeclsTy f) xs
        <*> traverse (traverseDeclsRArg f) kos
        <*> traverse (traverseDeclsExpr f) es
        <*> traverseDeclsRCo f rco
traverseDeclsCo f (CoCoArrL rco) = CoCoArrL <$> traverseDeclsRCo f rco
traverseDeclsCo f (CoCoArrR rco) = CoCoArrR <$> traverseDeclsRCo f rco
traverseDeclsCo f (CoAllDom rco) = CoAllDom <$> traverseDeclsRCo f rco
traverseDeclsCo f (CoArr m c1 c2) = CoArr <$> traverseDeclsTy f m <*> traverseDeclsCo f c1 <*> traverseDeclsCo f c2
traverseDeclsCo f (CoAll m k c) = CoAll <$> traverseDeclsTy f m <*> traverseDeclsKind f k <*> traverseDeclsCo f c
traverseDeclsCo f (CoAllFunFlag m fc k1 k2 b) =
    CoAllFunFlag <$> traverseDeclsTy f m <*> traverseDeclsCo f fc <*> traverseDeclsKind f k1 <*> traverseDeclsKind f k2 <*> traverseDeclsTy f b
traverseDeclsCo f (CoAllIndexDom m1 m2 dc b) =
    CoAllIndexDom <$> traverseDeclsTy f m1 <*> traverseDeclsTy f m2 <*> traverseDeclsCo f dc <*> traverseDeclsTy f b
traverseDeclsCo f (CoAllFunBody m fc k1 k2 b) =
    CoAllFunBody <$> traverseDeclsTy f m <*> traverseDeclsCo f fc <*> traverseDeclsKind f k1 <*> traverseDeclsKind f k2 <*> traverseDeclsTy f b
traverseDeclsCo f (CoExists fl c) = CoExists fl <$> traverseDeclsCo f c
traverseDeclsCo f (CoPi v1 v2 a c) = CoPi v1 v2 <$> traverseDeclsTy f a <*> traverseDeclsCo f c
traverseDeclsCo f (CoPiD v1 v2 c1 c2) = CoPiD v1 v2 <$> traverseDeclsCo f c1 <*> traverseDeclsCo f c2
traverseDeclsCo f (CoPiDom c) = CoPiDom <$> traverseDeclsCo f c
traverseDeclsCo f (CoDom c) = CoDom <$> traverseDeclsCo f c
traverseDeclsCo f (CoCod c) = CoCod <$> traverseDeclsCo f c
traverseDeclsCo f (CoInst c t) = CoInst <$> traverseDeclsCo f c <*> traverseDeclsTy f t
traverseDeclsCo f (CoGRefl t c) = CoGRefl <$> traverseDeclsTy f t <*> traverseDeclsCo f c
traverseDeclsCo f (CoGReflFun t rco) = CoGReflFun <$> traverseDeclsTy f t <*> traverseDeclsRCo f rco

-- | Traverse all declaration indices inside a representational coercion.
traverseDeclsRCo :: (Applicative f) => (Nat -> f Nat) -> RCo -> f RCo
traverseDeclsRCo _ (RCoVar x) = pure (RCoVar x)
traverseDeclsRCo f (RCoRefl t) = RCoRefl <$> traverseDeclsTy f t
traverseDeclsRCo f (RCoPackPush t1 t2 e r) =
    RCoPackPush <$> traverseDeclsTy f t1 <*> traverseDeclsTy f t2 <*> traverseDeclsExpr f e <*> traverseDeclsRCo f r
traverseDeclsRCo f (RCoReplay t1 t2 e1 e2) =
    RCoReplay <$> traverseDeclsTy f t1 <*> traverseDeclsTy f t2 <*> traverseDeclsExpr f e1 <*> traverseDeclsExpr f e2
traverseDeclsRCo f (RCoSym r) = RCoSym <$> traverseDeclsRCo f r
traverseDeclsRCo f (RCoTrans r1 r2) = RCoTrans <$> traverseDeclsRCo f r1 <*> traverseDeclsRCo f r2
traverseDeclsRCo f (RCoSub c) = RCoSub <$> traverseDeclsCo f c
traverseDeclsRCo f (RCoNew d ts) = RCoNew <$> f d <*> traverse (traverseDeclsTy f) ts
traverseDeclsRCo f (RCoArr m r1 r2) = RCoArr <$> traverseDeclsTy f m <*> traverseDeclsRCo f r1 <*> traverseDeclsRCo f r2
traverseDeclsRCo f (RCoAll m k r) = RCoAll <$> traverseDeclsTy f m <*> traverseDeclsKind f k <*> traverseDeclsRCo f r
traverseDeclsRCo f (RCoExists fl r) = RCoExists fl <$> traverseDeclsRCo f r
traverseDeclsRCo f (RCoPi v1 v2 a r) = RCoPi v1 v2 <$> traverseDeclsTy f a <*> traverseDeclsRCo f r
traverseDeclsRCo f (RCoPiD v1 v2 c r) = RCoPiD v1 v2 <$> traverseDeclsCo f c <*> traverseDeclsRCo f r
traverseDeclsRCo f (RCoCon d args) = RCoCon <$> f d <*> traverse (traverseDeclsRArg f) args
traverseDeclsRCo f (RCoApp r c) = RCoApp <$> traverseDeclsRCo f r <*> traverseDeclsCo f c
traverseDeclsRCo f (RCoDom r) = RCoDom <$> traverseDeclsRCo f r
traverseDeclsRCo f (RCoCod r) = RCoCod <$> traverseDeclsRCo f r
traverseDeclsRCo f (RCoInst r t) = RCoInst <$> traverseDeclsRCo f r <*> traverseDeclsTy f t
traverseDeclsRCo f (RCoInstK r t) = RCoInstK <$> traverseDeclsRCo f r <*> traverseDeclsTy f t
traverseDeclsRCo f (RCoInstArr r t) = RCoInstArr <$> traverseDeclsRCo f r <*> traverseDeclsTy f t
traverseDeclsRCo f (RCoPiDom r) = RCoPiDom <$> traverseDeclsRCo f r
traverseDeclsRCo f (RCoFunDom r) = RCoFunDom <$> traverseDeclsRCo f r
traverseDeclsRCo f (RCoFunInst r e) = RCoFunInst <$> traverseDeclsRCo f r <*> traverseDeclsExpr f e
traverseDeclsRCo f (RCoInstR r e) = RCoInstR <$> traverseDeclsRCo f r <*> traverseDeclsExpr f e
traverseDeclsRCo f (RCoCoInst r c) = RCoCoInst <$> traverseDeclsRCo f r <*> traverseDeclsCo f c
traverseDeclsRCo f (RCoRCoArrL r) = RCoRCoArrL <$> traverseDeclsRCo f r
traverseDeclsRCo f (RCoRCoArrR r) = RCoRCoArrR <$> traverseDeclsRCo f r
traverseDeclsRCo f (RCoRCoInst r1 r2) = RCoRCoInst <$> traverseDeclsRCo f r1 <*> traverseDeclsRCo f r2
traverseDeclsRCo f (RCoField j k xs kos es r) =
    RCoField j k
        <$> traverse (traverseDeclsTy f) xs
        <*> traverse (traverseDeclsRArg f) kos
        <*> traverse (traverseDeclsExpr f) es
        <*> traverseDeclsRCo f r

-- | Traverse all declaration indices inside a representational argument.
traverseDeclsRArg :: (Applicative f) => (Nat -> f Nat) -> RArg -> f RArg
traverseDeclsRArg f (RANom c) = RANom <$> traverseDeclsCo f c
traverseDeclsRArg f (RARep r) = RARep <$> traverseDeclsRCo f r
traverseDeclsRArg f (RAPhant t1 t2) = RAPhant <$> traverseDeclsTy f t1 <*> traverseDeclsTy f t2

-- | Traverse all declaration indices inside an expression.
traverseDeclsExpr :: (Applicative f) => (Nat -> f Nat) -> Expr -> f Expr
traverseDeclsExpr _ (EVar x) = pure (EVar x)
traverseDeclsExpr _ (EMatch fl) = pure (EMatch fl)
traverseDeclsExpr f (ELam a b) = ELam <$> traverseDeclsTy f a <*> traverseDeclsExpr f b
traverseDeclsExpr f (ELamR vis a b) = ELamR vis <$> traverseDeclsTy f a <*> traverseDeclsExpr f b
traverseDeclsExpr f (EApp fun a) = EApp <$> traverseDeclsExpr f fun <*> traverseDeclsExpr f a
traverseDeclsExpr f (ETLam k b) = ETLam <$> traverseDeclsKind f k <*> traverseDeclsExpr f b
traverseDeclsExpr f (ETApp e t) = ETApp <$> traverseDeclsExpr f e <*> traverseDeclsTy f t
traverseDeclsExpr f (ECoLam t1 t2 b) = ECoLam <$> traverseDeclsTy f t1 <*> traverseDeclsTy f t2 <*> traverseDeclsExpr f b
traverseDeclsExpr f (ECoLamR t1 t2 b) = ECoLamR <$> traverseDeclsTy f t1 <*> traverseDeclsTy f t2 <*> traverseDeclsExpr f b
traverseDeclsExpr f (EPack d w e) = EPack <$> traverseDeclsTy f d <*> traverseDeclsTy f w <*> traverseDeclsExpr f e
traverseDeclsExpr f (EUnpackPack d w e b) =
    EUnpackPack <$> traverseDeclsTy f d <*> traverseDeclsTy f w <*> traverseDeclsExpr f e <*> traverseDeclsExpr f b
traverseDeclsExpr f (EUnpackCase sc p r arms) =
    EUnpackCase <$> traverseDeclsTy f sc <*> traverseDeclsExpr f p <*> traverseDeclsTy f r <*> traverse (traverseDeclsExpr f) arms
traverseDeclsExpr f (EUnpackNested sc p r arms) =
    EUnpackNested <$> traverseDeclsTy f sc <*> traverseDeclsExpr f p <*> traverseDeclsTy f r <*> traverse (traverseDeclsExpr f) arms
traverseDeclsExpr f (EUnpack sc p r b) =
    EUnpack <$> traverseDeclsTy f sc <*> traverseDeclsExpr f p <*> traverseDeclsTy f r <*> traverseDeclsExpr f b
traverseDeclsExpr f (EPrivateField sc o c) =
    EPrivateField <$> traverseDeclsTy f sc <*> traverseDeclsExpr f o <*> traverseDeclsExpr f c
traverseDeclsExpr f (EObservedCase sc o c r arms) =
    EObservedCase
        <$> traverseDeclsTy f sc
        <*> traverseDeclsExpr f o
        <*> traverseDeclsExpr f c
        <*> traverseDeclsTy f r
        <*> traverse (traverseDeclsExpr f) arms
traverseDeclsExpr f (EObservedField sc o c) =
    EObservedField <$> traverseDeclsTy f sc <*> traverseDeclsExpr f o <*> traverseDeclsExpr f c
traverseDeclsExpr f (ECoApp fun c) = ECoApp <$> traverseDeclsExpr f fun <*> traverseDeclsCo f c
traverseDeclsExpr f (ECoAppR fun r) = ECoAppR <$> traverseDeclsExpr f fun <*> traverseDeclsRCo f r
traverseDeclsExpr f (ECast e c) = ECast <$> traverseDeclsExpr f e <*> traverseDeclsCo f c
traverseDeclsExpr f (ECastR e r) = ECastR <$> traverseDeclsExpr f e <*> traverseDeclsRCo f r
traverseDeclsExpr f (ECon d i ts ord xs kos es) =
    ECon
        <$> f d
        <*> pure i
        <*> traverse (traverseDeclsTy f) ts
        <*> pure ord
        <*> traverse (traverseDeclsTy f) xs
        <*> traverse (traverseDeclsRArg f) kos
        <*> traverse (traverseDeclsExpr f) es
traverseDeclsExpr f (ECase s r alts) =
    ECase <$> traverseDeclsExpr f s <*> traverseDeclsTy f r <*> traverse (traverseDeclsExpr f) alts
traverseDeclsExpr f (ECaseMatch s r m u) =
    ECaseMatch <$> traverseDeclsExpr f s <*> traverseDeclsTy f r <*> traverseDeclsExpr f m <*> traverseDeclsExpr f u
traverseDeclsExpr f (ECaseR i s c r alts) =
    ECaseR <$> traverseDeclsTy f i <*> traverseDeclsExpr f s <*> traverseDeclsCo f c <*> traverseDeclsTy f r <*> traverse (traverseDeclsExpr f) alts
traverseDeclsExpr f (ECaseLit s r keys arms def) =
    ECaseLit <$> traverseDeclsExpr f s <*> traverseDeclsTy f r <*> pure keys <*> traverse (traverseDeclsExpr f) arms <*> traverseDeclsExpr f def
traverseDeclsExpr f (ELet a e b) = ELet <$> traverseDeclsTy f a <*> traverseDeclsExpr f e <*> traverseDeclsExpr f b
traverseDeclsExpr f (EFix a e) = EFix <$> traverseDeclsTy f a <*> traverseDeclsExpr f e
traverseDeclsExpr _ (ELit l) = pure (ELit l)
traverseDeclsExpr f (ETy t) = ETy <$> traverseDeclsTy f t
traverseDeclsExpr f (EAbsurd r c) = EAbsurd <$> traverseDeclsTy f r <*> traverseDeclsCo f c

-- | Collect all declaration indices referenced by a signature declaration.
declRefs :: Decl -> IntSet.IntSet
declRefs = collectDecls traverseDeclsDecl

remapIdx :: IntMap.IntMap Int -> Nat -> Either String Nat
remapIdx dm d =
    let i = natToInt d
     in case IntMap.lookup i dm of
            Just j -> Right (toNat j)
            Nothing -> Left ("declaration index out of bounds during linking: " ++ show i)

-- | Remap all declaration indices inside a signature declaration.
remapDecl :: IntMap.IntMap Int -> Decl -> Either String Decl
remapDecl dm = traverseDeclsDecl (remapIdx dm)

-- | Remap all declaration indices inside a kind.
remapKind :: IntMap.IntMap Int -> Kind -> Either String Kind
remapKind dm = traverseDeclsKind (remapIdx dm)

-- | Remap all declaration indices inside a type.
remapTy :: IntMap.IntMap Int -> Ty -> Either String Ty
remapTy dm = traverseDeclsTy (remapIdx dm)

-- | Remap all declaration indices inside a nominal coercion.
remapCo :: IntMap.IntMap Int -> Co -> Either String Co
remapCo dm = traverseDeclsCo (remapIdx dm)

-- | Remap all declaration indices inside a representational coercion.
remapRCo :: IntMap.IntMap Int -> RCo -> Either String RCo
remapRCo dm = traverseDeclsRCo (remapIdx dm)

-- | Remap all declaration indices inside a representational argument.
remapRArg :: IntMap.IntMap Int -> RArg -> Either String RArg
remapRArg dm = traverseDeclsRArg (remapIdx dm)

-- | Remap all declaration indices inside an expression.
remapExpr :: IntMap.IntMap Int -> Expr -> Either String Expr
remapExpr dm = traverseDeclsExpr (remapIdx dm)

-- | Remap all declaration indices inside one binding.
remapBinding :: IntMap.IntMap Int -> OhsBinding -> Either String OhsBinding
remapBinding dm b = do
    ty' <- traverse (remapTy dm) (ohbType b)
    body' <- traverse (remapExpr dm) (ohbBody b)
    Right b{ohbType = ty', ohbBody = body'}

-- ---------------------------------------------------------------------------
-- De Bruijn variable traversal and re-indexing across module telescopes
-- ---------------------------------------------------------------------------

-- | Re-index de Bruijn variables in one binding given a binder-depth-aware mapping.
reindexBinding :: (Int -> Nat -> Nat) -> OhsBinding -> OhsBinding
reindexBinding f b =
    b
        { ohbType = fmap (runIdentity . traverseVarsTy (\c x -> Identity (f c x)) 0) (ohbType b)
        , ohbBody = fmap (runIdentity . traverseVarsExpr (\c x -> Identity (f c x)) 0) (ohbBody b)
        }

-- | Traverse de Bruijn variables inside a kind with the current binder depth.
traverseVarsKind :: (Applicative f) => (Int -> Nat -> f Nat) -> Int -> Kind -> f Kind
traverseVarsKind _ _ KType = pure KType
traverseVarsKind _ _ (KUnboxed rep) = pure (KUnboxed rep)
traverseVarsKind f c (KTy a) = KTy <$> traverseVarsTy f c a
traverseVarsKind f c (KFun m k1 k2) =
    KFun <$> traverseVarsTy f c m <*> traverseVarsKind f c k1 <*> traverseVarsKind f (c + 1) k2

-- | Traverse de Bruijn variables inside a type with the current binder depth.
traverseVarsTy :: (Applicative f) => (Int -> Nat -> f Nat) -> Int -> Ty -> f Ty
traverseVarsTy _ _ TMatchability = pure TMatchability
traverseVarsTy f c (TVar x) = TVar <$> f c x
traverseVarsTy f c (TArr mf a b) = TArr <$> traverseVarsTy f c mf <*> traverseVarsTy f c a <*> traverseVarsTy f c b
traverseVarsTy f c (TAll mf ka b) =
    TAll <$> traverseVarsTy f c mf <*> traverseVarsKind f c ka <*> traverseVarsTy f (c + 1) b
traverseVarsTy f c (TExists flag ka b) =
    TExists flag <$> traverseVarsKind f c ka <*> traverseVarsTy f (c + 1) b
traverseVarsTy f c (TPi vis a b) = TPi vis <$> traverseVarsTy f c a <*> traverseVarsTy f (c + 1) b
traverseVarsTy f c (TCoArr t1 t2 b) =
    TCoArr <$> traverseVarsTy f c t1 <*> traverseVarsTy f c t2 <*> traverseVarsTy f (c + 1) b
traverseVarsTy f c (TCoArrR t1 t2 b) =
    TCoArrR <$> traverseVarsTy f c t1 <*> traverseVarsTy f c t2 <*> traverseVarsTy f (c + 1) b
traverseVarsTy f c (THidden p) = THidden <$> traverseVarsExpr f c p
traverseVarsTy f c (TFam fam args) = TFam fam <$> traverse (traverseVarsTy f c) args
traverseVarsTy _ _ (TCon d) = pure (TCon d)
traverseVarsTy _ _ (TPrim p) = pure (TPrim p)
traverseVarsTy f c (TApp fun a) = TApp <$> traverseVarsTy f c fun <*> traverseVarsTy f c a
traverseVarsTy f c (TCast t rco) = TCast <$> traverseVarsTy f c t <*> traverseVarsRCo f c rco
traverseVarsTy f c (TCo co) = TCo <$> traverseVarsCo f c co
traverseVarsTy f c (TPro d i ts fs) =
    TPro d i <$> traverse (traverseVarsTy f c) ts <*> traverse (traverseVarsTy f c) fs
traverseVarsTy f c (TTm e) = TTm <$> traverseVarsExpr f c e

-- | Traverse de Bruijn variables inside a nominal coercion with the current binder depth.
traverseVarsCo :: (Applicative f) => (Int -> Nat -> f Nat) -> Int -> Co -> f Co
traverseVarsCo f c (CoVar x) = CoVar <$> f c x
traverseVarsCo f c (CoRefl t) = CoRefl <$> traverseVarsTy f c t
traverseVarsCo f c (CoSym co) = CoSym <$> traverseVarsCo f c co
traverseVarsCo f c (CoTrans c1 c2) = CoTrans <$> traverseVarsCo f c c1 <*> traverseVarsCo f c c2
traverseVarsCo f c (CoFamily fam i ts as) =
    CoFamily fam i <$> traverse (traverseVarsTy f c) ts <*> traverse (traverseVarsTy f c) as
traverseVarsCo f c (CoFamilyCong fam cs) = CoFamilyCong fam <$> traverse (traverseVarsCo f c) cs
traverseVarsCo f c (CoCon d ks) = CoCon d <$> traverse (traverseVarsCo f c) ks
traverseVarsCo f c (CoApp c1 c2) = CoApp <$> traverseVarsCo f c c1 <*> traverseVarsCo f c c2
traverseVarsCo f c (CoAppL co) = CoAppL <$> traverseVarsCo f c co
traverseVarsCo f c (CoAppR co) = CoAppR <$> traverseVarsCo f c co
traverseVarsCo f c (CoPro d i ts ks) =
    CoPro d i <$> traverse (traverseVarsTy f c) ts <*> traverse (traverseVarsCo f c) ks
traverseVarsCo f c (CoStep e1 e2) = CoStep <$> traverseVarsExpr f c e1 <*> traverseVarsExpr f c e2
traverseVarsCo f c (CoNth n co) = CoNth n <$> traverseVarsCo f c co
traverseVarsCo f c (CoField j n xs kos es co) =
    CoField j n
        <$> traverse (traverseVarsTy f c) xs
        <*> traverse (traverseVarsRArg f c) kos
        <*> traverse (traverseVarsExpr f c) es
        <*> traverseVarsCo f c co
traverseVarsCo f c (CoCaseR i k1 k2 r s0 ks) =
    CoCaseR
        <$> traverseVarsCo f c i
        <*> traverseVarsCo f c k1
        <*> traverseVarsCo f c k2
        <*> traverseVarsCo f c r
        <*> traverseVarsCo f c s0
        <*> traverse (traverseVarsCo f c) ks
traverseVarsCo f c (CoCase r s0 ks) =
    CoCase <$> traverseVarsCo f c r <*> traverseVarsCo f c s0 <*> traverse (traverseVarsCo f c) ks
traverseVarsCo f c (CoCall fun ks) = CoCall <$> traverseVarsExpr f c fun <*> traverse (traverseVarsCo f c) ks
traverseVarsCo f c (CoFieldR j n xs kos es rco) =
    CoFieldR j n
        <$> traverse (traverseVarsTy f c) xs
        <*> traverse (traverseVarsRArg f c) kos
        <*> traverse (traverseVarsExpr f c) es
        <*> traverseVarsRCo f c rco
traverseVarsCo f c (CoCoArrL rco) = CoCoArrL <$> traverseVarsRCo f c rco
traverseVarsCo f c (CoCoArrR rco) = CoCoArrR <$> traverseVarsRCo f c rco
traverseVarsCo f c (CoAllDom rco) = CoAllDom <$> traverseVarsRCo f c rco
traverseVarsCo f c (CoArr mf c1 c2) =
    CoArr <$> traverseVarsTy f c mf <*> traverseVarsCo f c c1 <*> traverseVarsCo f c c2
traverseVarsCo f c (CoAllFunBody mf fc a b r) =
    CoAllFunBody
        <$> traverseVarsTy f c mf
        <*> traverseVarsCo f c fc
        <*> traverseVarsKind f c a
        <*> traverseVarsKind f (c + 1) b
        <*> traverseVarsTy f (c + 1) r
traverseVarsCo f c (CoAllIndexDom mf m dc r) =
    CoAllIndexDom
        <$> traverseVarsTy f c mf
        <*> traverseVarsTy f c m
        <*> traverseVarsCo f c dc
        <*> traverseVarsTy f c r
traverseVarsCo f c (CoAllFunFlag mf fc a b r) =
    CoAllFunFlag
        <$> traverseVarsTy f c mf
        <*> traverseVarsCo f c fc
        <*> traverseVarsKind f c a
        <*> traverseVarsKind f (c + 1) b
        <*> traverseVarsTy f c r
traverseVarsCo f c (CoAll mf ka co) =
    CoAll <$> traverseVarsTy f c mf <*> traverseVarsKind f c ka <*> traverseVarsCo f (c + 1) co
traverseVarsCo f c (CoExists flag co) = CoExists flag <$> traverseVarsCo f c co
traverseVarsCo f c (CoPi vl vr a co) = CoPi vl vr <$> traverseVarsTy f c a <*> traverseVarsCo f (c + 1) co
traverseVarsCo f c (CoPiD vl vr c1 c2) = CoPiD vl vr <$> traverseVarsCo f c c1 <*> traverseVarsCo f (c + 1) c2
traverseVarsCo f c (CoPiDom co) = CoPiDom <$> traverseVarsCo f c co
traverseVarsCo f c (CoDom co) = CoDom <$> traverseVarsCo f c co
traverseVarsCo f c (CoCod co) = CoCod <$> traverseVarsCo f c co
traverseVarsCo f c (CoInst co t) = CoInst <$> traverseVarsCo f c co <*> traverseVarsTy f c t
traverseVarsCo f c (CoGReflFun t co) = CoGReflFun <$> traverseVarsTy f c t <*> traverseVarsRCo f c co
traverseVarsCo f c (CoGRefl t co) = CoGRefl <$> traverseVarsTy f c t <*> traverseVarsCo f c co

-- | Traverse de Bruijn variables inside a representational coercion with the current binder depth.
traverseVarsRCo :: (Applicative f) => (Int -> Nat -> f Nat) -> Int -> RCo -> f RCo
traverseVarsRCo f c (RCoVar x) = RCoVar <$> f c x
traverseVarsRCo f c (RCoRefl t) = RCoRefl <$> traverseVarsTy f c t
traverseVarsRCo f c (RCoSym r) = RCoSym <$> traverseVarsRCo f c r
traverseVarsRCo f c (RCoTrans r1 r2) = RCoTrans <$> traverseVarsRCo f c r1 <*> traverseVarsRCo f c r2
traverseVarsRCo f c (RCoSub co) = RCoSub <$> traverseVarsCo f c co
traverseVarsRCo f c (RCoNew d ts) = RCoNew d <$> traverse (traverseVarsTy f c) ts
traverseVarsRCo f c (RCoArr mf r1 r2) =
    RCoArr <$> traverseVarsTy f c mf <*> traverseVarsRCo f c r1 <*> traverseVarsRCo f c r2
traverseVarsRCo f c (RCoAll mf ka r) =
    RCoAll <$> traverseVarsTy f c mf <*> traverseVarsKind f c ka <*> traverseVarsRCo f (c + 1) r
traverseVarsRCo f c (RCoReplay a b orig cur) =
    RCoReplay <$> traverseVarsTy f c a <*> traverseVarsTy f c b <*> traverseVarsExpr f c orig <*> traverseVarsExpr f c cur
traverseVarsRCo f c (RCoPackPush l r p co) =
    RCoPackPush <$> traverseVarsTy f c l <*> traverseVarsTy f c r <*> traverseVarsExpr f c p <*> traverseVarsRCo f c co
traverseVarsRCo f c (RCoExists flag r) = RCoExists flag <$> traverseVarsRCo f c r
traverseVarsRCo f c (RCoPi vl vr a r) = RCoPi vl vr <$> traverseVarsTy f c a <*> traverseVarsRCo f (c + 1) r
traverseVarsRCo f c (RCoPiD vl vr c1 r2) =
    RCoPiD vl vr <$> traverseVarsCo f c c1 <*> traverseVarsRCo f (c + 1) r2
traverseVarsRCo f c (RCoCon d rargs) = RCoCon d <$> traverse (traverseVarsRArg f c) rargs
traverseVarsRCo f c (RCoApp r co) = RCoApp <$> traverseVarsRCo f c r <*> traverseVarsCo f c co
traverseVarsRCo f c (RCoDom r) = RCoDom <$> traverseVarsRCo f c r
traverseVarsRCo f c (RCoCod r) = RCoCod <$> traverseVarsRCo f c r
traverseVarsRCo f c (RCoInst r t) = RCoInst <$> traverseVarsRCo f c r <*> traverseVarsTy f c t
traverseVarsRCo f c (RCoInstK r t) = RCoInstK <$> traverseVarsRCo f c r <*> traverseVarsTy f c t
traverseVarsRCo f c (RCoInstArr r t) = RCoInstArr <$> traverseVarsRCo f c r <*> traverseVarsTy f c t
traverseVarsRCo f c (RCoPiDom r) = RCoPiDom <$> traverseVarsRCo f c r
traverseVarsRCo f c (RCoFunDom r) = RCoFunDom <$> traverseVarsRCo f c r
traverseVarsRCo f c (RCoRCoArrL r) = RCoRCoArrL <$> traverseVarsRCo f c r
traverseVarsRCo f c (RCoRCoArrR r) = RCoRCoArrR <$> traverseVarsRCo f c r
traverseVarsRCo f c (RCoInstR r e) = RCoInstR <$> traverseVarsRCo f c r <*> traverseVarsExpr f c e
traverseVarsRCo f c (RCoFunInst r e) = RCoFunInst <$> traverseVarsRCo f c r <*> traverseVarsExpr f c e
traverseVarsRCo f c (RCoCoInst r co) = RCoCoInst <$> traverseVarsRCo f c r <*> traverseVarsCo f c co
traverseVarsRCo f c (RCoRCoInst r co) = RCoRCoInst <$> traverseVarsRCo f c r <*> traverseVarsRCo f c co
traverseVarsRCo f c (RCoField j n xs kos es r) =
    RCoField j n
        <$> traverse (traverseVarsTy f c) xs
        <*> traverse (traverseVarsRArg f c) kos
        <*> traverse (traverseVarsExpr f c) es
        <*> traverseVarsRCo f c r

-- | Traverse de Bruijn variables inside a representational argument with the current binder depth.
traverseVarsRArg :: (Applicative f) => (Int -> Nat -> f Nat) -> Int -> RArg -> f RArg
traverseVarsRArg f c (RANom co) = RANom <$> traverseVarsCo f c co
traverseVarsRArg f c (RARep r) = RARep <$> traverseVarsRCo f c r
traverseVarsRArg f c (RAPhant t1 t2) = RAPhant <$> traverseVarsTy f c t1 <*> traverseVarsTy f c t2

-- | Traverse de Bruijn variables inside an expression with the current binder depth.
traverseVarsExpr :: (Applicative f) => (Int -> Nat -> f Nat) -> Int -> Expr -> f Expr
traverseVarsExpr _ _ (EMatch m) = pure (EMatch m)
traverseVarsExpr f c (EVar x) = EVar <$> f c x
traverseVarsExpr f c (ELam a b) = ELam <$> traverseVarsTy f c a <*> traverseVarsExpr f (c + 1) b
traverseVarsExpr f c (ELamR vis a b) = ELamR vis <$> traverseVarsTy f c a <*> traverseVarsExpr f (c + 1) b
traverseVarsExpr f c (EApp fun e) = EApp <$> traverseVarsExpr f c fun <*> traverseVarsExpr f c e
traverseVarsExpr f c (ETLam ka b) = ETLam <$> traverseVarsKind f c ka <*> traverseVarsExpr f (c + 1) b
traverseVarsExpr f c (ETApp e t) = ETApp <$> traverseVarsExpr f c e <*> traverseVarsTy f c t
traverseVarsExpr f c (ECoLam t1 t2 b) =
    ECoLam <$> traverseVarsTy f c t1 <*> traverseVarsTy f c t2 <*> traverseVarsExpr f (c + 1) b
traverseVarsExpr f c (ECoLamR t1 t2 b) =
    ECoLamR <$> traverseVarsTy f c t1 <*> traverseVarsTy f c t2 <*> traverseVarsExpr f (c + 1) b
traverseVarsExpr f c (EPack ty w e) = EPack <$> traverseVarsTy f c ty <*> traverseVarsTy f c w <*> traverseVarsExpr f c e
traverseVarsExpr f c (EUnpack t p r body) =
    EUnpack <$> traverseVarsTy f c t <*> traverseVarsExpr f c p <*> traverseVarsTy f c r <*> traverseVarsExpr f (c + 2) body
traverseVarsExpr f c (EObservedField t p q) =
    EObservedField <$> traverseVarsTy f c t <*> traverseVarsExpr f c p <*> traverseVarsExpr f c q
traverseVarsExpr f c (EPrivateField t p q) =
    EPrivateField <$> traverseVarsTy f c t <*> traverseVarsExpr f c p <*> traverseVarsExpr f c q
traverseVarsExpr f c (EObservedCase t p e r arms) =
    EObservedCase
        <$> traverseVarsTy f c t
        <*> traverseVarsExpr f c p
        <*> traverseVarsExpr f c e
        <*> traverseVarsTy f c r
        <*> traverse (traverseVarsExpr f (c + 2)) arms
traverseVarsExpr f c (EUnpackNested t e r arms) =
    EUnpackNested
        <$> traverseVarsTy f c t
        <*> traverseVarsExpr f c e
        <*> traverseVarsTy f c r
        <*> traverse (traverseVarsExpr f (c + 2)) arms
traverseVarsExpr f c (EUnpackCase t e r arms) =
    EUnpackCase
        <$> traverseVarsTy f c t
        <*> traverseVarsExpr f c e
        <*> traverseVarsTy f c r
        <*> traverse (traverseVarsExpr f (c + 1)) arms
traverseVarsExpr f c (EUnpackPack ty w e body) =
    EUnpackPack
        <$> traverseVarsTy f c ty
        <*> traverseVarsTy f c w
        <*> traverseVarsExpr f c e
        <*> traverseVarsExpr f (c + 2) body
traverseVarsExpr f c (ECoApp e co) = ECoApp <$> traverseVarsExpr f c e <*> traverseVarsCo f c co
traverseVarsExpr f c (ECoAppR e co) = ECoAppR <$> traverseVarsExpr f c e <*> traverseVarsRCo f c co
traverseVarsExpr f c (ECast e co) = ECast <$> traverseVarsExpr f c e <*> traverseVarsCo f c co
traverseVarsExpr f c (ECastR e r) = ECastR <$> traverseVarsExpr f c e <*> traverseVarsRCo f c r
traverseVarsExpr f c (ECon d i ts ord xs kos es) =
    ECon d i
        <$> traverse (traverseVarsTy f c) ts
        <*> pure ord
        <*> traverse (traverseVarsTy f c) xs
        <*> traverse (traverseVarsRArg f c) kos
        <*> traverse (traverseVarsExpr f c) es
traverseVarsExpr f c (ECaseMatch e r m u) =
    ECaseMatch <$> traverseVarsExpr f c e <*> traverseVarsTy f c r <*> traverseVarsExpr f c m <*> traverseVarsExpr f c u
traverseVarsExpr f c (ECaseLit e r keys alts def) =
    ECaseLit
        <$> traverseVarsExpr f c e
        <*> traverseVarsTy f c r
        <*> pure keys
        <*> traverse (traverseVarsExpr f (c + 1)) alts
        <*> traverseVarsExpr f (c + 1) def
traverseVarsExpr f c (ECase e r alts) =
    ECase <$> traverseVarsExpr f c e <*> traverseVarsTy f c r <*> traverse (traverseVarsExpr f c) alts
traverseVarsExpr f c (ECaseR i e co r alts) =
    ECaseR
        <$> traverseVarsTy f c i
        <*> traverseVarsExpr f c e
        <*> traverseVarsCo f c co
        <*> traverseVarsTy f c r
        <*> traverse (traverseVarsExpr f c) alts
traverseVarsExpr f c (ELet a e b) =
    ELet <$> traverseVarsTy f c a <*> traverseVarsExpr f c e <*> traverseVarsExpr f (c + 1) b
traverseVarsExpr _ _ (ELit l) = pure (ELit l)
traverseVarsExpr f c (EFix a e) = EFix <$> traverseVarsTy f c a <*> traverseVarsExpr f (c + 1) e
traverseVarsExpr f c (ETy t) = ETy <$> traverseVarsTy f c t
traverseVarsExpr f c (EAbsurd r co) = EAbsurd <$> traverseVarsTy f c r <*> traverseVarsCo f c co

-- ---------------------------------------------------------------------------
-- Signature merging and module-graph linking
-- ---------------------------------------------------------------------------

data PlacedMod = PlacedMod
    { pmOrig :: !OhsModule
    , pmFingerprint :: Fingerprint
    -- ^ Lazy: only a module that another module imports needs it.
    , pmDeclMap :: !(IntMap.IntMap Int)
    , pmBaseLevel :: !Int
    , pmSlotWidth :: !Int
    }

data LinkState = LinkState
    { lsDecls :: !(IntMap.IntMap Decl)
    , lsNextDecl :: !Int
    , lsTotalSlots :: !Int
    , lsPlaced :: !(Map.Map String PlacedMod)
    , lsLinkedRev :: ![LinkedModule]
    }

emptyLinkState :: LinkState
emptyLinkState = LinkState IntMap.empty 0 0 Map.empty []

validateOhsBindings :: String -> [OhsBinding] -> Either String ()
validateOhsBindings modName = mapM_ checkOne
  where
    checkOne b = case ohbStatus b of
        OhsSkipped -> Right ()
        OhsAssumed -> case ohbType b of
            Just _ -> Right ()
            Nothing -> Left (modName ++ "." ++ ohbName b ++ ": assumed binding missing type in .ohs")
        OhsVerified -> case (ohbType b, ohbBody b) of
            (Just _, Just _) -> Right ()
            _ -> Left (modName ++ "." ++ ohbName b ++ ": verified binding missing type or body in .ohs")
        OhsTransparent -> case (ohbType b, ohbBody b) of
            (Just _, Just _) -> Right ()
            _ -> Left (modName ++ "." ++ ohbName b ++ ": transparent binding missing type or body in .ohs")

{- | Compute a verified prefix declaration map when @m@'s signature starts with
the linked signature of its declared 'ohsImports'.
-}
computePrefixMap :: LinkState -> OhsModule -> Maybe (IntMap.IntMap Int)
computePrefixMap st m
    | null (ohsImports m) = Nothing
    | otherwise = do
        impPlaced <- mapM ((`Map.lookup` lsPlaced st) . oiModule) (ohsImports m)
        Right impSt <- Just (foldM linkOneModule emptyLinkState (map pmOrig impPlaced))
        let impLen = lsNextDecl impSt
            impSig = [lsDecls impSt IntMap.! k | k <- [0 .. impLen - 1]]
        if length (ohsSig m) < impLen || take impLen (ohsSig m) /= impSig
            then Nothing
            else do
                let rawPairs =
                        [ (impIdx, actualIdx)
                        | impLm <- reverse (lsLinkedRev impSt)
                        , Just placed <- [Map.lookup (lmName impLm) (lsPlaced st)]
                        , (origIdx, impIdx) <- IntMap.toList (lmDeclMap impLm)
                        , Just actualIdx <- [IntMap.lookup origIdx (pmDeclMap placed)]
                        ]
                    candMap = IntMap.fromList rawPairs
                    targets = IntSet.fromList (IntMap.elems candMap)
                    consistent =
                        IntMap.size candMap == impLen
                            && IntSet.size targets == impLen
                            && all
                                ( \(k, d) ->
                                    case IntMap.lookup k candMap >>= (`IntMap.lookup` lsDecls st) of
                                        Just existing -> remapDecl candMap d == Right existing
                                        Nothing -> False
                                )
                                (zip [0 ..] impSig)
                if consistent then Just candMap else Nothing

{- | Merge one module's signature into the combined signature, returning an
injective map from local declaration indices to merged indices.
-}
mergeSig ::
    IntMap.IntMap Decl ->
    Int ->
    Maybe (IntMap.IntMap Int) ->
    Sig ->
    Either String (IntMap.IntMap Decl, Int, IntMap.IntMap Int)
mergeSig accDecls0 next0 mPrefix modSig = do
    let modLen = length modSig
        modArr = IntMap.fromList (zip [0 ..] modSig)
    -- Verify all internal declaration references stay within modSig.
    mapM_
        ( \(i, d) ->
            let bad = [r | r <- IntSet.toList (declRefs d), r < 0 || r >= modLen]
             in unless (null bad) $
                    Left ("declaration " ++ show i ++ " references out-of-bounds declaration(s): " ++ show bad)
        )
        (zip [0 ..] modSig)
    case (next0, mPrefix) of
        (0, Nothing) ->
            let idMap = IntMap.fromList [(i, i) | i <- [0 .. modLen - 1]]
             in Right (modArr, modLen, idMap)
        _ -> do
            let initMap = maybe IntMap.empty id mPrefix
                initUsed = IntSet.fromList (IntMap.elems initMap)
                remIdxs = [i | i <- [0 .. modLen - 1], not (IntMap.member i initMap)]
                remSet = IntSet.fromList remIdxs
                nodes =
                    [ (i, i, [r | r <- IntSet.toList (declRefs (modArr IntMap.! i)), r `IntSet.member` remSet])
                    | i <- remIdxs
                    ]
                sccs = stronglyConnComp nodes
            (decls1, next1, dm1, _) <- foldM (placeScc modArr) (accDecls0, next0, initMap, initUsed) sccs
            Right (decls1, next1, dm1)
  where
    placeScc modArr (decls, next, dm, used) scc = case scc of
        AcyclicSCC i -> placeSingle modArr (decls, next, dm, used) i
        CyclicSCC [i] -> placeSingle modArr (decls, next, dm, used) i
        CyclicSCC is -> placeMutual modArr (decls, next, dm, used) is

    placeSingle modArr (decls, next, dm, used) i =
        let d = modArr IntMap.! i
            matches j =
                not (j `IntSet.member` used)
                    && remapDecl (IntMap.insert i j dm) d == Right (decls IntMap.! j)
         in case filter matches [0 .. next - 1] of
                j : _ ->
                    Right (decls, next, IntMap.insert i j dm, IntSet.insert j used)
                [] -> do
                    let dm' = IntMap.insert i next dm
                    d' <- remapDecl dm' d
                    Right (IntMap.insert next d' decls, next + 1, dm', IntSet.insert next used)

    placeMutual modArr (decls, next, dm, used) is =
        let k = length is
            unusedIdxs = [j | j <- [0 .. next - 1], not (j `IntSet.member` used)]
            unusedSet = IntSet.fromList unusedIdxs
            existingSccs =
                [ js
                | CyclicSCC js <-
                    stronglyConnComp
                        [ (j, j, [r | r <- IntSet.toList (declRefs (decls IntMap.! j)), r `IntSet.member` unusedSet])
                        | j <- unusedIdxs
                        ]
                , length js == k
                ]
            candMappings =
                [ zip is perm
                | js <- existingSccs
                , perm <- if k <= 4 then permutations js else [js]
                ]
            matchesCand pairs =
                let dmCand = foldr (uncurry IntMap.insert) dm pairs
                 in all (\i -> remapDecl dmCand (modArr IntMap.! i) == Right (decls IntMap.! (dmCand IntMap.! i))) is
         in case filter matchesCand candMappings of
                pairs : _ ->
                    let dm' = foldr (uncurry IntMap.insert) dm pairs
                        used' = foldr (IntSet.insert . snd) used pairs
                     in Right (decls, next, dm', used')
                [] -> do
                    let pairs = zip is [next .. next + k - 1]
                        dm' = foldr (uncurry IntMap.insert) dm pairs
                        used' = foldr (IntSet.insert . snd) used pairs
                    remapped <- mapM (\i -> (,) (dm' IntMap.! i) <$> remapDecl dm' (modArr IntMap.! i)) is
                    let decls' = foldr (uncurry IntMap.insert) decls remapped
                    Right (decls', next + k, dm', used')

-- | Link one module into the accumulated link state.
linkOneModule :: LinkState -> OhsModule -> Either String LinkState
linkOneModule st m = do
    let name = ohsModuleName m
    unless (not (Map.member name (lsPlaced st))) $
        Left ("duplicate module name in link set: " ++ name)
    validateOhsBindings name (ohsBindings m)
    -- Verify every declared import is already present, unique and pinned to
    -- the placed module. See Note [Pinned .ohs imports] in "DHCoreHost.OHS".
    (expectedBase, levelMap) <- buildImportLevelMap name (lsPlaced st) (ohsImports m)
    let mPrefix = computePrefixMap st m
    (decls', next', declMap) <- mergeSig (lsDecls st) (lsNextDecl st) mPrefix (ohsSig m)
    let currentTotal = lsTotalSlots st
        stepBinding (localSlots, accRev) b = do
            bDecl <- remapBinding declMap b
            let varMap c x =
                    let xi = natToInt x
                     in if xi < c + localSlots
                            then toNat xi
                            else
                                let relIdx = xi - c - localSlots
                                 in if relIdx < expectedBase
                                        then
                                            let expLvl = expectedBase - 1 - relIdx
                                                actualLvl = IntMap.findWithDefault expLvl expLvl levelMap
                                             in toNat (c + currentTotal + localSlots - 1 - actualLvl)
                                        else toNat (xi + currentTotal)
                bFinal =
                    if expectedBase == currentTotal && all (\(k, v) -> k == v) (IntMap.toList levelMap)
                        then bDecl
                        else reindexBinding varMap bDecl
                !localSlots' = localSlots + bindingSlotWidth (ohbStatus bFinal)
            Right (localSlots', bFinal : accRev)
    (modWidth, bindsRev) <- foldM stepBinding (0, []) (ohsBindings m)
    let placed =
            PlacedMod
                { pmOrig = m
                , pmFingerprint = ohsFingerprint m
                , pmDeclMap = declMap
                , pmBaseLevel = currentTotal
                , pmSlotWidth = modWidth
                }
        lm =
            LinkedModule
                { lmName = name
                , lmOptLevel = ohsOptLevel m
                , lmSafeMode = ohsSafeMode m
                , lmImports = map oiModule (ohsImports m)
                , lmDeclMap = declMap
                , lmBaseLevel = currentTotal
                , lmSlotWidth = modWidth
                , lmBindings = reverse bindsRev
                }
    Right
        LinkState
            { lsDecls = decls'
            , lsNextDecl = next'
            , lsTotalSlots = currentTotal + modWidth
            , lsPlaced = Map.insert name placed (lsPlaced st)
            , lsLinkedRev = lm : lsLinkedRev st
            }

buildImportLevelMap ::
    String ->
    Map.Map String PlacedMod ->
    [OhsImport] ->
    Either String (Int, IntMap.IntMap Int)
buildImportLevelMap modName placed = go 0 IntMap.empty Map.empty
  where
    go !expOff !lmap _ [] = Right (expOff, lmap)
    go !expOff !lmap !seen (OhsImport imp pin : rest)
        | Map.member imp seen =
            Left ("duplicate import " ++ imp ++ " in module " ++ modName)
        | otherwise = case Map.lookup imp placed of
            Nothing ->
                Left ("missing imported .ohs dependency: " ++ imp ++ " (required by " ++ modName ++ ")")
            Just pm
                | pmFingerprint pm /= pin ->
                    Left
                        ( "fingerprint mismatch for import "
                            ++ imp
                            ++ " of "
                            ++ modName
                            ++ ": "
                            ++ modName
                            ++ " was exported against "
                            ++ show pin
                            ++ ", the linked "
                            ++ imp
                            ++ " has "
                            ++ show (pmFingerprint pm)
                        )
            Just pm ->
                let w = pmSlotWidth pm
                    base = pmBaseLevel pm
                    lmap' =
                        foldr
                            (\k acc -> IntMap.insert (expOff + k) (base + k) acc)
                            lmap
                            [0 .. w - 1]
                 in go (expOff + w) lmap' (Map.insert imp () seen) rest

linkStateSig :: LinkState -> Sig
linkStateSig st = [lsDecls st IntMap.! i | i <- [0 .. lsNextDecl st - 1]]

-- | Link a topological list of upstream @.ohs@ modules alone (for exporter seeding).
linkUpstreamOhs :: [OhsModule] -> Either String LinkedUpstream
linkUpstreamOhs ups = do
    st <- foldM linkOneModule emptyLinkState ups
    Right
        LinkedUpstream
            { luSig = linkStateSig st
            , luModules = reverse (lsLinkedRev st)
            , luTotalSlots = lsTotalSlots st
            }

-- | Link a topological list of upstream @.ohs@ modules with a target @.ohs@ module.
linkOhsModules :: [OhsModule] -> OhsModule -> Either String LinkedOhs
linkOhsModules ups target = do
    stUp <- foldM linkOneModule emptyLinkState ups
    stAll <- linkOneModule stUp target
    case lsLinkedRev stAll of
        tMod : revUps ->
            Right
                LinkedOhs
                    { loSig = linkStateSig stAll
                    , loUpstreams = reverse revUps
                    , loTarget = tMod
                    }
        [] -> Left "internal linking error: empty linked module list"

-- ---------------------------------------------------------------------------
-- Independent verification of linked .ohs modules (never trusting disk flags)
-- ---------------------------------------------------------------------------

-- | Verify every binding of one linked module into an existing 'CheckedEnv'.
verifyLinkedModule :: CheckedEnv -> LinkedModule -> Either String CheckedEnv
verifyLinkedModule env0 lm = foldM step env0 (lmBindings lm)
  where
    qual b = lmName lm ++ "." ++ ohbName b
    step env b = case ohbStatus b of
        OhsSkipped -> Right env
        OhsAssumed -> case ohbType b of
            Nothing -> Left (qual b ++ ": assumed binding missing type in .ohs")
            Just ty -> case extendAssumedInEnv env (qual b) ty (ohbReason b) of
                CheckPassed env' _ _ -> Right env'
                CheckFailed _ msg -> Left ("verification failed in " ++ lmName lm ++ ": " ++ msg)
                CheckScopeError msg -> Left ("scope error in " ++ lmName lm ++ ": " ++ msg)
        st -> case (ohbType b, ohbBody b) of
            (Just ty, Just expr) -> case checkAndExtendEnv env (qual b) st ty expr of
                CheckPassed env' _ _ -> Right env'
                CheckFailed _ msg -> Left ("verification failed in " ++ lmName lm ++ ": " ++ msg)
                CheckScopeError msg -> Left ("scope error in " ++ lmName lm ++ ": " ++ msg)
            _ -> Left (qual b ++ ": verified binding missing type or body in .ohs")

{- | Validate the merged signature and independently verify every upstream
@.ohs@ module into one 'CheckedEnv', never trusting 'ohsKernelChecked'.
-}
verifyLinkedUpstreams :: Bool -> Bool -> Bool -> LinkedOhs -> Either String CheckedEnv
verifyLinkedUpstreams keepBodies evalEnabled trackAssumptions linked =
    verifyUpstreamModules keepBodies evalEnabled trackAssumptions (loSig linked) (loUpstreams linked)

{- | Validate a signature and independently verify the given upstream modules
into one 'CheckedEnv'. The signature must extend the signature of the modules.
-}
verifyUpstreamModules :: Bool -> Bool -> Bool -> Sig -> [LinkedModule] -> Either String CheckedEnv
verifyUpstreamModules keepBodies evalEnabled trackAssumptions sig ups = do
    -- Keep bodies for cross-module closure when evalEnabled is set, but defer
    -- closed-term evaluation until target-module checking.
    env0 <- initCheckedEnv (keepBodies || evalEnabled) False trackAssumptions sig
    envUp <- foldM verifyLinkedModule env0 ups
    Right (setCheckedEnvEval evalEnabled envUp)

{- | Link and independently verify all upstream @.ohs@ modules and the target
@.ohs@ module from scratch into one combined 'CheckedEnv'.
-}
checkLinkedOhs :: Bool -> Bool -> Bool -> [OhsModule] -> OhsModule -> Either String (LinkedOhs, CheckedEnv)
checkLinkedOhs keepBodies evalEnabled trackAssumptions ups target = do
    linked <- linkOhsModules ups target
    envUp <- verifyLinkedUpstreams keepBodies evalEnabled trackAssumptions linked
    envFinal <- verifyLinkedModule envUp (loTarget linked)
    Right (linked, envFinal)
