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
-- Declaration-index collection
-- ---------------------------------------------------------------------------

declRefs :: Decl -> IntSet.IntSet
declRefs (MkDecl ks cons) =
    IntSet.unions (map kindRefs ks ++ map conRefs cons)
declRefs (MkNewDecl ks rep) =
    IntSet.unions (tyRefs rep : map kindRefs ks)
declRefs (MkFamilyDecl ks _ rules) =
    IntSet.unions (map kindRefs ks ++ map ruleRefs rules)

conRefs :: Con -> IntSet.IntSet
conRefs (MkCon slots) = IntSet.unions (map slotRefs slots)

slotRefs :: Slot -> IntSet.IntSet
slotRefs (SEx k) = kindRefs k
slotRefs (SEq (MkEqn l r)) = IntSet.union (tyRefs l) (tyRefs r)
slotRefs (SEqR (MkEqn l r)) = IntSet.union (tyRefs l) (tyRefs r)
slotRefs (SField t) = tyRefs t
slotRefs (SPrimField _) = IntSet.empty
slotRefs (SRField t) = tyRefs t

ruleRefs :: FamilyRule -> IntSet.IntSet
ruleRefs (MkFamilyRule ks pats rhs) =
    IntSet.unions (tyRefs rhs : map kindRefs ks ++ map patRefs pats)

patRefs :: FamilyPat -> IntSet.IntSet
patRefs Capture = IntSet.empty
patRefs (Constructor d ps) = IntSet.insert (natToInt d) (IntSet.unions (map patRefs ps))

kindRefs :: Kind -> IntSet.IntSet
kindRefs KType = IntSet.empty
kindRefs (KUnboxed _) = IntSet.empty
kindRefs (KTy t) = tyRefs t
kindRefs (KFun m k1 k2) = IntSet.unions [tyRefs m, kindRefs k1, kindRefs k2]

tyRefs :: Ty -> IntSet.IntSet
tyRefs (TVar _) = IntSet.empty
tyRefs TMatchability = IntSet.empty
tyRefs (TArr m a b) = IntSet.unions [tyRefs m, tyRefs a, tyRefs b]
tyRefs (TAll m k b) = IntSet.unions [tyRefs m, kindRefs k, tyRefs b]
tyRefs (TExists _ k b) = IntSet.union (kindRefs k) (tyRefs b)
tyRefs (TPi _ a b) = IntSet.union (tyRefs a) (tyRefs b)
tyRefs (TCoArr t1 t2 b) = IntSet.unions [tyRefs t1, tyRefs t2, tyRefs b]
tyRefs (TCoArrR t1 t2 b) = IntSet.unions [tyRefs t1, tyRefs t2, tyRefs b]
tyRefs (TCon d) = IntSet.singleton (natToInt d)
tyRefs (TFam f args) = IntSet.insert (natToInt f) (IntSet.unions (map tyRefs args))
tyRefs (THidden e) = exprRefs e
tyRefs (TPrim _) = IntSet.empty
tyRefs (TApp f a) = IntSet.union (tyRefs f) (tyRefs a)
tyRefs (TCast u rco) = IntSet.union (tyRefs u) (rcoRefs rco)
tyRefs (TCo co) = coRefs co
tyRefs (TPro d _ ts fs) = IntSet.insert (natToInt d) (IntSet.unions (map tyRefs ts ++ map tyRefs fs))
tyRefs (TTm e) = exprRefs e

coRefs :: Co -> IntSet.IntSet
coRefs (CoVar _) = IntSet.empty
coRefs (CoRefl t) = tyRefs t
coRefs (CoSym c) = coRefs c
coRefs (CoTrans c1 c2) = IntSet.union (coRefs c1) (coRefs c2)
coRefs (CoCon d cs) = IntSet.insert (natToInt d) (IntSet.unions (map coRefs cs))
coRefs (CoFamily f _ sub lhs) = IntSet.insert (natToInt f) (IntSet.unions (map tyRefs sub ++ map tyRefs lhs))
coRefs (CoFamilyCong f cs) = IntSet.insert (natToInt f) (IntSet.unions (map coRefs cs))
coRefs (CoApp c1 c2) = IntSet.union (coRefs c1) (coRefs c2)
coRefs (CoAppL c) = coRefs c
coRefs (CoAppR c) = coRefs c
coRefs (CoPro d _ ts cs) = IntSet.insert (natToInt d) (IntSet.unions (map tyRefs ts ++ map coRefs cs))
coRefs (CoStep e1 e2) = IntSet.union (exprRefs e1) (exprRefs e2)
coRefs (CoNth _ c) = coRefs c
coRefs (CoField _ _ xs kos es c) =
    IntSet.unions (coRefs c : map tyRefs xs ++ map rargRefs kos ++ map exprRefs es)
coRefs (CoCall f cs) = IntSet.unions (exprRefs f : map coRefs cs)
coRefs (CoCase r s cs) = IntSet.unions (coRefs r : coRefs s : map coRefs cs)
coRefs (CoCaseR i k1 k2 r s cs) =
    IntSet.unions (coRefs i : coRefs k1 : coRefs k2 : coRefs r : coRefs s : map coRefs cs)
coRefs (CoFieldR _ _ xs kos es rco) =
    IntSet.unions (rcoRefs rco : map tyRefs xs ++ map rargRefs kos ++ map exprRefs es)
coRefs (CoCoArrL rco) = rcoRefs rco
coRefs (CoCoArrR rco) = rcoRefs rco
coRefs (CoAllDom rco) = rcoRefs rco
coRefs (CoArr m c1 c2) = IntSet.unions [tyRefs m, coRefs c1, coRefs c2]
coRefs (CoAll m k c) = IntSet.unions [tyRefs m, kindRefs k, coRefs c]
coRefs (CoAllFunFlag m fc k1 k2 b) = IntSet.unions [tyRefs m, coRefs fc, kindRefs k1, kindRefs k2, tyRefs b]
coRefs (CoAllIndexDom m1 m2 dc b) = IntSet.unions [tyRefs m1, tyRefs m2, coRefs dc, tyRefs b]
coRefs (CoAllFunBody m fc k1 k2 b) = IntSet.unions [tyRefs m, coRefs fc, kindRefs k1, kindRefs k2, tyRefs b]
coRefs (CoExists _ c) = coRefs c
coRefs (CoPi _ _ a c) = IntSet.union (tyRefs a) (coRefs c)
coRefs (CoPiD _ _ c1 c2) = IntSet.union (coRefs c1) (coRefs c2)
coRefs (CoPiDom c) = coRefs c
coRefs (CoDom c) = coRefs c
coRefs (CoCod c) = coRefs c
coRefs (CoInst c t) = IntSet.union (coRefs c) (tyRefs t)
coRefs (CoGRefl t c) = IntSet.union (tyRefs t) (coRefs c)
coRefs (CoGReflFun t rco) = IntSet.union (tyRefs t) (rcoRefs rco)

rcoRefs :: RCo -> IntSet.IntSet
rcoRefs (RCoVar _) = IntSet.empty
rcoRefs (RCoRefl t) = tyRefs t
rcoRefs (RCoPackPush t1 t2 e r) = IntSet.unions [tyRefs t1, tyRefs t2, exprRefs e, rcoRefs r]
rcoRefs (RCoReplay t1 t2 e1 e2) = IntSet.unions [tyRefs t1, tyRefs t2, exprRefs e1, exprRefs e2]
rcoRefs (RCoSym r) = rcoRefs r
rcoRefs (RCoTrans r1 r2) = IntSet.union (rcoRefs r1) (rcoRefs r2)
rcoRefs (RCoSub c) = coRefs c
rcoRefs (RCoNew d ts) = IntSet.insert (natToInt d) (IntSet.unions (map tyRefs ts))
rcoRefs (RCoArr m r1 r2) = IntSet.unions [tyRefs m, rcoRefs r1, rcoRefs r2]
rcoRefs (RCoAll m k r) = IntSet.unions [tyRefs m, kindRefs k, rcoRefs r]
rcoRefs (RCoExists _ r) = rcoRefs r
rcoRefs (RCoPi _ _ a r) = IntSet.union (tyRefs a) (rcoRefs r)
rcoRefs (RCoPiD _ _ c r) = IntSet.union (coRefs c) (rcoRefs r)
rcoRefs (RCoCon d args) = IntSet.insert (natToInt d) (IntSet.unions (map rargRefs args))
rcoRefs (RCoApp r c) = IntSet.union (rcoRefs r) (coRefs c)
rcoRefs (RCoDom r) = rcoRefs r
rcoRefs (RCoCod r) = rcoRefs r
rcoRefs (RCoInst r t) = IntSet.union (rcoRefs r) (tyRefs t)
rcoRefs (RCoInstK r t) = IntSet.union (rcoRefs r) (tyRefs t)
rcoRefs (RCoInstArr r t) = IntSet.union (rcoRefs r) (tyRefs t)
rcoRefs (RCoPiDom r) = rcoRefs r
rcoRefs (RCoFunDom r) = rcoRefs r
rcoRefs (RCoFunInst r e) = IntSet.union (rcoRefs r) (exprRefs e)
rcoRefs (RCoInstR r e) = IntSet.union (rcoRefs r) (exprRefs e)
rcoRefs (RCoCoInst r c) = IntSet.union (rcoRefs r) (coRefs c)
rcoRefs (RCoRCoArrL r) = rcoRefs r
rcoRefs (RCoRCoArrR r) = rcoRefs r
rcoRefs (RCoRCoInst r1 r2) = IntSet.union (rcoRefs r1) (rcoRefs r2)
rcoRefs (RCoField _ _ xs kos es r) =
    IntSet.unions (rcoRefs r : map tyRefs xs ++ map rargRefs kos ++ map exprRefs es)

rargRefs :: RArg -> IntSet.IntSet
rargRefs (RANom c) = coRefs c
rargRefs (RARep r) = rcoRefs r
rargRefs (RAPhant t1 t2) = IntSet.union (tyRefs t1) (tyRefs t2)

exprRefs :: Expr -> IntSet.IntSet
exprRefs (EVar _) = IntSet.empty
exprRefs (EMatch _) = IntSet.empty
exprRefs (ELam a b) = IntSet.union (tyRefs a) (exprRefs b)
exprRefs (ELamR _ a b) = IntSet.union (tyRefs a) (exprRefs b)
exprRefs (EApp f a) = IntSet.union (exprRefs f) (exprRefs a)
exprRefs (ETLam k b) = IntSet.union (kindRefs k) (exprRefs b)
exprRefs (ETApp e t) = IntSet.union (exprRefs e) (tyRefs t)
exprRefs (ECoLam t1 t2 b) = IntSet.unions [tyRefs t1, tyRefs t2, exprRefs b]
exprRefs (ECoLamR t1 t2 b) = IntSet.unions [tyRefs t1, tyRefs t2, exprRefs b]
exprRefs (EPack d w e) = IntSet.unions [tyRefs d, tyRefs w, exprRefs e]
exprRefs (EUnpackPack d w e b) = IntSet.unions [tyRefs d, tyRefs w, exprRefs e, exprRefs b]
exprRefs (EUnpackCase sc p r arms) = IntSet.unions (tyRefs sc : exprRefs p : tyRefs r : map exprRefs arms)
exprRefs (EUnpackNested sc p r arms) = IntSet.unions (tyRefs sc : exprRefs p : tyRefs r : map exprRefs arms)
exprRefs (EUnpack sc p r b) = IntSet.unions [tyRefs sc, exprRefs p, tyRefs r, exprRefs b]
exprRefs (EPrivateField sc o c) = IntSet.unions [tyRefs sc, exprRefs o, exprRefs c]
exprRefs (EObservedCase sc o c r arms) =
    IntSet.unions (tyRefs sc : exprRefs o : exprRefs c : tyRefs r : map exprRefs arms)
exprRefs (EObservedField sc o c) = IntSet.unions [tyRefs sc, exprRefs o, exprRefs c]
exprRefs (ECoApp f c) = IntSet.union (exprRefs f) (coRefs c)
exprRefs (ECoAppR f r) = IntSet.union (exprRefs f) (rcoRefs r)
exprRefs (ECast e c) = IntSet.union (exprRefs e) (coRefs c)
exprRefs (ECastR e r) = IntSet.union (exprRefs e) (rcoRefs r)
exprRefs (ECon d _ ts _ xs kos es) =
    IntSet.insert (natToInt d) (IntSet.unions (map tyRefs ts ++ map tyRefs xs ++ map rargRefs kos ++ map exprRefs es))
exprRefs (ECase s r alts) = IntSet.unions (exprRefs s : tyRefs r : map exprRefs alts)
exprRefs (ECaseMatch s r m u) = IntSet.unions [exprRefs s, tyRefs r, exprRefs m, exprRefs u]
exprRefs (ECaseR i s c r alts) = IntSet.unions (tyRefs i : exprRefs s : coRefs c : tyRefs r : map exprRefs alts)
exprRefs (ECaseLit s r _ arms def) = IntSet.unions (exprRefs s : tyRefs r : exprRefs def : map exprRefs arms)
exprRefs (ELet a e b) = IntSet.unions [tyRefs a, exprRefs e, exprRefs b]
exprRefs (EFix a e) = IntSet.union (tyRefs a) (exprRefs e)
exprRefs (ELit _) = IntSet.empty
exprRefs (ETy t) = tyRefs t
exprRefs (EAbsurd r c) = IntSet.union (tyRefs r) (coRefs c)

-- ---------------------------------------------------------------------------
-- Declaration-index remapping across all kernel syntax categories
-- ---------------------------------------------------------------------------

remapIdx :: IntMap.IntMap Int -> Nat -> Either String Nat
remapIdx dm d =
    let i = natToInt d
     in case IntMap.lookup i dm of
            Just j -> Right (toNat j)
            Nothing -> Left ("declaration index out of bounds during linking: " ++ show i)

-- | Remap all declaration indices inside a signature declaration.
remapDecl :: IntMap.IntMap Int -> Decl -> Either String Decl
remapDecl dm (MkDecl ks cons) =
    MkDecl <$> mapM (remapKind dm) ks <*> mapM (remapCon dm) cons
remapDecl dm (MkNewDecl ks rep) =
    MkNewDecl <$> mapM (remapKind dm) ks <*> remapTy dm rep
remapDecl dm (MkFamilyDecl ks mode rules) =
    MkFamilyDecl <$> mapM (remapKind dm) ks <*> pure mode <*> mapM (remapRule dm) rules

remapCon :: IntMap.IntMap Int -> Con -> Either String Con
remapCon dm (MkCon slots) = MkCon <$> mapM (remapSlot dm) slots

remapSlot :: IntMap.IntMap Int -> Slot -> Either String Slot
remapSlot dm (SEx k) = SEx <$> remapKind dm k
remapSlot dm (SEq (MkEqn l r)) = SEq <$> (MkEqn <$> remapTy dm l <*> remapTy dm r)
remapSlot dm (SEqR (MkEqn l r)) = SEqR <$> (MkEqn <$> remapTy dm l <*> remapTy dm r)
remapSlot dm (SField t) = SField <$> remapTy dm t
remapSlot _ (SPrimField p) = Right (SPrimField p)
remapSlot dm (SRField t) = SRField <$> remapTy dm t

remapRule :: IntMap.IntMap Int -> FamilyRule -> Either String FamilyRule
remapRule dm (MkFamilyRule ks pats rhs) =
    MkFamilyRule <$> mapM (remapKind dm) ks <*> mapM (remapPat dm) pats <*> remapTy dm rhs

remapPat :: IntMap.IntMap Int -> FamilyPat -> Either String FamilyPat
remapPat _ Capture = Right Capture
remapPat dm (Constructor d ps) = Constructor <$> remapIdx dm d <*> mapM (remapPat dm) ps

-- | Remap all declaration indices inside a kind.
remapKind :: IntMap.IntMap Int -> Kind -> Either String Kind
remapKind _ KType = Right KType
remapKind _ (KUnboxed r) = Right (KUnboxed r)
remapKind dm (KTy t) = KTy <$> remapTy dm t
remapKind dm (KFun m k1 k2) = KFun <$> remapTy dm m <*> remapKind dm k1 <*> remapKind dm k2

-- | Remap all declaration indices inside a type.
remapTy :: IntMap.IntMap Int -> Ty -> Either String Ty
remapTy _ (TVar x) = Right (TVar x)
remapTy _ TMatchability = Right TMatchability
remapTy dm (TArr m a b) = TArr <$> remapTy dm m <*> remapTy dm a <*> remapTy dm b
remapTy dm (TAll m k b) = TAll <$> remapTy dm m <*> remapKind dm k <*> remapTy dm b
remapTy dm (TExists f k b) = TExists f <$> remapKind dm k <*> remapTy dm b
remapTy dm (TPi vis a b) = TPi vis <$> remapTy dm a <*> remapTy dm b
remapTy dm (TCoArr t1 t2 b) = TCoArr <$> remapTy dm t1 <*> remapTy dm t2 <*> remapTy dm b
remapTy dm (TCoArrR t1 t2 b) = TCoArrR <$> remapTy dm t1 <*> remapTy dm t2 <*> remapTy dm b
remapTy dm (TCon d) = TCon <$> remapIdx dm d
remapTy dm (TFam f args) = TFam <$> remapIdx dm f <*> mapM (remapTy dm) args
remapTy dm (THidden e) = THidden <$> remapExpr dm e
remapTy _ (TPrim p) = Right (TPrim p)
remapTy dm (TApp f a) = TApp <$> remapTy dm f <*> remapTy dm a
remapTy dm (TCast u rco) = TCast <$> remapTy dm u <*> remapRCo dm rco
remapTy dm (TCo co) = TCo <$> remapCo dm co
remapTy dm (TPro d i ts fs) =
    TPro <$> remapIdx dm d <*> pure i <*> mapM (remapTy dm) ts <*> mapM (remapTy dm) fs
remapTy dm (TTm e) = TTm <$> remapExpr dm e

-- | Remap all declaration indices inside a nominal coercion.
remapCo :: IntMap.IntMap Int -> Co -> Either String Co
remapCo _ (CoVar x) = Right (CoVar x)
remapCo dm (CoRefl t) = CoRefl <$> remapTy dm t
remapCo dm (CoSym c) = CoSym <$> remapCo dm c
remapCo dm (CoTrans c1 c2) = CoTrans <$> remapCo dm c1 <*> remapCo dm c2
remapCo dm (CoCon d cs) = CoCon <$> remapIdx dm d <*> mapM (remapCo dm) cs
remapCo dm (CoFamily f br sub lhs) =
    CoFamily <$> remapIdx dm f <*> pure br <*> mapM (remapTy dm) sub <*> mapM (remapTy dm) lhs
remapCo dm (CoFamilyCong f cs) = CoFamilyCong <$> remapIdx dm f <*> mapM (remapCo dm) cs
remapCo dm (CoApp c1 c2) = CoApp <$> remapCo dm c1 <*> remapCo dm c2
remapCo dm (CoAppL c) = CoAppL <$> remapCo dm c
remapCo dm (CoAppR c) = CoAppR <$> remapCo dm c
remapCo dm (CoPro d i ts cs) =
    CoPro <$> remapIdx dm d <*> pure i <*> mapM (remapTy dm) ts <*> mapM (remapCo dm) cs
remapCo dm (CoStep e1 e2) = CoStep <$> remapExpr dm e1 <*> remapExpr dm e2
remapCo dm (CoNth k c) = CoNth k <$> remapCo dm c
remapCo dm (CoField j k xs kos es c) =
    CoField j k
        <$> mapM (remapTy dm) xs
        <*> mapM (remapRArg dm) kos
        <*> mapM (remapExpr dm) es
        <*> remapCo dm c
remapCo dm (CoCall f cs) = CoCall <$> remapExpr dm f <*> mapM (remapCo dm) cs
remapCo dm (CoCase r s cs) = CoCase <$> remapCo dm r <*> remapCo dm s <*> mapM (remapCo dm) cs
remapCo dm (CoCaseR i k1 k2 r s cs) =
    CoCaseR
        <$> remapCo dm i
        <*> remapCo dm k1
        <*> remapCo dm k2
        <*> remapCo dm r
        <*> remapCo dm s
        <*> mapM (remapCo dm) cs
remapCo dm (CoFieldR j k xs kos es rco) =
    CoFieldR j k
        <$> mapM (remapTy dm) xs
        <*> mapM (remapRArg dm) kos
        <*> mapM (remapExpr dm) es
        <*> remapRCo dm rco
remapCo dm (CoCoArrL rco) = CoCoArrL <$> remapRCo dm rco
remapCo dm (CoCoArrR rco) = CoCoArrR <$> remapRCo dm rco
remapCo dm (CoAllDom rco) = CoAllDom <$> remapRCo dm rco
remapCo dm (CoArr m c1 c2) = CoArr <$> remapTy dm m <*> remapCo dm c1 <*> remapCo dm c2
remapCo dm (CoAll m k c) = CoAll <$> remapTy dm m <*> remapKind dm k <*> remapCo dm c
remapCo dm (CoAllFunFlag m fc k1 k2 b) =
    CoAllFunFlag <$> remapTy dm m <*> remapCo dm fc <*> remapKind dm k1 <*> remapKind dm k2 <*> remapTy dm b
remapCo dm (CoAllIndexDom m1 m2 dc b) =
    CoAllIndexDom <$> remapTy dm m1 <*> remapTy dm m2 <*> remapCo dm dc <*> remapTy dm b
remapCo dm (CoAllFunBody m fc k1 k2 b) =
    CoAllFunBody <$> remapTy dm m <*> remapCo dm fc <*> remapKind dm k1 <*> remapKind dm k2 <*> remapTy dm b
remapCo dm (CoExists f c) = CoExists f <$> remapCo dm c
remapCo dm (CoPi v1 v2 a c) = CoPi v1 v2 <$> remapTy dm a <*> remapCo dm c
remapCo dm (CoPiD v1 v2 c1 c2) = CoPiD v1 v2 <$> remapCo dm c1 <*> remapCo dm c2
remapCo dm (CoPiDom c) = CoPiDom <$> remapCo dm c
remapCo dm (CoDom c) = CoDom <$> remapCo dm c
remapCo dm (CoCod c) = CoCod <$> remapCo dm c
remapCo dm (CoInst c t) = CoInst <$> remapCo dm c <*> remapTy dm t
remapCo dm (CoGRefl t c) = CoGRefl <$> remapTy dm t <*> remapCo dm c
remapCo dm (CoGReflFun t rco) = CoGReflFun <$> remapTy dm t <*> remapRCo dm rco

-- | Remap all declaration indices inside a representational coercion.
remapRCo :: IntMap.IntMap Int -> RCo -> Either String RCo
remapRCo _ (RCoVar x) = Right (RCoVar x)
remapRCo dm (RCoRefl t) = RCoRefl <$> remapTy dm t
remapRCo dm (RCoPackPush t1 t2 e r) =
    RCoPackPush <$> remapTy dm t1 <*> remapTy dm t2 <*> remapExpr dm e <*> remapRCo dm r
remapRCo dm (RCoReplay t1 t2 e1 e2) =
    RCoReplay <$> remapTy dm t1 <*> remapTy dm t2 <*> remapExpr dm e1 <*> remapExpr dm e2
remapRCo dm (RCoSym r) = RCoSym <$> remapRCo dm r
remapRCo dm (RCoTrans r1 r2) = RCoTrans <$> remapRCo dm r1 <*> remapRCo dm r2
remapRCo dm (RCoSub c) = RCoSub <$> remapCo dm c
remapRCo dm (RCoNew d ts) = RCoNew <$> remapIdx dm d <*> mapM (remapTy dm) ts
remapRCo dm (RCoArr m r1 r2) = RCoArr <$> remapTy dm m <*> remapRCo dm r1 <*> remapRCo dm r2
remapRCo dm (RCoAll m k r) = RCoAll <$> remapTy dm m <*> remapKind dm k <*> remapRCo dm r
remapRCo dm (RCoExists f r) = RCoExists f <$> remapRCo dm r
remapRCo dm (RCoPi v1 v2 a r) = RCoPi v1 v2 <$> remapTy dm a <*> remapRCo dm r
remapRCo dm (RCoPiD v1 v2 c r) = RCoPiD v1 v2 <$> remapCo dm c <*> remapRCo dm r
remapRCo dm (RCoCon d args) = RCoCon <$> remapIdx dm d <*> mapM (remapRArg dm) args
remapRCo dm (RCoApp r c) = RCoApp <$> remapRCo dm r <*> remapCo dm c
remapRCo dm (RCoDom r) = RCoDom <$> remapRCo dm r
remapRCo dm (RCoCod r) = RCoCod <$> remapRCo dm r
remapRCo dm (RCoInst r t) = RCoInst <$> remapRCo dm r <*> remapTy dm t
remapRCo dm (RCoInstK r t) = RCoInstK <$> remapRCo dm r <*> remapTy dm t
remapRCo dm (RCoInstArr r t) = RCoInstArr <$> remapRCo dm r <*> remapTy dm t
remapRCo dm (RCoPiDom r) = RCoPiDom <$> remapRCo dm r
remapRCo dm (RCoFunDom r) = RCoFunDom <$> remapRCo dm r
remapRCo dm (RCoFunInst r e) = RCoFunInst <$> remapRCo dm r <*> remapExpr dm e
remapRCo dm (RCoInstR r e) = RCoInstR <$> remapRCo dm r <*> remapExpr dm e
remapRCo dm (RCoCoInst r c) = RCoCoInst <$> remapRCo dm r <*> remapCo dm c
remapRCo dm (RCoRCoArrL r) = RCoRCoArrL <$> remapRCo dm r
remapRCo dm (RCoRCoArrR r) = RCoRCoArrR <$> remapRCo dm r
remapRCo dm (RCoRCoInst r1 r2) = RCoRCoInst <$> remapRCo dm r1 <*> remapRCo dm r2
remapRCo dm (RCoField j k xs kos es r) =
    RCoField j k
        <$> mapM (remapTy dm) xs
        <*> mapM (remapRArg dm) kos
        <*> mapM (remapExpr dm) es
        <*> remapRCo dm r

-- | Remap all declaration indices inside a representational argument.
remapRArg :: IntMap.IntMap Int -> RArg -> Either String RArg
remapRArg dm (RANom c) = RANom <$> remapCo dm c
remapRArg dm (RARep r) = RARep <$> remapRCo dm r
remapRArg dm (RAPhant t1 t2) = RAPhant <$> remapTy dm t1 <*> remapTy dm t2

-- | Remap all declaration indices inside an expression.
remapExpr :: IntMap.IntMap Int -> Expr -> Either String Expr
remapExpr _ (EVar x) = Right (EVar x)
remapExpr _ (EMatch f) = Right (EMatch f)
remapExpr dm (ELam a b) = ELam <$> remapTy dm a <*> remapExpr dm b
remapExpr dm (ELamR vis a b) = ELamR vis <$> remapTy dm a <*> remapExpr dm b
remapExpr dm (EApp f a) = EApp <$> remapExpr dm f <*> remapExpr dm a
remapExpr dm (ETLam k b) = ETLam <$> remapKind dm k <*> remapExpr dm b
remapExpr dm (ETApp e t) = ETApp <$> remapExpr dm e <*> remapTy dm t
remapExpr dm (ECoLam t1 t2 b) = ECoLam <$> remapTy dm t1 <*> remapTy dm t2 <*> remapExpr dm b
remapExpr dm (ECoLamR t1 t2 b) = ECoLamR <$> remapTy dm t1 <*> remapTy dm t2 <*> remapExpr dm b
remapExpr dm (EPack d w e) = EPack <$> remapTy dm d <*> remapTy dm w <*> remapExpr dm e
remapExpr dm (EUnpackPack d w e b) =
    EUnpackPack <$> remapTy dm d <*> remapTy dm w <*> remapExpr dm e <*> remapExpr dm b
remapExpr dm (EUnpackCase sc p r arms) =
    EUnpackCase <$> remapTy dm sc <*> remapExpr dm p <*> remapTy dm r <*> mapM (remapExpr dm) arms
remapExpr dm (EUnpackNested sc p r arms) =
    EUnpackNested <$> remapTy dm sc <*> remapExpr dm p <*> remapTy dm r <*> mapM (remapExpr dm) arms
remapExpr dm (EUnpack sc p r b) =
    EUnpack <$> remapTy dm sc <*> remapExpr dm p <*> remapTy dm r <*> remapExpr dm b
remapExpr dm (EPrivateField sc o c) =
    EPrivateField <$> remapTy dm sc <*> remapExpr dm o <*> remapExpr dm c
remapExpr dm (EObservedCase sc o c r arms) =
    EObservedCase
        <$> remapTy dm sc
        <*> remapExpr dm o
        <*> remapExpr dm c
        <*> remapTy dm r
        <*> mapM (remapExpr dm) arms
remapExpr dm (EObservedField sc o c) =
    EObservedField <$> remapTy dm sc <*> remapExpr dm o <*> remapExpr dm c
remapExpr dm (ECoApp f c) = ECoApp <$> remapExpr dm f <*> remapCo dm c
remapExpr dm (ECoAppR f r) = ECoAppR <$> remapExpr dm f <*> remapRCo dm r
remapExpr dm (ECast e c) = ECast <$> remapExpr dm e <*> remapCo dm c
remapExpr dm (ECastR e r) = ECastR <$> remapExpr dm e <*> remapRCo dm r
remapExpr dm (ECon d i ts ord xs kos es) =
    ECon
        <$> remapIdx dm d
        <*> pure i
        <*> mapM (remapTy dm) ts
        <*> pure ord
        <*> mapM (remapTy dm) xs
        <*> mapM (remapRArg dm) kos
        <*> mapM (remapExpr dm) es
remapExpr dm (ECase s r alts) = ECase <$> remapExpr dm s <*> remapTy dm r <*> mapM (remapExpr dm) alts
remapExpr dm (ECaseMatch s r m u) =
    ECaseMatch <$> remapExpr dm s <*> remapTy dm r <*> remapExpr dm m <*> remapExpr dm u
remapExpr dm (ECaseR i s c r alts) =
    ECaseR <$> remapTy dm i <*> remapExpr dm s <*> remapCo dm c <*> remapTy dm r <*> mapM (remapExpr dm) alts
remapExpr dm (ECaseLit s r keys arms def) =
    ECaseLit <$> remapExpr dm s <*> remapTy dm r <*> pure keys <*> mapM (remapExpr dm) arms <*> remapExpr dm def
remapExpr dm (ELet a e b) = ELet <$> remapTy dm a <*> remapExpr dm e <*> remapExpr dm b
remapExpr dm (EFix a e) = EFix <$> remapTy dm a <*> remapExpr dm e
remapExpr _ (ELit l) = Right (ELit l)
remapExpr dm (ETy t) = ETy <$> remapTy dm t
remapExpr dm (EAbsurd r c) = EAbsurd <$> remapTy dm r <*> remapCo dm c

-- | Remap all declaration indices inside one binding.
remapBinding :: IntMap.IntMap Int -> OhsBinding -> Either String OhsBinding
remapBinding dm b = do
    ty' <- traverse (remapTy dm) (ohbType b)
    body' <- traverse (remapExpr dm) (ohbBody b)
    Right b{ohbType = ty', ohbBody = body'}

-- ---------------------------------------------------------------------------
-- De Bruijn variable re-indexing across module telescopes
-- ---------------------------------------------------------------------------

-- | Re-index de Bruijn variables in one binding given a binder-depth-aware mapping.
reindexBinding :: (Int -> Nat -> Nat) -> OhsBinding -> OhsBinding
reindexBinding f b =
    b
        { ohbType = fmap (reindexTy f 0) (ohbType b)
        , ohbBody = fmap (reindexExpr f 0) (ohbBody b)
        }

reindexKind :: (Int -> Nat -> Nat) -> Int -> Kind -> Kind
reindexKind _ _ KType = KType
reindexKind _ _ (KUnboxed rep) = KUnboxed rep
reindexKind f c (KTy a) = KTy (reindexTy f c a)
reindexKind f c (KFun m k1 k2) = KFun (reindexTy f c m) (reindexKind f c k1) (reindexKind f (c + 1) k2)

reindexTy :: (Int -> Nat -> Nat) -> Int -> Ty -> Ty
reindexTy _ _ TMatchability = TMatchability
reindexTy f c (TVar x) = TVar (f c x)
reindexTy f c (TArr mf a b) = TArr (reindexTy f c mf) (reindexTy f c a) (reindexTy f c b)
reindexTy f c (TAll mf ka b) = TAll (reindexTy f c mf) (reindexKind f c ka) (reindexTy f (c + 1) b)
reindexTy f c (TExists flag ka b) = TExists flag (reindexKind f c ka) (reindexTy f (c + 1) b)
reindexTy f c (TPi vis a b) = TPi vis (reindexTy f c a) (reindexTy f (c + 1) b)
reindexTy f c (TCoArr t1 t2 b) = TCoArr (reindexTy f c t1) (reindexTy f c t2) (reindexTy f (c + 1) b)
reindexTy f c (TCoArrR t1 t2 b) = TCoArrR (reindexTy f c t1) (reindexTy f c t2) (reindexTy f (c + 1) b)
reindexTy f c (THidden p) = THidden (reindexExpr f c p)
reindexTy f c (TFam fam args) = TFam fam (map (reindexTy f c) args)
reindexTy _ _ (TCon d) = TCon d
reindexTy _ _ (TPrim p) = TPrim p
reindexTy f c (TApp fun a) = TApp (reindexTy f c fun) (reindexTy f c a)
reindexTy f c (TCast t rco) = TCast (reindexTy f c t) (reindexRCo f c rco)
reindexTy f c (TCo co) = TCo (reindexCo f c co)
reindexTy f c (TPro d i ts fs) = TPro d i (map (reindexTy f c) ts) (map (reindexTy f c) fs)
reindexTy f c (TTm e) = TTm (reindexExpr f c e)

reindexCo :: (Int -> Nat -> Nat) -> Int -> Co -> Co
reindexCo f c (CoVar x) = CoVar (f c x)
reindexCo f c (CoRefl t) = CoRefl (reindexTy f c t)
reindexCo f c (CoSym co) = CoSym (reindexCo f c co)
reindexCo f c (CoTrans c1 c2) = CoTrans (reindexCo f c c1) (reindexCo f c c2)
reindexCo f c (CoFamily fam i ts as) = CoFamily fam i (map (reindexTy f c) ts) (map (reindexTy f c) as)
reindexCo f c (CoFamilyCong fam cs) = CoFamilyCong fam (map (reindexCo f c) cs)
reindexCo f c (CoCon d ks) = CoCon d (map (reindexCo f c) ks)
reindexCo f c (CoApp c1 c2) = CoApp (reindexCo f c c1) (reindexCo f c c2)
reindexCo f c (CoAppL co) = CoAppL (reindexCo f c co)
reindexCo f c (CoAppR co) = CoAppR (reindexCo f c co)
reindexCo f c (CoPro d i ts ks) = CoPro d i (map (reindexTy f c) ts) (map (reindexCo f c) ks)
reindexCo f c (CoStep e1 e2) = CoStep (reindexExpr f c e1) (reindexExpr f c e2)
reindexCo f c (CoNth n co) = CoNth n (reindexCo f c co)
reindexCo f c (CoField j n xs kos es co) =
    CoField j n (map (reindexTy f c) xs) (map (reindexRArg f c) kos) (map (reindexExpr f c) es) (reindexCo f c co)
reindexCo f c (CoCaseR i k1 k2 r s0 ks) =
    CoCaseR
        (reindexCo f c i)
        (reindexCo f c k1)
        (reindexCo f c k2)
        (reindexCo f c r)
        (reindexCo f c s0)
        (map (reindexCo f c) ks)
reindexCo f c (CoCase r s0 ks) = CoCase (reindexCo f c r) (reindexCo f c s0) (map (reindexCo f c) ks)
reindexCo f c (CoCall fun ks) = CoCall (reindexExpr f c fun) (map (reindexCo f c) ks)
reindexCo f c (CoFieldR j n xs kos es rco) =
    CoFieldR j n (map (reindexTy f c) xs) (map (reindexRArg f c) kos) (map (reindexExpr f c) es) (reindexRCo f c rco)
reindexCo f c (CoCoArrL rco) = CoCoArrL (reindexRCo f c rco)
reindexCo f c (CoCoArrR rco) = CoCoArrR (reindexRCo f c rco)
reindexCo f c (CoAllDom rco) = CoAllDom (reindexRCo f c rco)
reindexCo f c (CoArr mf c1 c2) = CoArr (reindexTy f c mf) (reindexCo f c c1) (reindexCo f c c2)
reindexCo f c (CoAllFunBody mf fc a b r) =
    CoAllFunBody (reindexTy f c mf) (reindexCo f c fc) (reindexKind f c a) (reindexKind f (c + 1) b) (reindexTy f (c + 1) r)
reindexCo f c (CoAllIndexDom mf m dc r) =
    CoAllIndexDom (reindexTy f c mf) (reindexTy f c m) (reindexCo f c dc) (reindexTy f c r)
reindexCo f c (CoAllFunFlag mf fc a b r) =
    CoAllFunFlag (reindexTy f c mf) (reindexCo f c fc) (reindexKind f c a) (reindexKind f (c + 1) b) (reindexTy f (c + 1) r)
reindexCo f c (CoAll mf ka co) = CoAll (reindexTy f c mf) (reindexKind f c ka) (reindexCo f (c + 1) co)
reindexCo f c (CoExists flag co) = CoExists flag (reindexCo f c co)
reindexCo f c (CoPi vl vr a co) = CoPi vl vr (reindexTy f c a) (reindexCo f (c + 1) co)
reindexCo f c (CoPiD vl vr c1 c2) = CoPiD vl vr (reindexCo f c c1) (reindexCo f (c + 1) c2)
reindexCo f c (CoPiDom co) = CoPiDom (reindexCo f c co)
reindexCo f c (CoDom co) = CoDom (reindexCo f c co)
reindexCo f c (CoCod co) = CoCod (reindexCo f c co)
reindexCo f c (CoInst co t) = CoInst (reindexCo f c co) (reindexTy f c t)
reindexCo f c (CoGReflFun t co) = CoGReflFun (reindexTy f c t) (reindexRCo f c co)
reindexCo f c (CoGRefl t co) = CoGRefl (reindexTy f c t) (reindexCo f c co)

reindexRCo :: (Int -> Nat -> Nat) -> Int -> RCo -> RCo
reindexRCo f c (RCoVar x) = RCoVar (f c x)
reindexRCo f c (RCoRefl t) = RCoRefl (reindexTy f c t)
reindexRCo f c (RCoSym r) = RCoSym (reindexRCo f c r)
reindexRCo f c (RCoTrans r1 r2) = RCoTrans (reindexRCo f c r1) (reindexRCo f c r2)
reindexRCo f c (RCoSub co) = RCoSub (reindexCo f c co)
reindexRCo f c (RCoNew d ts) = RCoNew d (map (reindexTy f c) ts)
reindexRCo f c (RCoArr mf r1 r2) = RCoArr (reindexTy f c mf) (reindexRCo f c r1) (reindexRCo f c r2)
reindexRCo f c (RCoAll mf ka r) = RCoAll (reindexTy f c mf) (reindexKind f c ka) (reindexRCo f (c + 1) r)
reindexRCo f c (RCoReplay a b orig cur) =
    RCoReplay (reindexTy f c a) (reindexTy f c b) (reindexExpr f c orig) (reindexExpr f c cur)
reindexRCo f c (RCoPackPush l r p co) =
    RCoPackPush (reindexTy f c l) (reindexTy f c r) (reindexExpr f c p) (reindexRCo f c co)
reindexRCo f c (RCoExists flag r) = RCoExists flag (reindexRCo f c r)
reindexRCo f c (RCoPi vl vr a r) = RCoPi vl vr (reindexTy f c a) (reindexRCo f (c + 1) r)
reindexRCo f c (RCoPiD vl vr c1 r2) = RCoPiD vl vr (reindexCo f c c1) (reindexRCo f (c + 1) r2)
reindexRCo f c (RCoCon d rargs) = RCoCon d (map (reindexRArg f c) rargs)
reindexRCo f c (RCoApp r co) = RCoApp (reindexRCo f c r) (reindexCo f c co)
reindexRCo f c (RCoDom r) = RCoDom (reindexRCo f c r)
reindexRCo f c (RCoCod r) = RCoCod (reindexRCo f c r)
reindexRCo f c (RCoInst r t) = RCoInst (reindexRCo f c r) (reindexTy f c t)
reindexRCo f c (RCoInstK r t) = RCoInstK (reindexRCo f c r) (reindexTy f c t)
reindexRCo f c (RCoInstArr r t) = RCoInstArr (reindexRCo f c r) (reindexTy f c t)
reindexRCo f c (RCoPiDom r) = RCoPiDom (reindexRCo f c r)
reindexRCo f c (RCoFunDom r) = RCoFunDom (reindexRCo f c r)
reindexRCo f c (RCoRCoArrL r) = RCoRCoArrL (reindexRCo f c r)
reindexRCo f c (RCoRCoArrR r) = RCoRCoArrR (reindexRCo f c r)
reindexRCo f c (RCoInstR r e) = RCoInstR (reindexRCo f c r) (reindexExpr f c e)
reindexRCo f c (RCoFunInst r e) = RCoFunInst (reindexRCo f c r) (reindexExpr f c e)
reindexRCo f c (RCoCoInst r co) = RCoCoInst (reindexRCo f c r) (reindexCo f c co)
reindexRCo f c (RCoRCoInst r co) = RCoRCoInst (reindexRCo f c r) (reindexRCo f c co)
reindexRCo f c (RCoField j n xs kos es r) =
    RCoField j n (map (reindexTy f c) xs) (map (reindexRArg f c) kos) (map (reindexExpr f c) es) (reindexRCo f c r)

reindexRArg :: (Int -> Nat -> Nat) -> Int -> RArg -> RArg
reindexRArg f c (RANom co) = RANom (reindexCo f c co)
reindexRArg f c (RARep r) = RARep (reindexRCo f c r)
reindexRArg f c (RAPhant t1 t2) = RAPhant (reindexTy f c t1) (reindexTy f c t2)

reindexExpr :: (Int -> Nat -> Nat) -> Int -> Expr -> Expr
reindexExpr _ _ (EMatch m) = EMatch m
reindexExpr f c (EVar x) = EVar (f c x)
reindexExpr f c (ELam a b) = ELam (reindexTy f c a) (reindexExpr f (c + 1) b)
reindexExpr f c (ELamR vis a b) = ELamR vis (reindexTy f c a) (reindexExpr f (c + 1) b)
reindexExpr f c (EApp fun e) = EApp (reindexExpr f c fun) (reindexExpr f c e)
reindexExpr f c (ETLam ka b) = ETLam (reindexKind f c ka) (reindexExpr f (c + 1) b)
reindexExpr f c (ETApp e t) = ETApp (reindexExpr f c e) (reindexTy f c t)
reindexExpr f c (ECoLam t1 t2 b) = ECoLam (reindexTy f c t1) (reindexTy f c t2) (reindexExpr f (c + 1) b)
reindexExpr f c (ECoLamR t1 t2 b) = ECoLamR (reindexTy f c t1) (reindexTy f c t2) (reindexExpr f (c + 1) b)
reindexExpr f c (EPack ty w e) = EPack (reindexTy f c ty) (reindexTy f c w) (reindexExpr f c e)
reindexExpr f c (EUnpack t p r body) = EUnpack (reindexTy f c t) (reindexExpr f c p) (reindexTy f c r) (reindexExpr f (c + 2) body)
reindexExpr f c (EObservedField t p q) = EObservedField (reindexTy f c t) (reindexExpr f c p) (reindexExpr f c q)
reindexExpr f c (EPrivateField t p q) = EPrivateField (reindexTy f c t) (reindexExpr f c p) (reindexExpr f c q)
reindexExpr f c (EObservedCase t p e r arms) =
    EObservedCase (reindexTy f c t) (reindexExpr f c p) (reindexExpr f c e) (reindexTy f c r) (map (reindexExpr f (c + 2)) arms)
reindexExpr f c (EUnpackNested t e r arms) =
    EUnpackNested (reindexTy f c t) (reindexExpr f c e) (reindexTy f c r) (map (reindexExpr f (c + 2)) arms)
reindexExpr f c (EUnpackCase t e r arms) =
    EUnpackCase (reindexTy f c t) (reindexExpr f c e) (reindexTy f c r) (map (reindexExpr f (c + 1)) arms)
reindexExpr f c (EUnpackPack ty w e body) =
    EUnpackPack (reindexTy f c ty) (reindexTy f c w) (reindexExpr f c e) (reindexExpr f (c + 2) body)
reindexExpr f c (ECoApp e co) = ECoApp (reindexExpr f c e) (reindexCo f c co)
reindexExpr f c (ECoAppR e co) = ECoAppR (reindexExpr f c e) (reindexRCo f c co)
reindexExpr f c (ECast e co) = ECast (reindexExpr f c e) (reindexCo f c co)
reindexExpr f c (ECastR e r) = ECastR (reindexExpr f c e) (reindexRCo f c r)
reindexExpr f c (ECon d i ts ord xs kos es) =
    ECon d i (map (reindexTy f c) ts) ord (map (reindexTy f c) xs) (map (reindexRArg f c) kos) (map (reindexExpr f c) es)
reindexExpr f c (ECaseMatch e r m u) =
    ECaseMatch (reindexExpr f c e) (reindexTy f c r) (reindexExpr f c m) (reindexExpr f c u)
reindexExpr f c (ECaseLit e r keys alts def) =
    ECaseLit (reindexExpr f c e) (reindexTy f c r) keys (map (reindexExpr f (c + 1)) alts) (reindexExpr f (c + 1) def)
reindexExpr f c (ECase e r alts) = ECase (reindexExpr f c e) (reindexTy f c r) (map (reindexExpr f c) alts)
reindexExpr f c (ECaseR i e co r alts) =
    ECaseR (reindexTy f c i) (reindexExpr f c e) (reindexCo f c co) (reindexTy f c r) (map (reindexExpr f c) alts)
reindexExpr f c (ELet a e b) = ELet (reindexTy f c a) (reindexExpr f c e) (reindexExpr f (c + 1) b)
reindexExpr _ _ (ELit l) = ELit l
reindexExpr f c (EFix a e) = EFix (reindexTy f c a) (reindexExpr f (c + 1) e)
reindexExpr f c (ETy t) = ETy (reindexTy f c t)
reindexExpr f c (EAbsurd r co) = EAbsurd (reindexTy f c r) (reindexCo f c co)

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
