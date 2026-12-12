{-# LANGUAGE BangPatterns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | GHC-free 'Applicative' traversals over second-kernel declaration indices
and de Bruijn variables.

This module provides one single exhaustive traversal for declaration indices
('traverseDeclsDecl'..'traverseDeclsExpr') and one for de Bruijn variables
('traverseVarsKind'..'traverseVarsExpr'), compiled with
@-Werror=incomplete-patterns@. Both "DHCoreHost.OHS" (canonical kind keys and
per-item ABI hashing) and "DHCoreHost.Link" (signature resolution, packing, and
telescope re-indexing) share these traversals.
-}
module DHCoreHost.Traverse (
    CollectIntSet (..),
    collectIntSet,
    collectDecls,
    toNat,
    traverseDeclsDecl,
    traverseDeclsCon,
    traverseDeclsSlot,
    traverseDeclsRule,
    traverseDeclsPat,
    traverseDeclsKind,
    traverseDeclsTy,
    traverseDeclsKCo,
    traverseDeclsCo,
    traverseDeclsRCo,
    traverseDeclsRArg,
    traverseDeclsSubMultCo,
    traverseDeclsSizeOrdEv,
    traverseDeclsSizeSubEv,
    traverseDeclsExpr,
    declRefs,
    kindRefs,
    tyRefs,
    exprRefs,
    remapIdx,
    remapDecl,
    remapKind,
    remapTy,
    remapKCo,
    remapCo,
    remapRCo,
    remapRArg,
    remapSubMultCo,
    remapSizeOrdEv,
    remapSizeSubEv,
    remapExpr,
    traverseVarsKind,
    traverseVarsTy,
    traverseVarsKCo,
    traverseVarsCo,
    traverseVarsRCo,
    traverseVarsRArg,
    traverseVarsSubMultCo,
    traverseVarsSizeOrdEv,
    traverseVarsSizeSubEv,
    traverseVarsExpr,
    reindexKind,
    reindexTy,
    reindexKCo,
    reindexCo,
    reindexRCo,
    reindexRArg,
    reindexSubMultCo,
    reindexSizeOrdEv,
    reindexSizeSubEv,
    reindexExpr,
) where

import DHCore.Dep.Family.Equation (FamilyRule (..))
import DHCore.Dep.Family.Pattern (FamilyPat (..))
import DHCore.Dep.Sig (Con (..), Decl (..), Eqn (..), Slot (..))
import DHCore.Dep.Syntax (
    Co (..),
    Expr (..),
    KCo (..),
    Kind (..),
    RArg (..),
    RCo (..),
    SizeOrdEv (..),
    SizeSubEv (..),
    SubMultCo (..),
    Ty (..),
 )
import Data.Array (Array, listArray, (!))
import Data.Functor.Identity (Identity (..))
import qualified Data.IntMap.Strict as IntMap
import qualified Data.IntSet as IntSet
import Data.Nat.Dependent (Nat (..), natToInt)

-- | Shared Peano 'Nat' spine cache to avoid repeated unary allocation.
natCacheSize :: Int
natCacheSize = 4096

natCache :: Array Int Nat
natCache = listArray (0, natCacheSize - 1) (iterate Succ Zero)

-- | Convert a non-negative host 'Int' to a shared unary 'Nat'.
toNat :: Int -> Nat
toNat i
    | i <= 0 = Zero
    | i < natCacheSize = natCache ! i
    | otherwise = go (i - (natCacheSize - 1)) (natCache ! (natCacheSize - 1))
  where
    go 0 acc = acc
    go n acc = go (n - 1) (Succ acc)

-- | Strict accumulator 'Applicative' for collecting 'IntSet.IntSet' indices.
newtype CollectIntSet a = CollectIntSet {runCollectIntSet :: IntSet.IntSet -> IntSet.IntSet}

instance Functor CollectIntSet where
    fmap _ (CollectIntSet g) = CollectIntSet g

instance Applicative CollectIntSet where
    pure _ = CollectIntSet id
    CollectIntSet f <*> CollectIntSet g = CollectIntSet (\ !s -> let !s1 = f s in g s1)

-- | Run a 'CollectIntSet' traversal starting from 'IntSet.empty'.
collectIntSet ::
    ((a -> CollectIntSet a) -> t -> CollectIntSet t) ->
    (a -> IntSet.IntSet -> IntSet.IntSet) ->
    t ->
    IntSet.IntSet
collectIntSet trav step x = runCollectIntSet (trav (CollectIntSet . step) x) IntSet.empty

-- | Collect all declaration indices visited by a declaration-index traversal.
collectDecls ::
    ((Nat -> CollectIntSet Nat) -> a -> CollectIntSet a) ->
    a ->
    IntSet.IntSet
collectDecls trav = collectIntSet trav (IntSet.insert . natToInt)

-- ---------------------------------------------------------------------------
-- Declaration-index traversal, collection, and remapping
-- ---------------------------------------------------------------------------

-- | Traverse all declaration indices inside a signature declaration.
traverseDeclsDecl :: (Applicative f) => (Nat -> f Nat) -> Decl -> f Decl
traverseDeclsDecl f (MkDecl ks cons) =
    MkDecl <$> traverse (traverseDeclsKind f) ks <*> traverse (traverseDeclsCon f) cons
traverseDeclsDecl f (MkCoDecl ks cons) =
    MkCoDecl <$> traverse (traverseDeclsKind f) ks <*> traverse (traverseDeclsCon f) cons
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
traverseDeclsSlot f (SField mp t) = SField <$> traverseDeclsTy f mp <*> traverseDeclsTy f t
traverseDeclsSlot _ (SPrimField p) = pure (SPrimField p)
traverseDeclsSlot f (SSizeOrd rel s l r) = SSizeOrd rel s <$> traverseDeclsTy f l <*> traverseDeclsTy f r

-- | Traverse all declaration indices inside a type-family rule.
traverseDeclsRule :: (Applicative f) => (Nat -> f Nat) -> FamilyRule -> f FamilyRule
traverseDeclsRule f (MkFamilyRule ks pats rhs) =
    MkFamilyRule <$> traverse (traverseDeclsKind f) ks <*> traverse (traverseDeclsPat f) pats <*> traverseDeclsTy f rhs

-- | Traverse all declaration indices inside a type-family pattern.
traverseDeclsPat :: (Applicative f) => (Nat -> f Nat) -> FamilyPat -> f FamilyPat
traverseDeclsPat _ Capture = pure Capture
traverseDeclsPat f (Constructor d ps) = Constructor <$> f d <*> traverse (traverseDeclsPat f) ps
traverseDeclsPat f (Promoted d j ps) = Promoted <$> f d <*> pure j <*> traverse (traverseDeclsPat f) ps

-- | Traverse all declaration indices inside a kind.
traverseDeclsKind :: (Applicative f) => (Nat -> f Nat) -> Kind -> f Kind
traverseDeclsKind _ KType = pure KType
traverseDeclsKind _ (KUnboxed r) = pure (KUnboxed r)
traverseDeclsKind f (KTy t) = KTy <$> traverseDeclsTy f t
traverseDeclsKind f (KFun m k1 k2) =
    KFun <$> traverseDeclsTy f m <*> traverseDeclsKind f k1 <*> traverseDeclsKind f k2
traverseDeclsKind f (KCoFun t1 t2 k) =
    KCoFun <$> traverseDeclsTy f t1 <*> traverseDeclsTy f t2 <*> traverseDeclsKind f k

-- | Traverse all declaration indices inside a type.
traverseDeclsTy :: (Applicative f) => (Nat -> f Nat) -> Ty -> f Ty
traverseDeclsTy _ (TVar x) = pure (TVar x)
traverseDeclsTy _ TMatchability = pure TMatchability
traverseDeclsTy _ TMultiplicity = pure TMultiplicity
traverseDeclsTy _ TMultOne = pure TMultOne
traverseDeclsTy _ TMultMany = pure TMultMany
traverseDeclsTy f (TMultMul p q) = TMultMul <$> traverseDeclsTy f p <*> traverseDeclsTy f q
traverseDeclsTy _ TSize = pure TSize
traverseDeclsTy _ TExtSize = pure TExtSize
traverseDeclsTy _ TSize0 = pure TSize0
traverseDeclsTy f (TSizeUp i) = TSizeUp <$> traverseDeclsTy f i
traverseDeclsTy f (TSizeMax i j) = TSizeMax <$> traverseDeclsTy f i <*> traverseDeclsTy f j
traverseDeclsTy f (TSizeFin i) = TSizeFin <$> traverseDeclsTy f i
traverseDeclsTy _ TSizeInfty = pure TSizeInfty
traverseDeclsTy f (TSizeLt s i j) = TSizeLt s <$> traverseDeclsTy f i <*> traverseDeclsTy f j
traverseDeclsTy f (TSizeLe s i j) = TSizeLe s <$> traverseDeclsTy f i <*> traverseDeclsTy f j
traverseDeclsTy f (TSizeSub a b) = TSizeSub <$> traverseDeclsTy f a <*> traverseDeclsTy f b
traverseDeclsTy f (TDelayed s i fn) = TDelayed s <$> traverseDeclsTy f i <*> traverseDeclsTy f fn
traverseDeclsTy f (TSizeArr p b) = TSizeArr <$> traverseDeclsTy f p <*> traverseDeclsTy f b
traverseDeclsTy f (TArr tm m mp a b) = TArr tm <$> traverseDeclsTy f m <*> traverseDeclsTy f mp <*> traverseDeclsTy f a <*> traverseDeclsTy f b
traverseDeclsTy f (TAll tm m k b) = TAll tm <$> traverseDeclsTy f m <*> traverseDeclsKind f k <*> traverseDeclsTy f b
traverseDeclsTy f (TExists fl k b) = TExists fl <$> traverseDeclsKind f k <*> traverseDeclsTy f b
traverseDeclsTy f (TPi tm vis mp a b) = TPi tm vis <$> traverseDeclsTy f mp <*> traverseDeclsTy f a <*> traverseDeclsTy f b
traverseDeclsTy f (TCoArr t1 t2 b) = TCoArr <$> traverseDeclsTy f t1 <*> traverseDeclsTy f t2 <*> traverseDeclsTy f b
traverseDeclsTy f (TCoArrR t1 t2 b) = TCoArrR <$> traverseDeclsTy f t1 <*> traverseDeclsTy f t2 <*> traverseDeclsTy f b
traverseDeclsTy f (TCon d) = TCon <$> f d
traverseDeclsTy f (TFam fam args) = TFam <$> f fam <*> traverse (traverseDeclsTy f) args
traverseDeclsTy f (THidden e) = THidden <$> traverseDeclsExpr f e
traverseDeclsTy _ (TPrim p) = pure (TPrim p)
traverseDeclsTy f (TSolo field) = TSolo <$> traverseDeclsTy f field
traverseDeclsTy f (TApp fun a) = TApp <$> traverseDeclsTy f fun <*> traverseDeclsTy f a
traverseDeclsTy f (TCast u kco) = TCast <$> traverseDeclsTy f u <*> traverseDeclsKCo f kco
traverseDeclsTy f (TCApp fun co) = TCApp <$> traverseDeclsTy f fun <*> traverseDeclsCo f co
traverseDeclsTy f (TPro d i ts fs) =
    TPro <$> f d <*> pure i <*> traverse (traverseDeclsTy f) ts <*> traverse (traverseDeclsTy f) fs
traverseDeclsTy f (TTm e) = TTm <$> traverseDeclsExpr f e

-- | Traverse all declaration indices inside a kind coercion.
traverseDeclsKCo :: (Applicative f) => (Nat -> f Nat) -> KCo -> f KCo
traverseDeclsKCo f (KCoRefl k) = KCoRefl <$> traverseDeclsKind f k
traverseDeclsKCo f (KCoSym k) = KCoSym <$> traverseDeclsKCo f k
traverseDeclsKCo f (KCoTrans k1 k2) = KCoTrans <$> traverseDeclsKCo f k1 <*> traverseDeclsKCo f k2
traverseDeclsKCo f (KCoTy c) = KCoTy <$> traverseDeclsCo f c
traverseDeclsKCo f (KCoFunK cm k1 k2) = KCoFunK <$> traverseDeclsCo f cm <*> traverseDeclsKCo f k1 <*> traverseDeclsKCo f k2
traverseDeclsKCo f (KCoCoFun e1 e2 kb) = KCoCoFun <$> traverseDeclsCo f e1 <*> traverseDeclsCo f e2 <*> traverseDeclsKCo f kb
traverseDeclsKCo f (KCoAllDom rco) = KCoAllDom <$> traverseDeclsRCo f rco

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
traverseDeclsCo f (CoCApp c0 c1 c2) = CoCApp <$> traverseDeclsCo f c0 <*> traverseDeclsCo f c1 <*> traverseDeclsCo f c2
traverseDeclsCo f (CoAppL c) = CoAppL <$> traverseDeclsCo f c
traverseDeclsCo f (CoAppR c) = CoAppR <$> traverseDeclsCo f c
traverseDeclsCo f (CoPro d i ts cs) =
    CoPro <$> f d <*> pure i <*> traverse (traverseDeclsTy f) ts <*> traverse (traverseDeclsCo f) cs
traverseDeclsCo f (CoStep e1 e2) = CoStep <$> traverseDeclsExpr f e1 <*> traverseDeclsExpr f e2
traverseDeclsCo f (CoNth k c) = CoNth k <$> traverseDeclsCo f c
traverseDeclsCo f (CoCall fun cs) = CoCall <$> traverseDeclsExpr f fun <*> traverse (traverseDeclsCo f) cs
traverseDeclsCo f (CoFunExt d left right proof) = CoFunExt <$> f d <*> traverseDeclsTy f left <*> traverseDeclsTy f right <*> traverseDeclsExpr f proof
traverseDeclsCo f (CoCase q r s cs) = CoCase <$> traverseDeclsTy f q <*> traverseDeclsCo f r <*> traverseDeclsCo f s <*> traverse (traverseDeclsCo f) cs
traverseDeclsCo f (CoCaseR q i k1 k2 r s cs) =
    CoCaseR
        <$> traverseDeclsTy f q
        <*> traverseDeclsCo f i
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
traverseDeclsCo f (CoKindDom kco) = CoKindDom <$> traverseDeclsKCo f kco
traverseDeclsCo f (CoMultMul c1 c2) = CoMultMul <$> traverseDeclsCo f c1 <*> traverseDeclsCo f c2
traverseDeclsCo f (CoSelMult c) = CoSelMult <$> traverseDeclsCo f c
traverseDeclsCo f (CoSelMultR r) = CoSelMultR <$> traverseDeclsRCo f r
traverseDeclsCo f (CoSizeUp c) = CoSizeUp <$> traverseDeclsCo f c
traverseDeclsCo f (CoSizeUpDom c) = CoSizeUpDom <$> traverseDeclsCo f c
traverseDeclsCo f (CoSizeMax c1 c2) = CoSizeMax <$> traverseDeclsCo f c1 <*> traverseDeclsCo f c2
traverseDeclsCo f (CoSizeFin c) = CoSizeFin <$> traverseDeclsCo f c
traverseDeclsCo f (CoSizeFinDom c) = CoSizeFinDom <$> traverseDeclsCo f c
traverseDeclsCo f (CoSizeLt s c1 c2) = CoSizeLt s <$> traverseDeclsCo f c1 <*> traverseDeclsCo f c2
traverseDeclsCo f (CoSizeLe s c1 c2) = CoSizeLe s <$> traverseDeclsCo f c1 <*> traverseDeclsCo f c2
traverseDeclsCo f (CoSizeOrdL c) = CoSizeOrdL <$> traverseDeclsCo f c
traverseDeclsCo f (CoSizeOrdR c) = CoSizeOrdR <$> traverseDeclsCo f c
traverseDeclsCo f (CoSizeSub c1 c2) = CoSizeSub <$> traverseDeclsCo f c1 <*> traverseDeclsCo f c2
traverseDeclsCo f (CoSizeSubL c) = CoSizeSubL <$> traverseDeclsCo f c
traverseDeclsCo f (CoSizeSubR c) = CoSizeSubR <$> traverseDeclsCo f c
traverseDeclsCo f (CoDelayed s c1 c2) = CoDelayed s <$> traverseDeclsCo f c1 <*> traverseDeclsCo f c2
traverseDeclsCo f (CoDelayedSize r) = CoDelayedSize <$> traverseDeclsRCo f r
traverseDeclsCo f (CoDelayedFn r) = CoDelayedFn <$> traverseDeclsRCo f r
traverseDeclsCo f (CoSizeArr c1 c2) = CoSizeArr <$> traverseDeclsCo f c1 <*> traverseDeclsCo f c2
traverseDeclsCo f (CoSizeArrDom r) = CoSizeArrDom <$> traverseDeclsRCo f r
traverseDeclsCo f (CoSizeArrCod c) = CoSizeArrCod <$> traverseDeclsCo f c
traverseDeclsCo f (CoArr tm m cpi c1 c2) = CoArr tm <$> traverseDeclsTy f m <*> traverseDeclsCo f cpi <*> traverseDeclsCo f c1 <*> traverseDeclsCo f c2
traverseDeclsCo f (CoAll tm m k c) = CoAll tm <$> traverseDeclsTy f m <*> traverseDeclsKind f k <*> traverseDeclsCo f c
traverseDeclsCo f (CoAllD tm cm kco c) = CoAllD tm <$> traverseDeclsCo f cm <*> traverseDeclsKCo f kco <*> traverseDeclsCo f c
traverseDeclsCo f (CoExists fl c) = CoExists fl <$> traverseDeclsCo f c
traverseDeclsCo f (CoPi tm v1 v2 mp a c) = CoPi tm v1 v2 <$> traverseDeclsTy f mp <*> traverseDeclsTy f a <*> traverseDeclsCo f c
traverseDeclsCo f (CoPiD tm v1 v2 cpi c1 c2) = CoPiD tm v1 v2 <$> traverseDeclsCo f cpi <*> traverseDeclsCo f c1 <*> traverseDeclsCo f c2
traverseDeclsCo f (CoCoArr e1 e2 b) = CoCoArr <$> traverseDeclsCo f e1 <*> traverseDeclsCo f e2 <*> traverseDeclsCo f b
traverseDeclsCo f (CoPiDom c) = CoPiDom <$> traverseDeclsCo f c
traverseDeclsCo f (CoDom c) = CoDom <$> traverseDeclsCo f c
traverseDeclsCo f (CoCod c) = CoCod <$> traverseDeclsCo f c
traverseDeclsCo f (CoInst c arg) = CoInst <$> traverseDeclsCo f c <*> traverseDeclsCo f arg
traverseDeclsCo f (CoInstR c arg) = CoInstR <$> traverseDeclsCo f c <*> traverseDeclsCo f arg
traverseDeclsCo f (CoCoInst c c1 c2) = CoCoInst <$> traverseDeclsCo f c <*> traverseDeclsCo f c1 <*> traverseDeclsCo f c2
traverseDeclsCo f (CoGRefl t c) = CoGRefl <$> traverseDeclsTy f t <*> traverseDeclsCo f c
traverseDeclsCo f (CoGReflFun t kco) = CoGReflFun <$> traverseDeclsTy f t <*> traverseDeclsKCo f kco
traverseDeclsCo f (CoLam tm mp ca cb) = CoLam tm <$> traverseDeclsTy f mp <*> traverseDeclsCo f ca <*> traverseDeclsCo f cb
traverseDeclsCo f (CoLamR tm vl vr mp ca cb) = CoLamR tm vl vr <$> traverseDeclsTy f mp <*> traverseDeclsCo f ca <*> traverseDeclsCo f cb
traverseDeclsCo f (CoTLam tm kco cb) = CoTLam tm <$> traverseDeclsKCo f kco <*> traverseDeclsCo f cb
traverseDeclsCo f (CoCoLam e1 e2 cb) = CoCoLam <$> traverseDeclsCo f e1 <*> traverseDeclsCo f e2 <*> traverseDeclsCo f cb
traverseDeclsCo f (CoFix ca cb) = CoFix <$> traverseDeclsCo f ca <*> traverseDeclsCo f cb
traverseDeclsCo f (CoLet mp ca ce cb) = CoLet <$> traverseDeclsTy f mp <*> traverseDeclsCo f ca <*> traverseDeclsCo f ce <*> traverseDeclsCo f cb
traverseDeclsCo f (CoAbsurd dr c1 c2) = CoAbsurd <$> traverseDeclsCo f dr <*> traverseDeclsCo f c1 <*> traverseDeclsCo f c2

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
traverseDeclsRCo f (RCoArr tm m cpi r1 r2) = RCoArr tm <$> traverseDeclsTy f m <*> traverseDeclsCo f cpi <*> traverseDeclsRCo f r1 <*> traverseDeclsRCo f r2
traverseDeclsRCo f (RCoAll tm m k r) = RCoAll tm <$> traverseDeclsTy f m <*> traverseDeclsKind f k <*> traverseDeclsRCo f r
traverseDeclsRCo f (RCoAllD tm cm kco r) = RCoAllD tm <$> traverseDeclsCo f cm <*> traverseDeclsKCo f kco <*> traverseDeclsRCo f r
traverseDeclsRCo f (RCoExists fl r) = RCoExists fl <$> traverseDeclsRCo f r
traverseDeclsRCo f (RCoPi tm v1 v2 mp a r) = RCoPi tm v1 v2 <$> traverseDeclsTy f mp <*> traverseDeclsTy f a <*> traverseDeclsRCo f r
traverseDeclsRCo f (RCoPiD tm v1 v2 cpi c r) = RCoPiD tm v1 v2 <$> traverseDeclsCo f cpi <*> traverseDeclsCo f c <*> traverseDeclsRCo f r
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
traverseDeclsRCo f (RCoSizeArr c r) = RCoSizeArr <$> traverseDeclsCo f c <*> traverseDeclsRCo f r
traverseDeclsRCo f (RCoSizeArrCod r) = RCoSizeArrCod <$> traverseDeclsRCo f r
traverseDeclsRCo f (RCoSoloField r) = RCoSoloField <$> traverseDeclsRCo f r

-- | Traverse all declaration indices inside a representational argument.
traverseDeclsRArg :: (Applicative f) => (Nat -> f Nat) -> RArg -> f RArg
traverseDeclsRArg f (RANom c) = RANom <$> traverseDeclsCo f c
traverseDeclsRArg f (RARep r) = RARep <$> traverseDeclsRCo f r
traverseDeclsRArg f (RAPhant t1 t2) = RAPhant <$> traverseDeclsTy f t1 <*> traverseDeclsTy f t2
traverseDeclsRArg f (RASizeOrd ev) = RASizeOrd <$> traverseDeclsSizeOrdEv f ev
traverseDeclsRArg f (RASizeSub ev) = RASizeSub <$> traverseDeclsSizeSubEv f ev

-- | Traverse all declaration indices inside zero-bit size ordering evidence.
traverseDeclsSizeOrdEv :: (Applicative f) => (Nat -> f Nat) -> SizeOrdEv -> f SizeOrdEv
traverseDeclsSizeOrdEv _ (SOrdVar x) = pure (SOrdVar x)
traverseDeclsSizeOrdEv f (SOrdCast ev c1 c2) = SOrdCast <$> traverseDeclsSizeOrdEv f ev <*> traverseDeclsCo f c1 <*> traverseDeclsCo f c2
traverseDeclsSizeOrdEv f (SOrdReflLe s t) = SOrdReflLe s <$> traverseDeclsTy f t
traverseDeclsSizeOrdEv f (SOrdZeroLe t) = SOrdZeroLe <$> traverseDeclsTy f t
traverseDeclsSizeOrdEv f (SOrdUpLt t) = SOrdUpLt <$> traverseDeclsTy f t
traverseDeclsSizeOrdEv f (SOrdTransLe s e1 e2) = SOrdTransLe s <$> traverseDeclsSizeOrdEv f e1 <*> traverseDeclsSizeOrdEv f e2
traverseDeclsSizeOrdEv f (SOrdTransLt s e1 e2) = SOrdTransLt s <$> traverseDeclsSizeOrdEv f e1 <*> traverseDeclsSizeOrdEv f e2
traverseDeclsSizeOrdEv f (SOrdTransLtLe s e1 e2) = SOrdTransLtLe s <$> traverseDeclsSizeOrdEv f e1 <*> traverseDeclsSizeOrdEv f e2
traverseDeclsSizeOrdEv f (SOrdTransLeLt s e1 e2) = SOrdTransLeLt s <$> traverseDeclsSizeOrdEv f e1 <*> traverseDeclsSizeOrdEv f e2
traverseDeclsSizeOrdEv f (SOrdLtToLe e) = SOrdLtToLe <$> traverseDeclsSizeOrdEv f e
traverseDeclsSizeOrdEv f (SOrdUpMonoLe e) = SOrdUpMonoLe <$> traverseDeclsSizeOrdEv f e
traverseDeclsSizeOrdEv f (SOrdUpMonoLt e) = SOrdUpMonoLt <$> traverseDeclsSizeOrdEv f e
traverseDeclsSizeOrdEv f (SOrdLtUp e) = SOrdLtUp <$> traverseDeclsSizeOrdEv f e
traverseDeclsSizeOrdEv f (SOrdUpLe e) = SOrdUpLe <$> traverseDeclsSizeOrdEv f e
traverseDeclsSizeOrdEv f (SOrdMaxL t1 t2) = SOrdMaxL <$> traverseDeclsTy f t1 <*> traverseDeclsTy f t2
traverseDeclsSizeOrdEv f (SOrdMaxR t1 t2) = SOrdMaxR <$> traverseDeclsTy f t1 <*> traverseDeclsTy f t2
traverseDeclsSizeOrdEv f (SOrdMaxLubLe e1 e2) = SOrdMaxLubLe <$> traverseDeclsSizeOrdEv f e1 <*> traverseDeclsSizeOrdEv f e2
traverseDeclsSizeOrdEv f (SOrdMaxLubLt s e1 e2) = SOrdMaxLubLt s <$> traverseDeclsSizeOrdEv f e1 <*> traverseDeclsSizeOrdEv f e2
traverseDeclsSizeOrdEv f (SOrdFinInf t) = SOrdFinInf <$> traverseDeclsTy f t
traverseDeclsSizeOrdEv f (SOrdLeInf t) = SOrdLeInf <$> traverseDeclsTy f t
traverseDeclsSizeOrdEv f (SOrdExtZeroLe t) = SOrdExtZeroLe <$> traverseDeclsTy f t
traverseDeclsSizeOrdEv f (SOrdFinMonoLe e) = SOrdFinMonoLe <$> traverseDeclsSizeOrdEv f e
traverseDeclsSizeOrdEv f (SOrdFinUnpackLe e) = SOrdFinUnpackLe <$> traverseDeclsSizeOrdEv f e
traverseDeclsSizeOrdEv f (SOrdFinLt e) = SOrdFinLt <$> traverseDeclsSizeOrdEv f e
traverseDeclsSizeOrdEv f (SOrdFinUnpackLt e) = SOrdFinUnpackLt <$> traverseDeclsSizeOrdEv f e
traverseDeclsSizeOrdEv f (SOrdExtLtToLe e) = SOrdExtLtToLe <$> traverseDeclsSizeOrdEv f e
traverseDeclsSizeOrdEv f (SOrdExtUpLe e) = SOrdExtUpLe <$> traverseDeclsSizeOrdEv f e
traverseDeclsSizeOrdEv f (SOrdExtLtToUpLe e) = SOrdExtLtToUpLe <$> traverseDeclsSizeOrdEv f e
traverseDeclsSizeOrdEv f (SOrdExtMaxLubLe e1 e2) = SOrdExtMaxLubLe <$> traverseDeclsSizeOrdEv f e1 <*> traverseDeclsSizeOrdEv f e2

-- | Traverse all declaration indices inside zero-bit size subtyping evidence.
traverseDeclsSizeSubEv :: (Applicative f) => (Nat -> f Nat) -> SizeSubEv -> f SizeSubEv
traverseDeclsSizeSubEv _ (SSubVar x) = pure (SSubVar x)
traverseDeclsSizeSubEv f (SubCast ev co) = SubCast <$> traverseDeclsSizeSubEv f ev <*> traverseDeclsCo f co
traverseDeclsSizeSubEv f (SubRefl t) = SubRefl <$> traverseDeclsTy f t
traverseDeclsSizeSubEv f (SubTrans e1 e2) = SubTrans <$> traverseDeclsSizeSubEv f e1 <*> traverseDeclsSizeSubEv f e2
traverseDeclsSizeSubEv f (SubFun tm mf mp e1 e2) =
    SubFun tm <$> traverseDeclsTy f mf <*> traverseDeclsTy f mp <*> traverseDeclsSizeSubEv f e1 <*> traverseDeclsSizeSubEv f e2
traverseDeclsSizeSubEv f (SubDelay s i j fn1 fn2 ordEv subEv) =
    SubDelay s
        <$> traverseDeclsTy f i
        <*> traverseDeclsTy f j
        <*> traverseDeclsTy f fn1
        <*> traverseDeclsTy f fn2
        <*> traverseDeclsSizeOrdEv f ordEv
        <*> traverseDeclsSizeSubEv f subEv

-- | Traverse all declaration indices inside a directed sub-multiplicity coercion.
traverseDeclsSubMultCo :: (Applicative f) => (Nat -> f Nat) -> SubMultCo -> f SubMultCo
traverseDeclsSubMultCo f (SMCoRefl t) = SMCoRefl <$> traverseDeclsTy f t
traverseDeclsSubMultCo f (SMCoOne tm mf w a b) = SMCoOne tm <$> traverseDeclsTy f mf <*> traverseDeclsTy f w <*> traverseDeclsTy f a <*> traverseDeclsTy f b
traverseDeclsSubMultCo f (SMCoArr tm mf mp sc1 sc2) =
    SMCoArr tm <$> traverseDeclsTy f mf <*> traverseDeclsTy f mp <*> traverseDeclsSubMultCo f sc1 <*> traverseDeclsSubMultCo f sc2
traverseDeclsSubMultCo f (SMCoAll tm mf k sc) = SMCoAll tm <$> traverseDeclsTy f mf <*> traverseDeclsKind f k <*> traverseDeclsSubMultCo f sc
traverseDeclsSubMultCo f (SMCoPi tm vis mp a sc) = SMCoPi tm vis <$> traverseDeclsTy f mp <*> traverseDeclsTy f a <*> traverseDeclsSubMultCo f sc
traverseDeclsSubMultCo f (SMCoTrans sc1 sc2) = SMCoTrans <$> traverseDeclsSubMultCo f sc1 <*> traverseDeclsSubMultCo f sc2

-- | Traverse all declaration indices inside an expression.
traverseDeclsExpr :: (Applicative f) => (Nat -> f Nat) -> Expr -> f Expr
traverseDeclsExpr _ (EVar x) = pure (EVar x)
traverseDeclsExpr _ (EMatch fl) = pure (EMatch fl)
traverseDeclsExpr _ EMultOne = pure EMultOne
traverseDeclsExpr _ EMultMany = pure EMultMany
traverseDeclsExpr f (EMultMul p q) = EMultMul <$> traverseDeclsExpr f p <*> traverseDeclsExpr f q
traverseDeclsExpr _ ESize0 = pure ESize0
traverseDeclsExpr f (ESizeUp e) = ESizeUp <$> traverseDeclsExpr f e
traverseDeclsExpr f (ESizeMax e1 e2) = ESizeMax <$> traverseDeclsExpr f e1 <*> traverseDeclsExpr f e2
traverseDeclsExpr f (ESizeFin e) = ESizeFin <$> traverseDeclsExpr f e
traverseDeclsExpr _ ESizeInfty = pure ESizeInfty
traverseDeclsExpr f (ELam tm mp a b) = ELam tm <$> traverseDeclsTy f mp <*> traverseDeclsTy f a <*> traverseDeclsExpr f b
traverseDeclsExpr f (ELamR tm vis mp a b) = ELamR tm vis <$> traverseDeclsTy f mp <*> traverseDeclsTy f a <*> traverseDeclsExpr f b
traverseDeclsExpr f (EApp fun a) = EApp <$> traverseDeclsExpr f fun <*> traverseDeclsExpr f a
traverseDeclsExpr f (ETLam tm k b) = ETLam tm <$> traverseDeclsKind f k <*> traverseDeclsExpr f b
traverseDeclsExpr f (ETApp e t) = ETApp <$> traverseDeclsExpr f e <*> traverseDeclsTy f t
traverseDeclsExpr f (ECoLam t1 t2 b) = ECoLam <$> traverseDeclsTy f t1 <*> traverseDeclsTy f t2 <*> traverseDeclsExpr f b
traverseDeclsExpr f (ECoLamR t1 t2 b) = ECoLamR <$> traverseDeclsTy f t1 <*> traverseDeclsTy f t2 <*> traverseDeclsExpr f b
traverseDeclsExpr f (EPack d w e) = EPack <$> traverseDeclsTy f d <*> traverseDeclsTy f w <*> traverseDeclsExpr f e
traverseDeclsExpr f (EUnpackPack q d w e b) =
    EUnpackPack <$> traverseDeclsTy f q <*> traverseDeclsTy f d <*> traverseDeclsTy f w <*> traverseDeclsExpr f e <*> traverseDeclsExpr f b
traverseDeclsExpr f (EUnpackCase sc p r arms) =
    EUnpackCase <$> traverseDeclsTy f sc <*> traverseDeclsExpr f p <*> traverseDeclsTy f r <*> traverse (traverseDeclsExpr f) arms
traverseDeclsExpr f (EUnpackNested sc p r arms) =
    EUnpackNested <$> traverseDeclsTy f sc <*> traverseDeclsExpr f p <*> traverseDeclsTy f r <*> traverse (traverseDeclsExpr f) arms
traverseDeclsExpr f (EUnpack q sc p r b) =
    EUnpack <$> traverseDeclsTy f q <*> traverseDeclsTy f sc <*> traverseDeclsExpr f p <*> traverseDeclsTy f r <*> traverseDeclsExpr f b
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
traverseDeclsExpr f (ESubMult e sc) = ESubMult <$> traverseDeclsExpr f e <*> traverseDeclsSubMultCo f sc
traverseDeclsExpr f (ESizeOrdLam p b) = ESizeOrdLam <$> traverseDeclsTy f p <*> traverseDeclsExpr f b
traverseDeclsExpr f (ESizeSubLam a b body) = ESizeSubLam <$> traverseDeclsTy f a <*> traverseDeclsTy f b <*> traverseDeclsExpr f body
traverseDeclsExpr f (ESizeOrdApp e ev) = ESizeOrdApp <$> traverseDeclsExpr f e <*> traverseDeclsSizeOrdEv f ev
traverseDeclsExpr f (ESizeSubApp e ev) = ESizeSubApp <$> traverseDeclsExpr f e <*> traverseDeclsSizeSubEv f ev
traverseDeclsExpr f (EDelay s i fn e) = EDelay s <$> traverseDeclsTy f i <*> traverseDeclsTy f fn <*> traverseDeclsExpr f e
traverseDeclsExpr f (EForce j ev e) = EForce <$> traverseDeclsTy f j <*> traverseDeclsSizeOrdEv f ev <*> traverseDeclsExpr f e
traverseDeclsExpr f (ECoerceSize e ev) = ECoerceSize <$> traverseDeclsExpr f e <*> traverseDeclsSizeSubEv f ev
traverseDeclsExpr f (ECon d i ts ord xs kos es) =
    ECon
        <$> f d
        <*> pure i
        <*> traverse (traverseDeclsTy f) ts
        <*> pure ord
        <*> traverse (traverseDeclsTy f) xs
        <*> traverse (traverseDeclsRArg f) kos
        <*> traverse (traverseDeclsExpr f) es
traverseDeclsExpr f (ECase q s r alts) =
    ECase <$> traverseDeclsTy f q <*> traverseDeclsExpr f s <*> traverseDeclsTy f r <*> traverse (traverseDeclsExpr f) alts
traverseDeclsExpr f (ECaseMatch s r m u) =
    ECaseMatch <$> traverseDeclsExpr f s <*> traverseDeclsTy f r <*> traverseDeclsExpr f m <*> traverseDeclsExpr f u
traverseDeclsExpr f (ECaseR q i s c r alts) =
    ECaseR <$> traverseDeclsTy f q <*> traverseDeclsTy f i <*> traverseDeclsExpr f s <*> traverseDeclsCo f c <*> traverseDeclsTy f r <*> traverse (traverseDeclsExpr f) alts
traverseDeclsExpr f (ESolo field) = ESolo <$> traverseDeclsExpr f field
traverseDeclsExpr f (ECaseSolo producer arm) =
    ECaseSolo <$> traverseDeclsExpr f producer <*> traverseDeclsExpr f arm
traverseDeclsExpr f (EIntAdd w a b) =
    EIntAdd w <$> traverseDeclsExpr f a <*> traverseDeclsExpr f b
traverseDeclsExpr f (ECaseLit s r keys arms def) =
    ECaseLit <$> traverseDeclsExpr f s <*> traverseDeclsTy f r <*> pure keys <*> traverse (traverseDeclsExpr f) arms <*> traverseDeclsExpr f def
traverseDeclsExpr f (ELet mp a e b) = ELet <$> traverseDeclsTy f mp <*> traverseDeclsTy f a <*> traverseDeclsExpr f e <*> traverseDeclsExpr f b
traverseDeclsExpr f (EFix a e) = EFix <$> traverseDeclsTy f a <*> traverseDeclsExpr f e
traverseDeclsExpr _ (ELit l) = pure (ELit l)
traverseDeclsExpr f (ETy t) = ETy <$> traverseDeclsTy f t
traverseDeclsExpr f (EAbsurd r c) = EAbsurd <$> traverseDeclsTy f r <*> traverseDeclsCo f c

-- | Collect all declaration indices referenced by a signature declaration.
declRefs :: Decl -> IntSet.IntSet
declRefs = collectDecls traverseDeclsDecl

-- | Collect all declaration indices referenced by a kind.
kindRefs :: Kind -> IntSet.IntSet
kindRefs = collectDecls traverseDeclsKind

-- | Collect all declaration indices referenced by a type.
tyRefs :: Ty -> IntSet.IntSet
tyRefs = collectDecls traverseDeclsTy

-- | Collect all declaration indices referenced by an expression.
exprRefs :: Expr -> IntSet.IntSet
exprRefs = collectDecls traverseDeclsExpr

-- | Look up a declaration index in a remapping table.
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

-- | Remap all declaration indices inside a kind coercion.
remapKCo :: IntMap.IntMap Int -> KCo -> Either String KCo
remapKCo dm = traverseDeclsKCo (remapIdx dm)

-- | Remap all declaration indices inside a nominal coercion.
remapCo :: IntMap.IntMap Int -> Co -> Either String Co
remapCo dm = traverseDeclsCo (remapIdx dm)

-- | Remap all declaration indices inside a representational coercion.
remapRCo :: IntMap.IntMap Int -> RCo -> Either String RCo
remapRCo dm = traverseDeclsRCo (remapIdx dm)

-- | Remap all declaration indices inside a representational argument.
remapRArg :: IntMap.IntMap Int -> RArg -> Either String RArg
remapRArg dm = traverseDeclsRArg (remapIdx dm)

-- | Remap all declaration indices inside a directed sub-multiplicity coercion.
remapSubMultCo :: IntMap.IntMap Int -> SubMultCo -> Either String SubMultCo
remapSubMultCo dm = traverseDeclsSubMultCo (remapIdx dm)

-- | Remap all declaration indices inside zero-bit size ordering evidence.
remapSizeOrdEv :: IntMap.IntMap Int -> SizeOrdEv -> Either String SizeOrdEv
remapSizeOrdEv dm = traverseDeclsSizeOrdEv (remapIdx dm)

-- | Remap all declaration indices inside zero-bit size subtyping evidence.
remapSizeSubEv :: IntMap.IntMap Int -> SizeSubEv -> Either String SizeSubEv
remapSizeSubEv dm = traverseDeclsSizeSubEv (remapIdx dm)

-- | Remap all declaration indices inside an expression.
remapExpr :: IntMap.IntMap Int -> Expr -> Either String Expr
remapExpr dm = traverseDeclsExpr (remapIdx dm)

-- ---------------------------------------------------------------------------
-- De Bruijn variable traversal and re-indexing
-- ---------------------------------------------------------------------------

-- | Traverse de Bruijn variables inside a kind with the current binder depth.
traverseVarsKind :: (Applicative f) => (Int -> Nat -> f Nat) -> Int -> Kind -> f Kind
traverseVarsKind _ _ KType = pure KType
traverseVarsKind _ _ (KUnboxed rep) = pure (KUnboxed rep)
traverseVarsKind f c (KTy a) = KTy <$> traverseVarsTy f c a
traverseVarsKind f c (KFun m k1 k2) =
    KFun <$> traverseVarsTy f c m <*> traverseVarsKind f c k1 <*> traverseVarsKind f (c + 1) k2
traverseVarsKind f c (KCoFun t1 t2 k) =
    KCoFun <$> traverseVarsTy f c t1 <*> traverseVarsTy f c t2 <*> traverseVarsKind f (c + 1) k

-- | Traverse de Bruijn variables inside a type with the current binder depth.
traverseVarsTy :: (Applicative f) => (Int -> Nat -> f Nat) -> Int -> Ty -> f Ty
traverseVarsTy _ _ TMatchability = pure TMatchability
traverseVarsTy _ _ TMultiplicity = pure TMultiplicity
traverseVarsTy _ _ TMultOne = pure TMultOne
traverseVarsTy _ _ TMultMany = pure TMultMany
traverseVarsTy f c (TMultMul p q) = TMultMul <$> traverseVarsTy f c p <*> traverseVarsTy f c q
traverseVarsTy _ _ TSize = pure TSize
traverseVarsTy _ _ TExtSize = pure TExtSize
traverseVarsTy _ _ TSize0 = pure TSize0
traverseVarsTy f c (TSizeUp i) = TSizeUp <$> traverseVarsTy f c i
traverseVarsTy f c (TSizeMax i j) = TSizeMax <$> traverseVarsTy f c i <*> traverseVarsTy f c j
traverseVarsTy f c (TSizeFin i) = TSizeFin <$> traverseVarsTy f c i
traverseVarsTy _ _ TSizeInfty = pure TSizeInfty
traverseVarsTy f c (TSizeLt s i j) = TSizeLt s <$> traverseVarsTy f c i <*> traverseVarsTy f c j
traverseVarsTy f c (TSizeLe s i j) = TSizeLe s <$> traverseVarsTy f c i <*> traverseVarsTy f c j
traverseVarsTy f c (TSizeSub a b) = TSizeSub <$> traverseVarsTy f c a <*> traverseVarsTy f c b
traverseVarsTy f c (TDelayed s i fn) = TDelayed s <$> traverseVarsTy f c i <*> traverseVarsTy f c fn
traverseVarsTy f c (TSizeArr p b) = TSizeArr <$> traverseVarsTy f c p <*> traverseVarsTy f c b
traverseVarsTy f c (TVar x) = TVar <$> f c x
traverseVarsTy f c (TArr tm mf mp a b) = TArr tm <$> traverseVarsTy f c mf <*> traverseVarsTy f c mp <*> traverseVarsTy f c a <*> traverseVarsTy f c b
traverseVarsTy f c (TAll tm mf ka b) =
    TAll tm <$> traverseVarsTy f c mf <*> traverseVarsKind f c ka <*> traverseVarsTy f (c + 1) b
traverseVarsTy f c (TExists flag ka b) =
    TExists flag <$> traverseVarsKind f c ka <*> traverseVarsTy f (c + 1) b
traverseVarsTy f c (TPi tm vis mp a b) = TPi tm vis <$> traverseVarsTy f c mp <*> traverseVarsTy f c a <*> traverseVarsTy f (c + 1) b
traverseVarsTy f c (TCoArr t1 t2 b) =
    TCoArr <$> traverseVarsTy f c t1 <*> traverseVarsTy f c t2 <*> traverseVarsTy f (c + 1) b
traverseVarsTy f c (TCoArrR t1 t2 b) =
    TCoArrR <$> traverseVarsTy f c t1 <*> traverseVarsTy f c t2 <*> traverseVarsTy f (c + 1) b
traverseVarsTy f c (THidden p) = THidden <$> traverseVarsExpr f c p
traverseVarsTy f c (TFam fam args) = TFam fam <$> traverse (traverseVarsTy f c) args
traverseVarsTy _ _ (TCon d) = pure (TCon d)
traverseVarsTy _ _ (TPrim p) = pure (TPrim p)
traverseVarsTy f c (TSolo field) = TSolo <$> traverseVarsTy f c field
traverseVarsTy f c (TApp fun a) = TApp <$> traverseVarsTy f c fun <*> traverseVarsTy f c a
traverseVarsTy f c (TCast t kco) = TCast <$> traverseVarsTy f c t <*> traverseVarsKCo f c kco
traverseVarsTy f c (TCApp fun co) = TCApp <$> traverseVarsTy f c fun <*> traverseVarsCo f c co
traverseVarsTy f c (TPro d i ts fs) =
    TPro d i <$> traverse (traverseVarsTy f c) ts <*> traverse (traverseVarsTy f c) fs
traverseVarsTy f c (TTm e) = TTm <$> traverseVarsExpr f c e

-- | Traverse de Bruijn variables inside a kind coercion with the current binder depth.
traverseVarsKCo :: (Applicative f) => (Int -> Nat -> f Nat) -> Int -> KCo -> f KCo
traverseVarsKCo f c (KCoRefl k) = KCoRefl <$> traverseVarsKind f c k
traverseVarsKCo f c (KCoSym k) = KCoSym <$> traverseVarsKCo f c k
traverseVarsKCo f c (KCoTrans k1 k2) = KCoTrans <$> traverseVarsKCo f c k1 <*> traverseVarsKCo f c k2
traverseVarsKCo f c (KCoTy co) = KCoTy <$> traverseVarsCo f c co
traverseVarsKCo f c (KCoFunK cm k1 k2) =
    KCoFunK <$> traverseVarsCo f c cm <*> traverseVarsKCo f c k1 <*> traverseVarsKCo f (c + 1) k2
traverseVarsKCo f c (KCoCoFun e1 e2 kb) =
    KCoCoFun <$> traverseVarsCo f c e1 <*> traverseVarsCo f c e2 <*> traverseVarsKCo f (c + 1) kb
traverseVarsKCo f c (KCoAllDom rco) = KCoAllDom <$> traverseVarsRCo f c rco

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
traverseVarsCo f c (CoCApp c0 c1 c2) = CoCApp <$> traverseVarsCo f c c0 <*> traverseVarsCo f c c1 <*> traverseVarsCo f c c2
traverseVarsCo f c (CoAppL co) = CoAppL <$> traverseVarsCo f c co
traverseVarsCo f c (CoAppR co) = CoAppR <$> traverseVarsCo f c co
traverseVarsCo f c (CoPro d i ts ks) =
    CoPro d i <$> traverse (traverseVarsTy f c) ts <*> traverse (traverseVarsCo f c) ks
traverseVarsCo f c (CoStep e1 e2) = CoStep <$> traverseVarsExpr f c e1 <*> traverseVarsExpr f c e2
traverseVarsCo f c (CoNth n co) = CoNth n <$> traverseVarsCo f c co
traverseVarsCo f c (CoCaseR q i k1 k2 r s0 ks) =
    CoCaseR
        <$> traverseVarsTy f c q
        <*> traverseVarsCo f c i
        <*> traverseVarsCo f c k1
        <*> traverseVarsCo f c k2
        <*> traverseVarsCo f c r
        <*> traverseVarsCo f c s0
        <*> traverse (traverseVarsCo f c) ks
traverseVarsCo f c (CoCase q r s0 ks) =
    CoCase <$> traverseVarsTy f c q <*> traverseVarsCo f c r <*> traverseVarsCo f c s0 <*> traverse (traverseVarsCo f c) ks
traverseVarsCo f c (CoCall fun ks) = CoCall <$> traverseVarsExpr f c fun <*> traverse (traverseVarsCo f c) ks
traverseVarsCo f c (CoFunExt d left right proof) = CoFunExt d <$> traverseVarsTy f c left <*> traverseVarsTy f c right <*> traverseVarsExpr f c proof
traverseVarsCo f c (CoFieldR j n xs kos es rco) =
    CoFieldR j n
        <$> traverse (traverseVarsTy f c) xs
        <*> traverse (traverseVarsRArg f c) kos
        <*> traverse (traverseVarsExpr f c) es
        <*> traverseVarsRCo f c rco
traverseVarsCo f c (CoCoArrL rco) = CoCoArrL <$> traverseVarsRCo f c rco
traverseVarsCo f c (CoCoArrR rco) = CoCoArrR <$> traverseVarsRCo f c rco
traverseVarsCo f c (CoKindDom kco) = CoKindDom <$> traverseVarsKCo f c kco
traverseVarsCo f c (CoMultMul c1 c2) = CoMultMul <$> traverseVarsCo f c c1 <*> traverseVarsCo f c c2
traverseVarsCo f c (CoSelMult co) = CoSelMult <$> traverseVarsCo f c co
traverseVarsCo f c (CoSelMultR rco) = CoSelMultR <$> traverseVarsRCo f c rco
traverseVarsCo f c (CoSizeUp co) = CoSizeUp <$> traverseVarsCo f c co
traverseVarsCo f c (CoSizeUpDom co) = CoSizeUpDom <$> traverseVarsCo f c co
traverseVarsCo f c (CoSizeMax c1 c2) = CoSizeMax <$> traverseVarsCo f c c1 <*> traverseVarsCo f c c2
traverseVarsCo f c (CoSizeFin co) = CoSizeFin <$> traverseVarsCo f c co
traverseVarsCo f c (CoSizeFinDom co) = CoSizeFinDom <$> traverseVarsCo f c co
traverseVarsCo f c (CoSizeLt s c1 c2) = CoSizeLt s <$> traverseVarsCo f c c1 <*> traverseVarsCo f c c2
traverseVarsCo f c (CoSizeLe s c1 c2) = CoSizeLe s <$> traverseVarsCo f c c1 <*> traverseVarsCo f c c2
traverseVarsCo f c (CoSizeOrdL co) = CoSizeOrdL <$> traverseVarsCo f c co
traverseVarsCo f c (CoSizeOrdR co) = CoSizeOrdR <$> traverseVarsCo f c co
traverseVarsCo f c (CoSizeSub c1 c2) = CoSizeSub <$> traverseVarsCo f c c1 <*> traverseVarsCo f c c2
traverseVarsCo f c (CoSizeSubL co) = CoSizeSubL <$> traverseVarsCo f c co
traverseVarsCo f c (CoSizeSubR co) = CoSizeSubR <$> traverseVarsCo f c co
traverseVarsCo f c (CoDelayed s c1 c2) = CoDelayed s <$> traverseVarsCo f c c1 <*> traverseVarsCo f c c2
traverseVarsCo f c (CoDelayedSize r) = CoDelayedSize <$> traverseVarsRCo f c r
traverseVarsCo f c (CoDelayedFn r) = CoDelayedFn <$> traverseVarsRCo f c r
traverseVarsCo f c (CoSizeArr c1 c2) = CoSizeArr <$> traverseVarsCo f c c1 <*> traverseVarsCo f c c2
traverseVarsCo f c (CoSizeArrDom r) = CoSizeArrDom <$> traverseVarsRCo f c r
traverseVarsCo f c (CoSizeArrCod co) = CoSizeArrCod <$> traverseVarsCo f c co
traverseVarsCo f c (CoArr tm mf cpi c1 c2) =
    CoArr tm <$> traverseVarsTy f c mf <*> traverseVarsCo f c cpi <*> traverseVarsCo f c c1 <*> traverseVarsCo f c c2
traverseVarsCo f c (CoAll tm mf ka co) =
    CoAll tm <$> traverseVarsTy f c mf <*> traverseVarsKind f c ka <*> traverseVarsCo f (c + 1) co
traverseVarsCo f c (CoAllD tm cm kco co) =
    CoAllD tm <$> traverseVarsCo f c cm <*> traverseVarsKCo f c kco <*> traverseVarsCo f (c + 1) co
traverseVarsCo f c (CoExists flag co) = CoExists flag <$> traverseVarsCo f c co
traverseVarsCo f c (CoPi tm vl vr mp a co) = CoPi tm vl vr <$> traverseVarsTy f c mp <*> traverseVarsTy f c a <*> traverseVarsCo f (c + 1) co
traverseVarsCo f c (CoPiD tm vl vr cpi c1 c2) = CoPiD tm vl vr <$> traverseVarsCo f c cpi <*> traverseVarsCo f c c1 <*> traverseVarsCo f (c + 1) c2
traverseVarsCo f c (CoCoArr e1 e2 b) = CoCoArr <$> traverseVarsCo f c e1 <*> traverseVarsCo f c e2 <*> traverseVarsCo f (c + 1) b
traverseVarsCo f c (CoPiDom co) = CoPiDom <$> traverseVarsCo f c co
traverseVarsCo f c (CoDom co) = CoDom <$> traverseVarsCo f c co
traverseVarsCo f c (CoCod co) = CoCod <$> traverseVarsCo f c co
traverseVarsCo f c (CoInst co arg) = CoInst <$> traverseVarsCo f c co <*> traverseVarsCo f c arg
traverseVarsCo f c (CoInstR co arg) = CoInstR <$> traverseVarsCo f c co <*> traverseVarsCo f c arg
traverseVarsCo f c (CoCoInst co c1 c2) = CoCoInst <$> traverseVarsCo f c co <*> traverseVarsCo f c c1 <*> traverseVarsCo f c c2
traverseVarsCo f c (CoGReflFun t kco) = CoGReflFun <$> traverseVarsTy f c t <*> traverseVarsKCo f c kco
traverseVarsCo f c (CoGRefl t co) = CoGRefl <$> traverseVarsTy f c t <*> traverseVarsCo f c co
traverseVarsCo f c (CoLam tm mp ca cb) = CoLam tm <$> traverseVarsTy f c mp <*> traverseVarsCo f c ca <*> traverseVarsCo f (c + 1) cb
traverseVarsCo f c (CoLamR tm vl vr mp ca cb) = CoLamR tm vl vr <$> traverseVarsTy f c mp <*> traverseVarsCo f c ca <*> traverseVarsCo f (c + 1) cb
traverseVarsCo f c (CoTLam tm kco cb) = CoTLam tm <$> traverseVarsKCo f c kco <*> traverseVarsCo f (c + 1) cb
traverseVarsCo f c (CoCoLam e1 e2 cb) = CoCoLam <$> traverseVarsCo f c e1 <*> traverseVarsCo f c e2 <*> traverseVarsCo f (c + 1) cb
traverseVarsCo f c (CoFix ca cb) = CoFix <$> traverseVarsCo f c ca <*> traverseVarsCo f (c + 1) cb
traverseVarsCo f c (CoLet mp ca ce cb) = CoLet <$> traverseVarsTy f c mp <*> traverseVarsCo f c ca <*> traverseVarsCo f c ce <*> traverseVarsCo f (c + 1) cb
traverseVarsCo f c (CoAbsurd dr c1 c2) = CoAbsurd <$> traverseVarsCo f c dr <*> traverseVarsCo f c c1 <*> traverseVarsCo f c c2

-- | Traverse de Bruijn variables inside a representational coercion with the current binder depth.
traverseVarsRCo :: (Applicative f) => (Int -> Nat -> f Nat) -> Int -> RCo -> f RCo
traverseVarsRCo f c (RCoVar x) = RCoVar <$> f c x
traverseVarsRCo f c (RCoRefl t) = RCoRefl <$> traverseVarsTy f c t
traverseVarsRCo f c (RCoSym r) = RCoSym <$> traverseVarsRCo f c r
traverseVarsRCo f c (RCoTrans r1 r2) = RCoTrans <$> traverseVarsRCo f c r1 <*> traverseVarsRCo f c r2
traverseVarsRCo f c (RCoSub co) = RCoSub <$> traverseVarsCo f c co
traverseVarsRCo f c (RCoNew d ts) = RCoNew d <$> traverse (traverseVarsTy f c) ts
traverseVarsRCo f c (RCoArr tm mf cpi r1 r2) =
    RCoArr tm <$> traverseVarsTy f c mf <*> traverseVarsCo f c cpi <*> traverseVarsRCo f c r1 <*> traverseVarsRCo f c r2
traverseVarsRCo f c (RCoAll tm mf ka r) =
    RCoAll tm <$> traverseVarsTy f c mf <*> traverseVarsKind f c ka <*> traverseVarsRCo f (c + 1) r
traverseVarsRCo f c (RCoAllD tm cm kco r) =
    RCoAllD tm <$> traverseVarsCo f c cm <*> traverseVarsKCo f c kco <*> traverseVarsRCo f (c + 1) r
traverseVarsRCo f c (RCoReplay a b orig cur) =
    RCoReplay <$> traverseVarsTy f c a <*> traverseVarsTy f c b <*> traverseVarsExpr f c orig <*> traverseVarsExpr f c cur
traverseVarsRCo f c (RCoPackPush l r p co) =
    RCoPackPush <$> traverseVarsTy f c l <*> traverseVarsTy f c r <*> traverseVarsExpr f c p <*> traverseVarsRCo f c co
traverseVarsRCo f c (RCoExists flag r) = RCoExists flag <$> traverseVarsRCo f c r
traverseVarsRCo f c (RCoPi tm vl vr mp a r) = RCoPi tm vl vr <$> traverseVarsTy f c mp <*> traverseVarsTy f c a <*> traverseVarsRCo f (c + 1) r
traverseVarsRCo f c (RCoPiD tm vl vr cpi c1 r2) =
    RCoPiD tm vl vr <$> traverseVarsCo f c cpi <*> traverseVarsCo f c c1 <*> traverseVarsRCo f (c + 1) r2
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
traverseVarsRCo f c (RCoSizeArr co r) = RCoSizeArr <$> traverseVarsCo f c co <*> traverseVarsRCo f c r
traverseVarsRCo f c (RCoSizeArrCod r) = RCoSizeArrCod <$> traverseVarsRCo f c r
traverseVarsRCo f c (RCoSoloField r) = RCoSoloField <$> traverseVarsRCo f c r

-- | Traverse de Bruijn variables inside a representational argument with the current binder depth.
traverseVarsRArg :: (Applicative f) => (Int -> Nat -> f Nat) -> Int -> RArg -> f RArg
traverseVarsRArg f c (RANom co) = RANom <$> traverseVarsCo f c co
traverseVarsRArg f c (RARep r) = RARep <$> traverseVarsRCo f c r
traverseVarsRArg f c (RAPhant t1 t2) = RAPhant <$> traverseVarsTy f c t1 <*> traverseVarsTy f c t2
traverseVarsRArg f c (RASizeOrd ev) = RASizeOrd <$> traverseVarsSizeOrdEv f c ev
traverseVarsRArg f c (RASizeSub ev) = RASizeSub <$> traverseVarsSizeSubEv f c ev

-- | Traverse de Bruijn variables inside zero-bit size ordering evidence with the current binder depth.
traverseVarsSizeOrdEv :: (Applicative f) => (Int -> Nat -> f Nat) -> Int -> SizeOrdEv -> f SizeOrdEv
traverseVarsSizeOrdEv f c (SOrdVar x) = SOrdVar <$> f c x
traverseVarsSizeOrdEv f c (SOrdCast ev c1 c2) = SOrdCast <$> traverseVarsSizeOrdEv f c ev <*> traverseVarsCo f c c1 <*> traverseVarsCo f c c2
traverseVarsSizeOrdEv f c (SOrdReflLe s t) = SOrdReflLe s <$> traverseVarsTy f c t
traverseVarsSizeOrdEv f c (SOrdZeroLe t) = SOrdZeroLe <$> traverseVarsTy f c t
traverseVarsSizeOrdEv f c (SOrdUpLt t) = SOrdUpLt <$> traverseVarsTy f c t
traverseVarsSizeOrdEv f c (SOrdTransLe s e1 e2) = SOrdTransLe s <$> traverseVarsSizeOrdEv f c e1 <*> traverseVarsSizeOrdEv f c e2
traverseVarsSizeOrdEv f c (SOrdTransLt s e1 e2) = SOrdTransLt s <$> traverseVarsSizeOrdEv f c e1 <*> traverseVarsSizeOrdEv f c e2
traverseVarsSizeOrdEv f c (SOrdTransLtLe s e1 e2) = SOrdTransLtLe s <$> traverseVarsSizeOrdEv f c e1 <*> traverseVarsSizeOrdEv f c e2
traverseVarsSizeOrdEv f c (SOrdTransLeLt s e1 e2) = SOrdTransLeLt s <$> traverseVarsSizeOrdEv f c e1 <*> traverseVarsSizeOrdEv f c e2
traverseVarsSizeOrdEv f c (SOrdLtToLe e) = SOrdLtToLe <$> traverseVarsSizeOrdEv f c e
traverseVarsSizeOrdEv f c (SOrdUpMonoLe e) = SOrdUpMonoLe <$> traverseVarsSizeOrdEv f c e
traverseVarsSizeOrdEv f c (SOrdUpMonoLt e) = SOrdUpMonoLt <$> traverseVarsSizeOrdEv f c e
traverseVarsSizeOrdEv f c (SOrdLtUp e) = SOrdLtUp <$> traverseVarsSizeOrdEv f c e
traverseVarsSizeOrdEv f c (SOrdUpLe e) = SOrdUpLe <$> traverseVarsSizeOrdEv f c e
traverseVarsSizeOrdEv f c (SOrdMaxL t1 t2) = SOrdMaxL <$> traverseVarsTy f c t1 <*> traverseVarsTy f c t2
traverseVarsSizeOrdEv f c (SOrdMaxR t1 t2) = SOrdMaxR <$> traverseVarsTy f c t1 <*> traverseVarsTy f c t2
traverseVarsSizeOrdEv f c (SOrdMaxLubLe e1 e2) = SOrdMaxLubLe <$> traverseVarsSizeOrdEv f c e1 <*> traverseVarsSizeOrdEv f c e2
traverseVarsSizeOrdEv f c (SOrdMaxLubLt s e1 e2) = SOrdMaxLubLt s <$> traverseVarsSizeOrdEv f c e1 <*> traverseVarsSizeOrdEv f c e2
traverseVarsSizeOrdEv f c (SOrdFinInf t) = SOrdFinInf <$> traverseVarsTy f c t
traverseVarsSizeOrdEv f c (SOrdLeInf t) = SOrdLeInf <$> traverseVarsTy f c t
traverseVarsSizeOrdEv f c (SOrdExtZeroLe t) = SOrdExtZeroLe <$> traverseVarsTy f c t
traverseVarsSizeOrdEv f c (SOrdFinMonoLe e) = SOrdFinMonoLe <$> traverseVarsSizeOrdEv f c e
traverseVarsSizeOrdEv f c (SOrdFinUnpackLe e) = SOrdFinUnpackLe <$> traverseVarsSizeOrdEv f c e
traverseVarsSizeOrdEv f c (SOrdFinLt e) = SOrdFinLt <$> traverseVarsSizeOrdEv f c e
traverseVarsSizeOrdEv f c (SOrdFinUnpackLt e) = SOrdFinUnpackLt <$> traverseVarsSizeOrdEv f c e
traverseVarsSizeOrdEv f c (SOrdExtLtToLe e) = SOrdExtLtToLe <$> traverseVarsSizeOrdEv f c e
traverseVarsSizeOrdEv f c (SOrdExtUpLe e) = SOrdExtUpLe <$> traverseVarsSizeOrdEv f c e
traverseVarsSizeOrdEv f c (SOrdExtLtToUpLe e) = SOrdExtLtToUpLe <$> traverseVarsSizeOrdEv f c e
traverseVarsSizeOrdEv f c (SOrdExtMaxLubLe e1 e2) = SOrdExtMaxLubLe <$> traverseVarsSizeOrdEv f c e1 <*> traverseVarsSizeOrdEv f c e2

-- | Traverse de Bruijn variables inside zero-bit size subtyping evidence with the current binder depth.
traverseVarsSizeSubEv :: (Applicative f) => (Int -> Nat -> f Nat) -> Int -> SizeSubEv -> f SizeSubEv
traverseVarsSizeSubEv f c (SSubVar x) = SSubVar <$> f c x
traverseVarsSizeSubEv f c (SubCast ev co) = SubCast <$> traverseVarsSizeSubEv f c ev <*> traverseVarsCo f c co
traverseVarsSizeSubEv f c (SubRefl t) = SubRefl <$> traverseVarsTy f c t
traverseVarsSizeSubEv f c (SubTrans e1 e2) = SubTrans <$> traverseVarsSizeSubEv f c e1 <*> traverseVarsSizeSubEv f c e2
traverseVarsSizeSubEv f c (SubFun tm mf mp e1 e2) =
    SubFun tm <$> traverseVarsTy f c mf <*> traverseVarsTy f c mp <*> traverseVarsSizeSubEv f c e1 <*> traverseVarsSizeSubEv f c e2
traverseVarsSizeSubEv f c (SubDelay s i j fn1 fn2 ordEv subEv) =
    SubDelay s
        <$> traverseVarsTy f c i
        <*> traverseVarsTy f c j
        <*> traverseVarsTy f c fn1
        <*> traverseVarsTy f c fn2
        <*> traverseVarsSizeOrdEv f c ordEv
        <*> traverseVarsSizeSubEv f c subEv

-- | Traverse de Bruijn variables inside a directed sub-multiplicity coercion with the current binder depth.
traverseVarsSubMultCo :: (Applicative f) => (Int -> Nat -> f Nat) -> Int -> SubMultCo -> f SubMultCo
traverseVarsSubMultCo f c (SMCoRefl t) = SMCoRefl <$> traverseVarsTy f c t
traverseVarsSubMultCo f c (SMCoOne tm mf w a b) =
    SMCoOne tm <$> traverseVarsTy f c mf <*> traverseVarsTy f c w <*> traverseVarsTy f c a <*> traverseVarsTy f c b
traverseVarsSubMultCo f c (SMCoArr tm mf mp sc1 sc2) =
    SMCoArr tm <$> traverseVarsTy f c mf <*> traverseVarsTy f c mp <*> traverseVarsSubMultCo f c sc1 <*> traverseVarsSubMultCo f c sc2
traverseVarsSubMultCo f c (SMCoAll tm mf k sc) =
    SMCoAll tm <$> traverseVarsTy f c mf <*> traverseVarsKind f c k <*> traverseVarsSubMultCo f (c + 1) sc
traverseVarsSubMultCo f c (SMCoPi tm vis mp a sc) =
    SMCoPi tm vis <$> traverseVarsTy f c mp <*> traverseVarsTy f c a <*> traverseVarsSubMultCo f (c + 1) sc
traverseVarsSubMultCo f c (SMCoTrans sc1 sc2) =
    SMCoTrans <$> traverseVarsSubMultCo f c sc1 <*> traverseVarsSubMultCo f c sc2

-- | Traverse de Bruijn variables inside an expression with the current binder depth.
traverseVarsExpr :: (Applicative f) => (Int -> Nat -> f Nat) -> Int -> Expr -> f Expr
traverseVarsExpr _ _ (EMatch m) = pure (EMatch m)
traverseVarsExpr _ _ EMultOne = pure EMultOne
traverseVarsExpr _ _ EMultMany = pure EMultMany
traverseVarsExpr f c (EMultMul p q) = EMultMul <$> traverseVarsExpr f c p <*> traverseVarsExpr f c q
traverseVarsExpr _ _ ESize0 = pure ESize0
traverseVarsExpr f c (ESizeUp e) = ESizeUp <$> traverseVarsExpr f c e
traverseVarsExpr f c (ESizeMax e1 e2) = ESizeMax <$> traverseVarsExpr f c e1 <*> traverseVarsExpr f c e2
traverseVarsExpr f c (ESizeFin e) = ESizeFin <$> traverseVarsExpr f c e
traverseVarsExpr _ _ ESizeInfty = pure ESizeInfty
traverseVarsExpr f c (EVar x) = EVar <$> f c x
traverseVarsExpr f c (ELam tm mp a b) = ELam tm <$> traverseVarsTy f c mp <*> traverseVarsTy f c a <*> traverseVarsExpr f (c + 1) b
traverseVarsExpr f c (ELamR tm vis mp a b) = ELamR tm vis <$> traverseVarsTy f c mp <*> traverseVarsTy f c a <*> traverseVarsExpr f (c + 1) b
traverseVarsExpr f c (EApp fun e) = EApp <$> traverseVarsExpr f c fun <*> traverseVarsExpr f c e
traverseVarsExpr f c (ETLam tm ka b) = ETLam tm <$> traverseVarsKind f c ka <*> traverseVarsExpr f (c + 1) b
traverseVarsExpr f c (ETApp e t) = ETApp <$> traverseVarsExpr f c e <*> traverseVarsTy f c t
traverseVarsExpr f c (ECoLam t1 t2 b) =
    ECoLam <$> traverseVarsTy f c t1 <*> traverseVarsTy f c t2 <*> traverseVarsExpr f (c + 1) b
traverseVarsExpr f c (ECoLamR t1 t2 b) =
    ECoLamR <$> traverseVarsTy f c t1 <*> traverseVarsTy f c t2 <*> traverseVarsExpr f (c + 1) b
traverseVarsExpr f c (EPack ty w e) = EPack <$> traverseVarsTy f c ty <*> traverseVarsTy f c w <*> traverseVarsExpr f c e
traverseVarsExpr f c (EUnpack q t p r body) =
    EUnpack <$> traverseVarsTy f c q <*> traverseVarsTy f c t <*> traverseVarsExpr f c p <*> traverseVarsTy f c r <*> traverseVarsExpr f (c + 2) body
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
traverseVarsExpr f c (EUnpackPack q ty w e body) =
    EUnpackPack
        <$> traverseVarsTy f c q
        <*> traverseVarsTy f c ty
        <*> traverseVarsTy f c w
        <*> traverseVarsExpr f c e
        <*> traverseVarsExpr f (c + 2) body
traverseVarsExpr f c (ECoApp e co) = ECoApp <$> traverseVarsExpr f c e <*> traverseVarsCo f c co
traverseVarsExpr f c (ECoAppR e co) = ECoAppR <$> traverseVarsExpr f c e <*> traverseVarsRCo f c co
traverseVarsExpr f c (ECast e co) = ECast <$> traverseVarsExpr f c e <*> traverseVarsCo f c co
traverseVarsExpr f c (ECastR e r) = ECastR <$> traverseVarsExpr f c e <*> traverseVarsRCo f c r
traverseVarsExpr f c (ESubMult e sc) = ESubMult <$> traverseVarsExpr f c e <*> traverseVarsSubMultCo f c sc
traverseVarsExpr f c (ESizeOrdLam p b) = ESizeOrdLam <$> traverseVarsTy f c p <*> traverseVarsExpr f (c + 1) b
traverseVarsExpr f c (ESizeSubLam a b body) = ESizeSubLam <$> traverseVarsTy f c a <*> traverseVarsTy f c b <*> traverseVarsExpr f (c + 1) body
traverseVarsExpr f c (ESizeOrdApp e ev) = ESizeOrdApp <$> traverseVarsExpr f c e <*> traverseVarsSizeOrdEv f c ev
traverseVarsExpr f c (ESizeSubApp e ev) = ESizeSubApp <$> traverseVarsExpr f c e <*> traverseVarsSizeSubEv f c ev
traverseVarsExpr f c (EDelay s i fn e) = EDelay s <$> traverseVarsTy f c i <*> traverseVarsTy f c fn <*> traverseVarsExpr f c e
traverseVarsExpr f c (EForce j ev e) = EForce <$> traverseVarsTy f c j <*> traverseVarsSizeOrdEv f c ev <*> traverseVarsExpr f c e
traverseVarsExpr f c (ECoerceSize e ev) = ECoerceSize <$> traverseVarsExpr f c e <*> traverseVarsSizeSubEv f c ev
traverseVarsExpr f c (ECon d i ts ord xs kos es) =
    ECon d i
        <$> traverse (traverseVarsTy f c) ts
        <*> pure ord
        <*> traverse (traverseVarsTy f c) xs
        <*> traverse (traverseVarsRArg f c) kos
        <*> traverse (traverseVarsExpr f c) es
traverseVarsExpr f c (ECaseMatch e r m u) =
    ECaseMatch <$> traverseVarsExpr f c e <*> traverseVarsTy f c r <*> traverseVarsExpr f c m <*> traverseVarsExpr f c u
traverseVarsExpr f c (ESolo field) = ESolo <$> traverseVarsExpr f c field
traverseVarsExpr f c (ECaseSolo producer arm) =
    ECaseSolo <$> traverseVarsExpr f c producer <*> traverseVarsExpr f c arm
traverseVarsExpr f c (EIntAdd w a b) =
    EIntAdd w <$> traverseVarsExpr f c a <*> traverseVarsExpr f c b
traverseVarsExpr f c (ECaseLit e r keys alts def) =
    ECaseLit
        <$> traverseVarsExpr f c e
        <*> traverseVarsTy f c r
        <*> pure keys
        <*> traverse (traverseVarsExpr f (c + 1)) alts
        <*> traverseVarsExpr f (c + 1) def
traverseVarsExpr f c (ECase q e r alts) =
    ECase <$> traverseVarsTy f c q <*> traverseVarsExpr f c e <*> traverseVarsTy f c r <*> traverse (traverseVarsExpr f c) alts
traverseVarsExpr f c (ECaseR q i e co r alts) =
    ECaseR
        <$> traverseVarsTy f c q
        <*> traverseVarsTy f c i
        <*> traverseVarsExpr f c e
        <*> traverseVarsCo f c co
        <*> traverseVarsTy f c r
        <*> traverse (traverseVarsExpr f c) alts
traverseVarsExpr f c (ELet mp a e b) =
    ELet <$> traverseVarsTy f c mp <*> traverseVarsTy f c a <*> traverseVarsExpr f c e <*> traverseVarsExpr f (c + 1) b
traverseVarsExpr _ _ (ELit l) = pure (ELit l)
traverseVarsExpr f c (EFix a e) = EFix <$> traverseVarsTy f c a <*> traverseVarsExpr f (c + 1) e
traverseVarsExpr f c (ETy t) = ETy <$> traverseVarsTy f c t
traverseVarsExpr f c (EAbsurd r co) = EAbsurd <$> traverseVarsTy f c r <*> traverseVarsCo f c co

-- | Re-index de Bruijn variables inside a kind.
reindexKind :: (Int -> Nat -> Nat) -> Int -> Kind -> Kind
reindexKind f c = runIdentity . traverseVarsKind (\d x -> Identity (f d x)) c

-- | Re-index de Bruijn variables inside a type.
reindexTy :: (Int -> Nat -> Nat) -> Int -> Ty -> Ty
reindexTy f c = runIdentity . traverseVarsTy (\d x -> Identity (f d x)) c

-- | Re-index de Bruijn variables inside a kind coercion.
reindexKCo :: (Int -> Nat -> Nat) -> Int -> KCo -> KCo
reindexKCo f c = runIdentity . traverseVarsKCo (\d x -> Identity (f d x)) c

-- | Re-index de Bruijn variables inside a nominal coercion.
reindexCo :: (Int -> Nat -> Nat) -> Int -> Co -> Co
reindexCo f c = runIdentity . traverseVarsCo (\d x -> Identity (f d x)) c

-- | Re-index de Bruijn variables inside a representational coercion.
reindexRCo :: (Int -> Nat -> Nat) -> Int -> RCo -> RCo
reindexRCo f c = runIdentity . traverseVarsRCo (\d x -> Identity (f d x)) c

-- | Re-index de Bruijn variables inside a representational argument.
reindexRArg :: (Int -> Nat -> Nat) -> Int -> RArg -> RArg
reindexRArg f c = runIdentity . traverseVarsRArg (\d x -> Identity (f d x)) c

-- | Re-index de Bruijn variables inside a directed sub-multiplicity coercion.
reindexSubMultCo :: (Int -> Nat -> Nat) -> Int -> SubMultCo -> SubMultCo
reindexSubMultCo f c = runIdentity . traverseVarsSubMultCo (\d x -> Identity (f d x)) c

-- | Re-index de Bruijn variables inside zero-bit size ordering evidence.
reindexSizeOrdEv :: (Int -> Nat -> Nat) -> Int -> SizeOrdEv -> SizeOrdEv
reindexSizeOrdEv f c = runIdentity . traverseVarsSizeOrdEv (\d x -> Identity (f d x)) c

-- | Re-index de Bruijn variables inside zero-bit size subtyping evidence.
reindexSizeSubEv :: (Int -> Nat -> Nat) -> Int -> SizeSubEv -> SizeSubEv
reindexSizeSubEv f c = runIdentity . traverseVarsSizeSubEv (\d x -> Identity (f d x)) c

-- | Re-index de Bruijn variables inside an expression.
reindexExpr :: (Int -> Nat -> Nat) -> Int -> Expr -> Expr
reindexExpr f c = runIdentity . traverseVarsExpr (\d x -> Identity (f d x)) c
