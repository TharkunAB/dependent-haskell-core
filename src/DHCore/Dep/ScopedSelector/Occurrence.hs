{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Recover a typed source occurrence from its runtime demand path.
module DHCore.Dep.ScopedSelector.Occurrence (Binding (..), Active (..), Edge (..), Field (..), active, erasedPath) where

import DHCore.Dep.EraseThm.Step (RTerm (RLit), eraseTerm (..), eraseTerms (..))
import DHCore.Dep.Prim (Signed)
import DHCore.Dep.ScopedSelector.Demand (InField (..), Path (..))
import DHCore.Dep.Sig (AlgDecl (..), LookupAlg (..), slotOrder (..))
import DHCore.Dep.StrictFields
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (..))
import GHC.List (List)

-- | A term occurrence can reference an ordinary, retained, or relevant type entry.
data Binding (g :: List Entry) (i :: Nat) (a :: Ty) where
    Term :: LookupEntry g i (ETerm a) -> Binding g i a
    Retained :: LookupEntry g i (ERet a) -> Binding g i a
    RelevantType :: LookupEntry g i (ETypeR a) -> Binding g i a

-- | The field selected by the runtime. Earlier primitive fields erase to literals.
data Field sig g (ord :: List SlotTag) (es :: List Expr) (e :: Expr) where
    Selected :: Field sig g (TagPrim : ord) (e : es) e
    AfterLiteral :: Is x -> HasType sig g x (TPrim p) -> eraseTerm x :~: RLit l -> Field sig g ord es e -> Field sig g (TagPrim : ord) (x : es) e
    AfterLazy :: LazySlot t -> Field sig g ord es e -> Field sig g (t : ord) (x : es) e
    AfterErased :: ErasedSlot t -> Field sig g ord es e -> Field sig g (t : ord) es e

-- | A source child inspected by runtime erasure. No edge enters a binder.
data Edge sig g (parent :: Expr) (child :: Expr) where
    Function :: Edge sig g (EApp f x) f
    TypeFunction :: Edge sig g (ETApp f t) f
    CoFunction :: Edge sig g (ECoApp f k) f
    RepCoFunction :: Edge sig g (ECoAppR f k) f
    SizeOrdFunction :: Edge sig g (ESizeOrdApp f ev) f
    SizeSubFunction :: Edge sig g (ESizeSubApp f sc) f
    ForceScrut :: Edge sig g (EForce j ev d) d
    NomCast :: Edge sig g (ECast e k) e
    RepCast :: Edge sig g (ECastR e k) e
    SubMultCast :: Edge sig g (ESubMult e sc) e
    SizeSubCast :: Edge sig g (ECoerceSize e sc) e
    Payload :: Edge sig g (EPack ty w e) e
    PrivateCursor :: Edge sig g (EPrivateField ty orig cur) cur
    ObservedCursor :: Edge sig g (EObservedField ty cur end) cur
    ObservedScrut :: Edge sig g (EObservedCase ty orig cur r as) cur
    NestedScrut :: Edge sig g (EUnpackNested ty cur r as) cur
    PackageScrut :: Edge sig g (EUnpackCase ty cur r as) cur
    MatchScrut :: Edge sig g (ECaseMatch e r a b) e
    SoloScrut :: Edge sig g (ECaseSolo e arm) e
    IntAddLeft :: Edge sig g (EIntAdd w a b) a
    IntAddRight :: Is (n :: Signed) -> eraseTerm a :~: RLit (LInt n) -> Edge sig g (EIntAdd w a b) b
    LiteralScrut :: Edge sig g (ECaseLit e r ks as d) e
    CaseScrut :: Edge sig g (ECase q e r as) e
    RetainedScrut :: Edge sig g (ECaseR q t e k r as) e
    PrimitiveField :: Field sig g ord es e -> Edge sig g (ECon d j ts ord xs ks es) e

-- | A typed path from the whole term to its original variable in the same context.
data Active sig g (e :: Expr) (a :: Ty) (i :: Nat) where
    At :: Binding g i a -> Active sig g (EVar i) a i
    Through :: HasType sig g e a -> Edge sig g e sub -> Active sig g sub t i -> Active sig g e a i

fieldPath :: Field sig g ord es e -> Path (eraseTerm e) i -> InField ord (eraseTerms es) i
fieldPath Selected = StrictHere
fieldPath (AfterLiteral _ _ Refl f) = PastLiteral . fieldPath f
fieldPath (AfterLazy tag f) = PastLazy tag . fieldPath f
fieldPath (AfterErased tag f) = PastErased tag . fieldPath f

edgePath :: Edge sig g e sub -> Path (eraseTerm sub) i -> Path (eraseTerm e) i
edgePath Function = InApp
edgePath TypeFunction = InUnbox
edgePath CoFunction = InCoApp
edgePath RepCoFunction = InCoApp
edgePath SizeOrdFunction = InCoApp
edgePath SizeSubFunction = InCoApp
edgePath ForceScrut = InCoApp . InUnbox . InUnbox
edgePath NomCast = id
edgePath RepCast = id
edgePath SubMultCast = id
edgePath SizeSubCast = id
edgePath Payload = id
edgePath PrivateCursor = id
edgePath ObservedCursor = id
edgePath ObservedScrut = InCase
edgePath NestedScrut = InCase
edgePath PackageScrut = InCase
edgePath MatchScrut = InCase
edgePath SoloScrut = InApp
edgePath IntAddLeft = InIntAddLeft
edgePath (IntAddRight _ Refl) = InIntAddRight
edgePath LiteralScrut = InCaseLit
edgePath CaseScrut = InCase
edgePath RetainedScrut = InCaseR
edgePath (PrimitiveField f) = InConstructor . fieldPath f

-- | Project the typed occurrence back to a demand path at the same de Bruijn index.
erasedPath :: Active sig g e a i -> Path (eraseTerm e) i
erasedPath (At _) = Variable
erasedPath (Through _ edge sub) = edgePath edge (erasedPath sub)

-- | The selected strict slot provides the type of the original child.
data SelectedField sig g ord es i where
    Found :: Field sig g ord es e -> Active sig g e (TPrim p) i -> SelectedField sig g ord es i

pastE :: ErasedSlot t -> InField (t : ord) es i -> InField ord es i
pastE _ (PastErased _ d) = d
pastE e (PastLazy l _) = disjointFields e l
pastE e (PastLiteral _) = case e of {}
pastE e (StrictHere _) = case e of {}

pastL :: LazySlot t -> InField (t : ord) (x : es) i -> InField ord es i
pastL _ (PastLazy _ p) = p
pastL l (PastErased e _) = disjointFields e l
pastL l (PastLiteral _) = case l of {}
pastL l (StrictHere _) = case l of {}

skipE :: ErasedSlot t -> SelectedField sig g ord es i -> SelectedField sig g (t : ord) es i
skipE t (Found f a) = Found (AfterErased t f) a

skipL :: LazySlot t -> SelectedField sig g ord es i -> SelectedField sig g (t : ord) (x : es) i
skipL t (Found f a) = Found (AfterLazy t f) a

selectedField :: foreach (sig :: Sig) (slots :: List Slot) (es :: List Expr) -> SlotsOk sig g slots xs ks es env -> InField (slotOrder slots) (eraseTerms es) i -> SelectedField sig g (slotOrder slots) es i
selectedField _ [] _ SlotsNil path = case path of {}
selectedField sig (SEx k : slots) es (SlotsEx _ rest) path = case k of
    KType -> skipE EraseTy (selectedField sig slots es rest (pastE EraseTy path))
    KUnboxed _ -> skipE EraseTy (selectedField sig slots es rest (pastE EraseTy path))
    KTy _ -> skipE EraseTyK (selectedField sig slots es rest (pastE EraseTyK path))
    KFun _ _ _ -> skipE EraseTyArr (selectedField sig slots es rest (pastE EraseTyArr path))
    KCoFun _ _ _ -> skipE EraseTyArr (selectedField sig slots es rest (pastE EraseTyArr path))
selectedField sig (SEq _ : slots) es (SlotsEq _ rest) path = skipE EraseCo (selectedField sig slots es rest (pastE EraseCo path))
selectedField sig (SEqR _ : slots) es (SlotsEqR _ rest) path = skipE EraseCo (selectedField sig slots es rest (pastE EraseCo path))
selectedField sig (SSizeOrd _ _ _ _ : slots) es (SlotsSizeOrd _ rest) path = skipE EraseCo (selectedField sig slots es rest (pastE EraseCo path))
selectedField sig (SField _ _ : slots) (_ : es) (SlotsField _ rest) path = skipL LazyTm (selectedField sig slots es rest (pastL LazyTm path))
selectedField sig (SPrimField _ : slots) (e : es) (SlotsPrim d rest) path = case path of
    StrictHere p -> Found Selected (active sig e d p)
    PastLiteral q -> case selectedField sig slots es rest q of
        Found field a -> Found (AfterLiteral (Is e) d Refl field) a
    PastLazy l _ -> case l of {}
    PastErased t _ -> case t of {}

-- | Recover the precise source path, including any transparent wrappers of the demanded child.
active :: foreach (sig :: Sig) (e :: Expr) -> HasType sig g e a -> Path (eraseTerm e) i -> Active sig g e a i
active _ (EVar _) (TyVar l) Variable = At (Term l)
active _ (EVar _) (TyVarR l) Variable = At (Retained l)
active _ (EVar _) (TyVarTR l) Variable = At (RelevantType l)
active _ (EMatch _) TyMatch (InConstructor p) = case p of {}
active _ EMultOne TyMultOne (InConstructor p) = case p of {}
active _ EMultMany TyMultMany (InConstructor p) = case p of {}
active _ (EMultMul _ _) TyMultMul{} (InConstructor p) = case pastL LazyTm (pastL LazyTm p) of {}
active _ ESize0 TySize0 (InConstructor p) = case p of {}
active _ (ESizeUp _) TySizeUp{} (InConstructor p) = case pastL LazyTm p of {}
active _ (ESizeMax _ _) TySizeMax{} (InConstructor p) = case pastL LazyTm (pastL LazyTm p) of {}
active _ (ESizeFin _) TySizeFin{} (InConstructor p) = case pastL LazyTm p of {}
active _ ESizeInfty TySizeInfty (InConstructor p) = case p of {}
active _ (ESizeOrdLam _ _) _ p = case p of {}
active _ (ESizeSubLam _ _ _) _ p = case p of {}
active _ (EDelay _ _ _ _) _ p = case p of {}
active sig (ESizeOrdApp f _) d@(TySizeOrdApp df _) (InCoApp p) = Through d SizeOrdFunction (active sig f df p)
active sig (ESizeSubApp f _) d@(TySizeSubApp df _) (InCoApp p) = Through d SizeSubFunction (active sig f df p)
active sig (EForce _ _ e) d@(TyForce de _ _) (InCoApp (InUnbox (InUnbox p))) = Through d ForceScrut (active sig e de p)
active sig (ECoerceSize e _) d@(TyCoerceSize de _) p = Through d SizeSubCast (active sig e de p)
active _ (ELit _) _ p = case p of {}
active _ (ESolo _) _ p = case p of {}
active _ (ELam _ _ _ _) _ p = case p of {}
active _ (ELamR _ _ _ _ _) _ p = case p of {}
active _ (ETLam _ _ _) _ p = case p of {}
active _ (ECoLam _ _ _) _ p = case p of {}
active _ (ECoLamR _ _ _) _ p = case p of {}
active _ (EUnpack _ _ _ _ _) _ p = case p of {}
active _ (EUnpackPack _ _ _ _ _) _ p = case p of {}
active _ (ELet _ _ _ _) _ p = case p of {}
active _ (EFix _ _) _ p = case p of {}
active _ (ETy _) _ p = case p of {}
active _ (EAbsurd _ _) _ p = case p of {}
active sig (EApp f _) d@(TyApp df _) (InApp p) = Through d Function (active sig f df p)
active sig (EApp f _) d@(TyAppR df _) (InApp p) = Through d Function (active sig f df p)
active sig (ETApp f _) d@(TyTApp df _) (InUnbox p) = Through d TypeFunction (active sig f df p)
active sig (ECoApp f _) d@(TyCoApp df _) (InCoApp p) = Through d CoFunction (active sig f df p)
active sig (ECoAppR f _) d@(TyCoAppR df _) (InCoApp p) = Through d RepCoFunction (active sig f df p)
active sig (ECast e _) d@(TyCast df _ _) p = Through d NomCast (active sig e df p)
active sig (ECast e _) d@(TyCastPrim df _) p = Through d NomCast (active sig e df p)
active sig (ECast e _) d@(TyCastSolo df _ _) p = Through d NomCast (active sig e df p)
active sig (ECastR e _) d@(TyCastR df _ _) p = Through d RepCast (active sig e df p)
active sig (ECastR e _) d@(TyCastRPrim df _) p = Through d RepCast (active sig e df p)
active sig (ECastR e _) d@(TyCastRSolo df _ _) p = Through d RepCast (active sig e df p)
active sig (ESubMult e _) d@(TySubMult df _) p = Through d SubMultCast (active sig e df p)
active sig (EPack _ _ e) d@(TyPack _ _ df) p = Through d Payload (active sig e df p)
active sig (EPrivateField _ _ cur) d@(TyPrivateField _ _ _ df _) p = Through d PrivateCursor (active sig cur df p)
active sig (EObservedField _ cur _) d@(TyObservedField _ df _ _) p = Through d ObservedCursor (active sig cur df p)
active sig (EObservedCase _ _ cur _ _) d@(TyObservedCase _ _ _ _ df _ _ _ _ _) (InCase p) = Through d ObservedScrut (active sig cur df p)
active sig (EUnpackNested _ cur _ _) d@(TyUnpackNested _ _ _ df _ _ _ _) (InCase p) = Through d NestedScrut (active sig cur df p)
active sig (EUnpackCase _ cur _ _) d@(TyUnpackCase _ _ _ df _ _ _ _) (InCase p) = Through d PackageScrut (active sig cur df p)
active sig (ECaseMatch e _ _ _) d@(TyCaseMatch df _ _ _) (InCase p) = Through d MatchScrut (active sig e df p)
active sig (ECaseSolo e _) d@(TyCaseSolo _ df _ _) (InApp p) = Through d SoloScrut (active sig e df p)
active sig (EIntAdd _ a _) d@(TyIntAdd da _) (InIntAddLeft p) = Through d IntAddLeft (active sig a da p)
active sig (EIntAdd _ a b) d@(TyIntAdd _ db) (InIntAddRight p) = case eraseTerm a of
    RLit (LInt n) -> Through d (IntAddRight (Is n) Refl) (active sig b db p)
active sig (ECaseLit e _ _ _ _) d@(TyCaseLit df _ _ _ _) (InCaseLit p) = Through d LiteralScrut (active sig e df p)
active sig (ECase _ e _ _) d@(TyCase _ df _ _ _ _) (InCase p) = Through d CaseScrut (active sig e df p)
active sig (ECaseR _ _ e _ _ _) d@(TyCaseR _ df _ _ _ _ _ _) (InCaseR p) = Through d RetainedScrut (active sig e df p)
active sig (ECon _ _ _ _ _ _ es) d@(TyCon (LookupAlg ld alg) lc _ ok) (InConstructor p) = case alg of
    AlgInd -> case lookupVal sig ld of
        Is (MkDecl _ cs) -> case lookupVal cs lc of
            Is (MkCon slots) -> case selectedField sig slots es ok p of
                Found f a -> Through d (PrimitiveField f) a
    AlgCo -> case lookupVal sig ld of
        Is (MkCoDecl _ cs) -> case lookupVal cs lc of
            Is (MkCon slots) -> case selectedField sig slots es ok p of
                Found f a -> Through d (PrimitiveField f) a
