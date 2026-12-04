{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Recover endpoint kinds from coercion evidence in the original typing context.
module DHCore.Dep.Check.EndpointKinds (FoundEntry (..), SynthKind (..), kindFromEntry, Entries, End (..), nominalEnd, repEnd, appKind) where

import Control.Monad.Chain.Dependent ((>>=?))
import DHCore.Dep.Check.Declarations (EndKinds (..), familyKinds, newtypeKinds)
import DHCore.Dep.Context (coEnds, kindOfD, rcoEnds)
import DHCore.Dep.Eq (eqKind)
import DHCore.Dep.Prim (primRep (..))
import DHCore.Dep.Sig (Found (..), lookupAt, typeRetKindDec)
import DHCore.Dep.Subst (Hit (..), SubstAt (..), kindSubst)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | An entry with its types raised into the use context.
data FoundEntry (g :: List Entry) (x :: Nat) where
    FoundEntry :: foreach (en :: Entry) -> LookupEntry g x en -> FoundEntry g x

-- | A type with its synthesized kind.
data SynthKind (sig :: Sig) (g :: List Entry) (t :: Ty) where
    SynthKind :: foreach (k :: Kind) -> HasKind sig g t k -> SynthKind sig g t

-- | Kinding of a variable supplied by its existing context entry.
kindFromEntry :: FoundEntry g x -> Maybe (SynthKind sig g (TVar x))
kindFromEntry (FoundEntry en l) = case en of
    EType k -> Just (SynthKind k (KVarT l))
    ETypeR a -> Just (SynthKind (KTy a) (KVarTR l))
    ERet a -> Just (SynthKind (KTy a) (KVarR l))
    ETerm a -> Just (SynthKind (KTy a) (KVarO l))
    ECoer _ _ -> Nothing
    ECoerR _ _ -> Nothing

-- | Select one endpoint without checking an unused intermediate type.
type End :: forall k. k -> k -> k -> Type
data End a b result where
    LeftEnd :: End a b a
    RightEnd :: End a b b

type Entries = foreach (g :: List Entry) (i :: Nat) -> Maybe (FoundEntry g i)

choose :: End a b out -> f a -> f b -> f out
choose LeftEnd l _ = l
choose RightEnd _ r = r

reverseEnd :: End a b out -> End b a out
reverseEnd LeftEnd = RightEnd
reverseEnd RightEnd = LeftEnd

lifted :: End a b out -> EndKinds sig g a b -> SynthKind sig g out
lifted end (EndKinds a b) = choose end (SynthKind KType a) (SynthKind KType b)

-- | Apply a checked function to an argument at its actual domain.
appKind :: foreach (a :: Ty) -> SynthKind sig g f -> SynthKind sig g a -> Maybe (SynthKind sig g (TApp f a))
appKind a (SynthKind (KFun _ dom cod) f) (SynthKind k x) =
    eqKind dom k >>=? \Refl ->
        typeRetKindDec cod >>=? \trk -> Just (SynthKind (substKind Zero (typeRepl a) cod) (KApp f x trk))
appKind _ _ _ = Nothing

-- | Reflexivity alone does not establish a kind. Inspect only canonical syntax.
canonical :: foreach (sig :: Sig) -> Entries -> foreach (g :: List Entry) (t :: Ty) -> Maybe (SynthKind sig g t)
canonical _ entries g (TVar x) = entries g x >>=? kindFromEntry
canonical _ _ _ TMatchability = Just (SynthKind KType KMatchability)
canonical _ _ _ (TPrim p) = Just (SynthKind (KUnboxed (primRep p)) KPrim)
canonical _ _ _ (TTm (EMatch _)) = Just (SynthKind (KTy TMatchability) (KTm TyMatch Refl))
canonical sig _ _ (TCon d) =
    lookupAt sig d >>=? \(Found decl ld) -> case Is (rigidDecl decl) of
        Is True -> Just (SynthKind (substParamsKind [] (declKind (declParams decl))) (KCon ld))
        Is False -> Nothing
canonical sig entries g (TApp f a) = canonical sig entries g f >>=? \kf -> canonical sig entries g a >>=? appKind a kf
canonical _ _ _ _ = Nothing

allKind :: HasKind sig g mf (KTy TMatchability) -> WfKind sig g k -> SynthKind sig (EType k : g) a -> Maybe (SynthKind sig g (TAll mf k a))
allKind m wk (SynthKind KType a) = Just (SynthKind KType (KAll m wk a))
allKind _ _ _ = Nothing

-- | Substitute the checked argument into an open body's kinding derivation.
instKind ::
    foreach (sig :: Sig) (g :: List Entry) (k :: Kind) (body :: Ty) (t :: Ty) ->
    HasKind sig g t k -> SynthKind sig g (TAll m k body) -> SynthKind sig g (instTy body t)
instKind sig g k body t kt (SynthKind _ (KAll _ _ hb)) =
    SynthKind
        KType
        ( kindSubst
            sig
            Zero
            (EType k : g)
            g
            (RANom (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))))
            (unreflect t)
            body
            (SZ (Is (EType k)) (HitType (Is t) kt))
            hb
        )

arrow :: HasKind sig g mf (KTy TMatchability) -> SynthKind sig g a -> SynthKind sig g b -> Maybe (SynthKind sig g (TArr mf a b))
arrow m (SynthKind KType a) (SynthKind KType b) = Just (SynthKind KType (KArr m a b))
arrow m (SynthKind KType a) (SynthKind _ KPrim) = Just (SynthKind KType (KArrPrim m a))
arrow _ _ _ = Nothing

stored :: foreach (sig :: Sig) (g :: List Entry) (t :: Ty) -> HasKind sig g t k -> SynthKind sig g t
stored sig g t h = case kindOfD sig g t h of Is k -> SynthKind k h

functionKind :: foreach (sig :: Sig) (g :: List Entry) (f :: Ty) -> SynthKind sig g (TApp f x) -> SynthKind sig g f
functionKind sig g f (SynthKind _ (KApp hf _ _)) = stored sig g f hf

argumentKind :: foreach (sig :: Sig) (g :: List Entry) (x :: Ty) -> SynthKind sig g (TApp f x) -> SynthKind sig g x
argumentKind sig g x (SynthKind _ (KApp _ hx _)) = stored sig g x hx

-- | Apply the selected constructor arguments in declaration order.
nomSpine ::
    foreach (sig :: Sig) ->
    Entries ->
    Maybe (WfSig sig) ->
    foreach (g :: List Entry) (cs :: List Co) ->
    CoArgs sig g cs as bs ->
    foreach (f :: Ty) -> SynthKind sig g f -> End as bs ts -> Maybe (SynthKind sig g (applyTyArgs f ts))
nomSpine _ _ _ _ [] CoArgsNil _ kf LeftEnd = Just kf
nomSpine _ _ _ _ [] CoArgsNil _ kf RightEnd = Just kf
nomSpine sig entries ws g (c : cs) (CoArgsCons h rest) f kf LeftEnd = case coEnds sig g c h of
    Is2 a _ -> nominalEnd sig entries ws g c h LeftEnd >>=? appKind a kf >>=? \k -> nomSpine sig entries ws g cs rest (TApp f a) k LeftEnd
nomSpine sig entries ws g (c : cs) (CoArgsCons h rest) f kf RightEnd = case coEnds sig g c h of
    Is2 _ b -> nominalEnd sig entries ws g c h RightEnd >>=? appKind b kf >>=? \k -> nomSpine sig entries ws g cs rest (TApp f b) k RightEnd

-- | Apply the selected constructor arguments in declaration order.
repSpine ::
    foreach (sig :: Sig) ->
    Entries ->
    Maybe (WfSig sig) ->
    foreach (g :: List Entry) (cs :: List RArg) ->
    RCoArgs sig g cs rs as bs ->
    foreach (f :: Ty) -> SynthKind sig g f -> End as bs ts -> Maybe (SynthKind sig g (applyTyArgs f ts))
repSpine _ _ _ _ [] RCoArgsNil _ kf LeftEnd = Just kf
repSpine _ _ _ _ [] RCoArgsNil _ kf RightEnd = Just kf
repSpine sig entries ws g (RANom c : cs) (RCoArgsNom h rest) f kf LeftEnd = case coEnds sig g c h of
    Is2 a _ -> nominalEnd sig entries ws g c h LeftEnd >>=? appKind a kf >>=? \k -> repSpine sig entries ws g cs rest (TApp f a) k LeftEnd
repSpine sig entries ws g (RANom c : cs) (RCoArgsNom h rest) f kf RightEnd = case coEnds sig g c h of
    Is2 _ b -> nominalEnd sig entries ws g c h RightEnd >>=? appKind b kf >>=? \k -> repSpine sig entries ws g cs rest (TApp f b) k RightEnd
repSpine sig entries ws g (RARep c : cs) (RCoArgsRep h rest) f kf LeftEnd = case rcoEnds sig g c h of
    Is2 a _ -> repEnd sig entries ws g c h LeftEnd >>=? appKind a kf >>=? \k -> repSpine sig entries ws g cs rest (TApp f a) k LeftEnd
repSpine sig entries ws g (RARep c : cs) (RCoArgsRep h rest) f kf RightEnd = case rcoEnds sig g c h of
    Is2 _ b -> repEnd sig entries ws g c h RightEnd >>=? appKind b kf >>=? \k -> repSpine sig entries ws g cs rest (TApp f b) k RightEnd
repSpine sig entries ws g (RAPhant a _ : cs) (RCoArgsPhant rest) f kf LeftEnd = canonical sig entries g a >>=? appKind a kf >>=? \k -> repSpine sig entries ws g cs rest (TApp f a) k LeftEnd
repSpine sig entries ws g (RAPhant _ b : cs) (RCoArgsPhant rest) f kf RightEnd = canonical sig entries g b >>=? appKind b kf >>=? \k -> repSpine sig entries ws g cs rest (TApp f b) k RightEnd

-- | Recover a nominal endpoint kind from its demanded premises.
nominalEnd :: foreach (sig :: Sig) -> Entries -> Maybe (WfSig sig) -> foreach (g :: List Entry) (co :: Co) -> CoHas sig g co t u -> End t u out -> Maybe (SynthKind sig g out)
nominalEnd sig entries ws g (CoCon d cs) (CCon ds) LeftEnd = canonical sig entries g (TCon d) >>=? \kf -> nomSpine sig entries ws g cs ds (TCon d) kf LeftEnd
nominalEnd sig entries ws g (CoCon d cs) (CCon ds) RightEnd = canonical sig entries g (TCon d) >>=? \kf -> nomSpine sig entries ws g cs ds (TCon d) kf RightEnd
nominalEnd sig entries _ g (CoRefl t) CRefl end = canonical sig entries g t >>=? \k -> Just (choose end k k)
nominalEnd sig entries ws g (CoSym c) (CSym d) end = nominalEnd sig entries ws g c d (reverseEnd end)
nominalEnd sig entries ws g (CoTrans a _) (CTrans da _) LeftEnd = nominalEnd sig entries ws g a da LeftEnd
nominalEnd sig entries ws g (CoTrans _ b) (CTrans _ db) RightEnd = nominalEnd sig entries ws g b db RightEnd
nominalEnd sig _ (Just ws) g (CoFamily f _ ts _) (CFamily ld li ka _) end = lifted end <$> familyKinds sig g f ts ws ld li ka
nominalEnd _ _ _ _ (CoFamilyCong _ _) (CFamilyCong ld _ a b) end = Just (lifted end (EndKinds (KFamily ld a) (KFamily ld b)))
nominalEnd sig entries ws g (CoAppL c) (CAppL _ _ d) LeftEnd = case coEnds sig g c d of
    Is2 (TApp z _) _ -> functionKind sig g z <$> nominalEnd sig entries ws g c d LeftEnd
nominalEnd sig entries ws g (CoAppL c) (CAppL _ _ d) RightEnd = case coEnds sig g c d of
    Is2 _ (TApp z _) -> functionKind sig g z <$> nominalEnd sig entries ws g c d RightEnd
nominalEnd sig entries ws g (CoAppR c) (CAppR _ _ d) LeftEnd = case coEnds sig g c d of
    Is2 (TApp _ z) _ -> argumentKind sig g z <$> nominalEnd sig entries ws g c d LeftEnd
nominalEnd sig entries ws g (CoAppR c) (CAppR _ _ d) RightEnd = case coEnds sig g c d of
    Is2 _ (TApp _ z) -> argumentKind sig g z <$> nominalEnd sig entries ws g c d RightEnd
nominalEnd sig _ _ g c@(CoApp _ _) d@(CApp _ _ l _) LeftEnd = case coEnds sig g c d of Is2 t _ -> Just (stored sig g t l)
nominalEnd sig entries ws g (CoArr _ a b) (CArr m da db) LeftEnd = nominalEnd sig entries ws g a da LeftEnd >>=? \ka -> nominalEnd sig entries ws g b db LeftEnd >>=? arrow m ka
nominalEnd sig entries ws g (CoAll _ k c) (CAll m wk d) LeftEnd = nominalEnd sig entries ws (EType k : g) c d LeftEnd >>=? allKind m wk
nominalEnd sig entries ws g (CoInst c t) (CInst d kt) LeftEnd = case coEnds sig g c d of
    Is2 (TAll _ k body) _ -> instKind sig g k body t kt <$> nominalEnd sig entries ws g c d LeftEnd
nominalEnd sig _ _ g c@(CoApp _ _) d@(CApp _ _ _ r) RightEnd = case coEnds sig g c d of Is2 _ t -> Just (stored sig g t r)
nominalEnd sig entries ws g (CoArr _ a b) (CArr m da db) RightEnd = nominalEnd sig entries ws g a da RightEnd >>=? \ka -> nominalEnd sig entries ws g b db RightEnd >>=? arrow m ka
nominalEnd sig entries ws g (CoAll _ k c) (CAll m wk d) RightEnd = nominalEnd sig entries ws (EType k : g) c d RightEnd >>=? allKind m wk
nominalEnd sig entries ws g (CoInst c t) (CInst d kt) RightEnd = case coEnds sig g c d of
    Is2 _ (TAll _ k body) -> instKind sig g k body t kt <$> nominalEnd sig entries ws g c d RightEnd
nominalEnd _ _ _ _ (CoExists _ _) (CExists _ (KAll _ wk a) (KAll _ wj b)) end = Just (lifted end (EndKinds (KExists wk a) (KExists wj b)))
nominalEnd _ _ _ _ _ _ _ = Nothing

-- | Recover a representational endpoint kind from its demanded premises.
repEnd :: foreach (sig :: Sig) -> Entries -> Maybe (WfSig sig) -> foreach (g :: List Entry) (co :: RCo) -> RCoHas sig g co t u -> End t u out -> Maybe (SynthKind sig g out)
repEnd sig entries ws g (RCoCon d cs) (RCCon _ _ ds) LeftEnd = canonical sig entries g (TCon d) >>=? \kf -> repSpine sig entries ws g cs ds (TCon d) kf LeftEnd
repEnd sig entries ws g (RCoCon d cs) (RCCon _ _ ds) RightEnd = canonical sig entries g (TCon d) >>=? \kf -> repSpine sig entries ws g cs ds (TCon d) kf RightEnd
repEnd sig entries _ g (RCoRefl t) RCRefl end = canonical sig entries g t >>=? \k -> Just (choose end k k)
repEnd sig entries ws g (RCoSym c) (RCSym d) end = repEnd sig entries ws g c d (reverseEnd end)
repEnd sig entries ws g (RCoTrans a _) (RCTrans da _) LeftEnd = repEnd sig entries ws g a da LeftEnd
repEnd sig entries ws g (RCoTrans _ b) (RCTrans _ db) RightEnd = repEnd sig entries ws g b db RightEnd
repEnd sig entries ws g (RCoSub c) (RCSub d) end = nominalEnd sig entries ws g c d end
repEnd sig _ (Just ws) g (RCoNew d ts) (RCNew ld ka) end = lifted end <$> newtypeKinds sig g d ts ws ld ka
repEnd sig _ _ g c@(RCoApp _ _) d@(RCApp _ _ l _) LeftEnd = case rcoEnds sig g c d of Is2 t _ -> Just (stored sig g t l)
repEnd sig entries ws g (RCoArr _ a b) (RCArr m da db) LeftEnd = repEnd sig entries ws g a da LeftEnd >>=? \ka -> repEnd sig entries ws g b db LeftEnd >>=? arrow m ka
repEnd sig entries ws g (RCoAll _ k c) (RCAll m wk d) LeftEnd = repEnd sig entries ws (EType k : g) c d LeftEnd >>=? allKind m wk
repEnd sig entries ws g (RCoInst c t) (RCInst d kt) LeftEnd = case rcoEnds sig g c d of
    Is2 (TAll _ k body) _ -> instKind sig g k body t kt <$> repEnd sig entries ws g c d LeftEnd
repEnd sig _ _ g c@(RCoApp _ _) d@(RCApp _ _ _ r) RightEnd = case rcoEnds sig g c d of Is2 _ t -> Just (stored sig g t r)
repEnd sig entries ws g (RCoArr _ a b) (RCArr m da db) RightEnd = repEnd sig entries ws g a da RightEnd >>=? \ka -> repEnd sig entries ws g b db RightEnd >>=? arrow m ka
repEnd sig entries ws g (RCoAll _ k c) (RCAll m wk d) RightEnd = repEnd sig entries ws (EType k : g) c d RightEnd >>=? allKind m wk
repEnd sig entries ws g (RCoInst c t) (RCInst d kt) RightEnd = case rcoEnds sig g c d of
    Is2 _ (TAll _ k body) -> instKind sig g k body t kt <$> repEnd sig entries ws g c d RightEnd
repEnd _ _ _ _ (RCoExists _ _) (RCExists _ (KAll _ wk a) (KAll _ wj b)) end = Just (lifted end (EndKinds (KExists wk a) (KExists wj b)))
repEnd _ _ _ _ _ _ _ = Nothing
