{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Reuse kinding evidence established in an earlier declaration-validation round.
module DHCore.Dep.Check.KnownSchemes (KnownScheme (..), Generic (..), lookupScheme, Candidate (..), candidates, Use, usePermit, projectedUse, Uses (..), nominalUses, reprUses, resolveUse, findScheme) where

import Control.Monad.Chain.Dependent ((>>=?))
import DHCore.Dep.Check.DeclarationOrder (Permit, familyPermit, representationPermit)
import DHCore.Dep.Check.Declarations (instantiateKind)
import DHCore.Dep.Check.EndpointKinds (End (..), SynthKind (..), arrCodomain, funDomain, funMultKind, indexDomain)
import DHCore.Dep.Context (coEnds, rcoEnds)
import DHCore.Dep.Eq (eqKind, eqTy)
import DHCore.Dep.Family.Equation (FamilyRule (..))
import DHCore.Dep.Retained (FunView (..))
import DHCore.Dep.Sig (lookupVal)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | The generic result kind and the well-formed telescope used to instantiate it.
data KnownScheme sig where
    KnownScheme :: foreach (binds :: List Kind) (rhs :: Ty) -> WfKinds sig [] binds -> HasKind sig (paramCtx binds) rhs KType -> KnownScheme sig

-- | A source equation result or representation and its telescope.
data Candidate = Candidate (List Kind) Ty

-- | Constructor declarations have no unfolding. Equations and newtypes each have a result.
candidates :: Sig -> List Candidate
candidates [] = []
candidates (MkDecl _ _ : sig) = candidates sig
candidates (MkCoDecl _ _ : sig) = candidates sig
candidates (MkNewDecl ks t : sig) = Candidate ks t : candidates sig
candidates (MkFamilyDecl _ _ rules : sig) = candidatesIn rules (candidates sig)

candidatesIn :: List FamilyRule -> List Candidate -> List Candidate
candidatesIn [] rest = rest
candidatesIn (MkFamilyRule binds _ rhs : rs) rest = Candidate binds rhs : candidatesIn rs rest

-- | A direct unfolding at authenticated arguments.
data Use sig g t where
    Use :: Permit -> Is binds -> Is ts -> Is rhs -> KArgs sig g ts binds [] -> Use sig g (substParams (revTys ts) rhs)
    ProjectUse :: Use sig g t -> (SynthKind sig g t -> SynthKind sig g u) -> Use sig g u

-- | A projection can have a canonical kind even when the whole representation depends on it.
projectedUse :: Use sig g t -> Bool
projectedUse (ProjectUse _ _) = True
projectedUse (Use _ _ _ _ _) = False

-- | The permission belongs to the exact authenticated axiom use.
usePermit :: Use sig g t -> Permit
usePermit (Use p _ _ _ _) = p
usePermit (ProjectUse use _) = usePermit use

-- | The left and right endpoint can have independent declaration origins.
data Uses sig g a b = Uses (Maybe (Use sig g a)) (Maybe (Use sig g b))

-- | Follow the selected nominal equation through symmetry and transitivity.
nominalUses :: foreach (sig :: Sig) (g :: List Entry) (co :: Co) -> CoHas sig g co a b -> Uses sig g a b
nominalUses sig g (CoFamily f i ts actual) (CFamily lf li ka _) = case lookupVal sig lf of
    Is (MkFamilyDecl _ _ rules) -> case lookupVal rules li of
        Is (MkFamilyRule binds _ rhs) -> Uses Nothing (Just (Use (familyPermit f i actual) (Is binds) (Is ts) (Is rhs) ka))
nominalUses sig g (CoSym co) (CSym d) = case nominalUses sig g co d of Uses a b -> Uses b a
nominalUses sig g (CoTrans c d) (CTrans dc dd) = case nominalUses sig g c dc of Uses a _ -> case nominalUses sig g d dd of Uses _ b -> Uses a b
nominalUses sig g projection@(CoNth i co) d@(CNthCon h _ _ _ _) =
    selectedUses sig g i co h (coEnds sig g projection d)
nominalUses sig g projection@(CoNth i co) d@(CNthPro h _ _) =
    selectedUses sig g i co h (coEnds sig g projection d)
nominalUses sig g projection@(CoAppR co@(CoCon _ (_ : cs))) d@(CAppR _ _ h@(CCon _ _ _)) =
    selectedUses sig g (argumentCount cs) co h (coEnds sig g projection d)
nominalUses sig g (CoAppR (CoApp _ child)) (CAppR _ _ (CApp _ h _ _)) = nominalUses sig g child h
nominalUses sig g (CoAppL (CoApp child _)) (CAppL _ _ (CApp h _ _ _)) = nominalUses sig g child h
nominalUses sig g (CoSelMult c) (CSelMult v1 v2 h) = mapUses (funMultKind v1) (funMultKind v2) (nominalUses sig g c h)
nominalUses sig g (CoSelMultR c) (CSelMultR v1 v2 h) = mapUses (funMultKind v1) (funMultKind v2) (reprUses sig g c h)
nominalUses sig g (CoDom c) (CDom v1 v2 h) = mapUses (funDomain v1) (funDomain v2) (nominalUses sig g c h)
nominalUses sig g (CoPiDom c) (CPiDom h) = mapUses (funDomain RetainedFun) (funDomain RetainedFun) (nominalUses sig g c h)
nominalUses sig g (CoCod c) (CCod h) = case coEnds sig g c h of
    Is2 (TArr _ _ _ _ a) (TArr _ _ _ _ b) -> mapUses (arrCodomain a) (arrCodomain b) (nominalUses sig g c h)
nominalUses sig g (CoKindDom (KCoAllDom c)) (CKindDom (KCAllDom h)) = case rcoEnds sig g c h of
    Is2 (TAll _ _ (KTy a) _) (TAll _ _ (KTy b) _) -> mapUses (indexDomain a) (indexDomain b) (reprUses sig g c h)
nominalUses sig g (CoKindDom (KCoTy c)) (CKindDom (KCTy _ _ h)) = nominalUses sig g c h
nominalUses _ _ _ _ = Uses Nothing Nothing

-- | Follow a representation or an embedded nominal equation.
reprUses :: foreach (sig :: Sig) (g :: List Entry) (co :: RCo) -> RCoHas sig g co a b -> Uses sig g a b
reprUses sig g (RCoNew n ts) (RCNew l ka) = case lookupVal sig l of
    Is (MkNewDecl binds rhs) -> Uses Nothing (Just (Use (representationPermit n ts) (Is binds) (Is ts) (Is rhs) ka))
reprUses sig g (RCoSub co) (RCSub d) = nominalUses sig g co d
reprUses sig g (RCoSym co) (RCSym d) = case reprUses sig g co d of Uses a b -> Uses b a
reprUses sig g (RCoTrans c d) (RCTrans dc dd) = case reprUses sig g c dc of Uses a _ -> case reprUses sig g d dd of Uses _ b -> Uses a b
reprUses sig g (RCoDom c) (RCDom h) = mapUses (funDomain OrdinaryFun) (funDomain OrdinaryFun) (reprUses sig g c h)
reprUses sig g (RCoPiDom c) (RCPiDom h) = mapUses (funDomain RetainedFun) (funDomain RetainedFun) (reprUses sig g c h)
reprUses sig g (RCoFunDom c) (RCFunDom v1 v2 h) = mapUses (funDomain v1) (funDomain v2) (reprUses sig g c h)
reprUses sig g (RCoCod c) (RCCod h) = case rcoEnds sig g c h of
    Is2 (TArr _ _ _ _ a) (TArr _ _ _ _ b) -> mapUses (arrCodomain a) (arrCodomain b) (reprUses sig g c h)
reprUses _ _ _ _ = Uses Nothing Nothing

-- | Transport each recovered whole-type proof through the actual typed selector.
mapUses :: (SynthKind sig g a -> SynthKind sig g x) -> (SynthKind sig g b -> SynthKind sig g y) -> Uses sig g a b -> Uses sig g x y
mapUses l r (Uses a b) = Uses ((\u -> ProjectUse u l) <$> a) ((\u -> ProjectUse u r) <$> b)

-- | The final argument of a nonempty constructor application follows this many arguments.
argumentCount :: List Co -> Nat
argumentCount [] = Zero
argumentCount (_ : xs) = Succ (argumentCount xs)

-- | Recover the actual requested child at each end, including its original orientation.
selectedUses :: foreach (sig :: Sig) (g :: List Entry) (i :: Nat) (co :: Co) -> CoHas sig g co a b -> Is2 x y -> Uses sig g x y
selectedUses sig g i co d (Is2 x y) =
    Uses
        (selectedUse sig g i co x d LeftEnd)
        (selectedUse sig g i co y d RightEnd)

-- | Follow the chosen end through symmetry and transitivity before projecting its argument.
selectedUse :: foreach (sig :: Sig) (g :: List Entry) (i :: Nat) (co :: Co) (t :: Ty) -> CoHas sig g co a b -> End a b whole -> Maybe (Use sig g t)
selectedUse sig g i (CoSym c) t (CSym h) LeftEnd = selectedUse sig g i c t h RightEnd
selectedUse sig g i (CoSym c) t (CSym h) RightEnd = selectedUse sig g i c t h LeftEnd
selectedUse sig g i (CoTrans c _) t (CTrans h _) LeftEnd = selectedUse sig g i c t h LeftEnd
selectedUse sig g i (CoTrans _ c) t (CTrans _ h) RightEnd = selectedUse sig g i c t h RightEnd
selectedUse sig g i (CoCon _ cs) t (CCon hs _ _) LeftEnd = argumentUse sig g i cs t hs LeftEnd
selectedUse sig g i (CoCon _ cs) t (CCon hs _ _) RightEnd = argumentUse sig g i cs t hs RightEnd
selectedUse sig g i (CoPro _ _ _ cs) t (CPro hs _ _) LeftEnd = argumentUse sig g i cs t hs LeftEnd
selectedUse sig g i (CoPro _ _ _ cs) t (CPro hs _ _) RightEnd = argumentUse sig g i cs t hs RightEnd
selectedUse _ _ _ _ _ _ _ = Nothing

-- | The requested argument and its evidence are subterms of the original coercion.
argumentUse :: foreach (sig :: Sig) (g :: List Entry) (i :: Nat) (cs :: List Co) (t :: Ty) -> CoArgs sig g cs as bs -> End as bs chosen -> Maybe (Use sig g t)
argumentUse _ _ _ [] _ CoArgsNil _ = Nothing
argumentUse sig g Zero (c : _) t (CoArgsCons h _) LeftEnd = case coEnds sig g c h of
    Is2 a _ -> eqTy a t >>=? \Refl -> case nominalUses sig g c h of Uses left _ -> left
argumentUse sig g Zero (c : _) t (CoArgsCons h _) RightEnd = case coEnds sig g c h of
    Is2 _ b -> eqTy b t >>=? \Refl -> case nominalUses sig g c h of Uses _ right -> right
argumentUse sig g (Succ i) (_ : cs) t (CoArgsCons _ hs) LeftEnd = argumentUse sig g i cs t hs LeftEnd
argumentUse sig g (Succ i) (_ : cs) t (CoArgsCons _ hs) RightEnd = argumentUse sig g i cs t hs RightEnd

sameKinds :: foreach (as :: List Kind) (bs :: List Kind) -> Maybe (as :~: bs)
sameKinds [] [] = Just Refl
sameKinds (a : as) (b : bs) = eqKind a b >>=? \Refl -> sameKinds as bs >>=? \Refl -> Just Refl
sameKinds _ _ = Nothing

-- | Formation evidence for this exact telescope and generic result.
data Generic sig ks rhs = Generic (WfKinds sig [] ks) (HasKind sig (paramCtx ks) rhs KType)

lookupScheme :: List (KnownScheme sig) -> foreach (binds :: List Kind) (rhs :: Ty) -> Maybe (Generic sig binds rhs)
lookupScheme [] _ _ = Nothing
lookupScheme (KnownScheme ks body wk hk : rest) binds rhs = case sameKinds ks binds of
    Just Refl -> case eqTy body rhs of
        Just Refl -> Just (Generic wk hk)
        Nothing -> lookupScheme rest binds rhs
    Nothing -> lookupScheme rest binds rhs

-- | Resolve the originating declaration at its actual lifted result before projecting.
resolveUse :: foreach (sig :: Sig) (g :: List Entry) -> List (KnownScheme sig) -> (Permit -> foreach (t :: Ty) -> Maybe (HasKind sig g t KType)) -> Use sig g u -> Maybe (SynthKind sig g u)
resolveUse sig g facts ask (Use p (Is binds) (Is ts) (Is rhs) ka) =
    case lookupScheme facts binds rhs of
        Just (Generic wk hk) -> instantiateKind sig g binds ts rhs wk hk ka >>=? \h -> Just (SynthKind KType h)
        Nothing -> ask p (substParams (revTys ts) rhs) >>=? \h -> Just (SynthKind KType h)
resolveUse sig g facts ask (ProjectUse u project) = project <$> resolveUse sig g facts ask u

findScheme :: foreach (sig :: Sig) (g :: List Entry) -> List (KnownScheme sig) -> Use sig g t -> Maybe (HasKind sig g t KType)
findScheme sig g facts use =
    resolveUse sig g facts (\_ _ -> Nothing) use >>=? \(SynthKind k h) ->
        eqKind k KType >>=? \Refl -> Just h
