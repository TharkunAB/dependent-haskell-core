{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The checker of the second kernel. It is sound by construction: a
success carries a derivation of "DHCore.Dep.Typing". It is not complete:
a failure carries no refutation. See Note [A sound checker].
-}
module DHCore.Dep.Check (
    Found (..),
    lookupAt,
    FoundEntry (..),
    lookupEntry (..),
    CheckRoles (NoRoles, WithRoles),
    checkRolesOf (..),
    checkedRolesOf (..),
    typeRetKindDec (..),
    wfKind (..),
    checkKind (..),
    matchHead (..),
    TyHeadOf (..),
    tyHeadOf (..),
    apartDec (..),
    CoSynth (..),
    coSynth (..),
    KCoSynth (..),
    kcoSynth (..),
    RCoSynth (..),
    rcoSynth (..),
    SubMultSynth (..),
    subMultSynth (..),
    SizeOrdSynth (..),
    sizeOrdSynth (..),
    SizeSubSynth (..),
    sizeSubSynth (..),
    RCoChecked (..),
    checkRCoClosed (..),
    Stepped (..),
    stepOf (..),
    stepOfIn (..),
    stepOfWithContext (..),
    stepPure (..),
    Synth (..),
    synth (..),
    InferredIn (..),
    synthIn (..),
    synthInContext (..),
    checkRuntimeTypeIn (..),
    extendTermContext (..),
    checkIn (..),
    check (..),
    wfSig (..),
    wfSigPlan (..),
    DeclarationRequest (..),
    Checked (..),
    checkClosed (..),
) where

import Control.Applicative ((<|>))
import Control.Monad.Chain.Dependent (bindDecMaybe, bindMaybeDep2, (>>=?))
import DHCore.Dep.AlmostDevoid (devoidDec, devoidKDec)
import DHCore.Dep.AppendixC.Strengthen (kindStrengthenShiftEq)
import DHCore.Dep.Check.DeclarationOrder (DeclarationRequest (..), Resolver (..), bootstrap)
import DHCore.Dep.Check.EndpointKinds (End (..), FoundEntry (..), SynthKind (..), arrCodomain, canonical, fromField, funDomain, funMultKind, functionKind, instKind, instantiateForall, instantiateForallBody, instantiateFun, instantiateNomCo, kcoEnd, kindFromEntry, localEnd, nominalEnd, projectPromoted, projectSpine, repEnd, rightField, termFromKind)
import DHCore.Dep.Check.FieldKinds (repProjection)
import DHCore.Dep.Check.KnownSchemes (Candidate (..), Generic (..), KnownScheme (..), Use, Uses (..), candidates, findScheme, lookupScheme, nominalUses, projectedUse, reprUses, resolveUse)
import DHCore.Dep.Check.Slots (CoArgChecks (..), TermChecks (..), TypeChecks (..), checkSlots)
import DHCore.Dep.Context (Insert (InsZ), Relax (RSame), coEnds, coEndsArgs, kcoEnds, kindOfD, rcoEnds, relaxAll, tConSpineConApp, tConSpineSound, typeOfD)
import DHCore.Dep.ContextRelevance (relWfCtx)
import DHCore.Dep.Ends (conPushTy (..), kpushEs (..), kpushKos (..), kpushParams (..), kpushXs (..), pushEsOrdR (..), pushKosOrdR (..), pushXsOrdR (..))
import DHCore.Dep.Eq
import DHCore.Dep.Erase (eraseTys (..))
import DHCore.Dep.Family.Equation
import DHCore.Dep.Family.Select (selectAt)
import DHCore.Dep.Fresh (freshDecTy, letIndexDec, neqDec)
import qualified DHCore.Dep.Indexed as I
import qualified DHCore.Dep.Indexed.Context as IC
import qualified DHCore.Dep.Indexed.Params as IP
import DHCore.Dep.LocalContext
import DHCore.Dep.Meta (kArgsToKind, kindToKArgs, typedCanon, unreflectTyping)
import DHCore.Dep.Prim (UnliftedRep (ZeroBitRep), eqPrimTy (..), eqUnliftedRep, litLT (..))
import DHCore.Dep.Prim.IntAdd (addMachineInt (..))
import DHCore.Dep.PrimCase (branchAt (..), findLit (..), validKeys (..))
import DHCore.Dep.Regularity
import DHCore.Dep.Rel (relWkCo, relWkKind, relWkWfKind, rxCo)
import DHCore.Dep.Retained
import DHCore.Dep.Roles (HasLeastRoles (..), LeastRoles (..), inferLeastRoles)
import DHCore.Dep.Sig (AlgDecl (..), Found (..), LookupAlg (..), MultProd (..), NatTable (..), buildFoundTable, caseFieldMult (..), caseFieldMultOk, galtTy (..), instSlotAt (..), lookupAt, lookupNT, lookupNTWith, mapNT, shiftSlotPis (..), slotOrder (..), typeRetKindDec (..))
import DHCore.Dep.SourceRegularity
import DHCore.Dep.Step
import DHCore.Dep.StrictFields
import DHCore.Dep.Subst (adjustAllBodyKind, adjustCoFunBodyWfKind, adjustFunBodyWfKind)
import DHCore.Dep.Syntax hiding (instKind)
import DHCore.Dep.Typing
import DHCore.Dep.Weaken (kindWk, wfKindWk)
import DHCore.Type (decEqNat)
import Data.Fin.Dependent (Fin (..), finToNat (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.Internal.Tuple (Unit)
import GHC.List (List)

{- Note [A sound checker]
~~~~~~~~~~~~~~~~~~~~~~~~~
The checker of the first kernel decides its judgment: a failure carries a
refutation of every derivation. For the second kernel, a refutation needs
uniqueness lemmas for each judgment and adds no trust: a success carries a
derivation, and the derivation is what the proofs use. A wrong rejection is
a completeness bug, not a soundness bug. The checker therefore returns
'Maybe'.

'CoStep' needs the step of its expression: 'stepOf' computes it with its
derivation, and the checker compares the result with the second
expression of the coercion.
-}

-- | Every entry of a local typing context may occur in syntax.
type LocalScope g = I.Bounds (lenCtx g) (lenCtx g)

-- | Look up a position of a context.
lookupEntry :: foreach (g :: List Entry) (x :: Nat) -> Maybe (FoundEntry g x)
lookupEntry g x = I.position (lenCtx g) x >>=? \(I.Position i) -> Just (lookupFinite g i)

-- | A finite position always denotes a context entry.
lookupFinite :: foreach (g :: List Entry) (i :: Fin (lenCtx g)) -> FoundEntry g (finToNat i)
lookupFinite [] i = case i of {}
lookupFinite (b : g) i = lookupFiniteCons b g i

lookupFiniteCons :: foreach (b :: Entry) (g :: List Entry) (i :: Fin (Succ (lenCtx g))) -> FoundEntry (b : g) (finToNat i)
lookupFiniteCons b _ FZ = FoundEntry (shiftEntry Zero b) EHere
lookupFiniteCons _ g (FS i) = case lookupFinite g i of
    FoundEntry en l -> FoundEntry (shiftEntry Zero en) (EThere l)

-- | Precomputed constructor lookup table for an algebraic datatype declaration.
data DeclCons (decl :: Decl) where
    DeclCons :: foreach (ks :: List Kind) (cs :: List Con) -> AlgDecl decl ks cs -> NatTable (Found cs) -> DeclCons decl
    NoDeclCons :: DeclCons decl

-- | Look up a constructor using a precomputed table when available.
lookupConTable :: forall decl ks. foreach (cs :: List Con) -> AlgDecl decl ks cs -> DeclCons decl -> foreach (i :: Nat) -> Maybe (Found cs i)
lookupConTable _ AlgInd (DeclCons _ _ AlgInd ctbl) i = lookupNT ctbl i
lookupConTable _ AlgCo (DeclCons _ _ AlgCo ctbl) i = lookupNT ctbl i
lookupConTable cs _ NoDeclCons i = lookupAt cs i

-- | A looked-up inductive or coinductive declaration with its constructor table.
data FoundAlg (sig :: Sig) (d :: Nat) where
    FoundAlg ::
        foreach (decl :: Decl) (ks :: List Kind) (cs :: List Con) ->
        Lookup sig d decl ->
        AlgDecl decl ks cs ->
        DeclCons decl ->
        FoundAlg sig d

-- | Look up an algebraic (inductive or coinductive) declaration entry.
lookupAlgEntry :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (d :: Nat) -> Maybe (FoundAlg sig d)
lookupAlgEntry sig cr d =
    lookupDeclEntry sig cr d >>=? \(SigEntry decl ld _ _ ctbl) -> case decl of
        MkDecl ks cs -> Just (FoundAlg decl ks cs ld AlgInd ctbl)
        MkCoDecl ks cs -> Just (FoundAlg decl ks cs ld AlgCo ctbl)
        MkNewDecl _ _ -> Nothing
        MkFamilyDecl _ _ _ -> Nothing

-- | Build @HasKind@ for an algebraic datatype application from checked arguments.
algKArgsToKind :: foreach (d :: Nat) (ts :: List Ty) (ks :: List Kind) -> LookupAlg sig d ks cs -> KArgs sig g ts ks [] -> HasKind sig g (tConApp d ts) KType
algKArgsToKind d ts ks (LookupAlg ld AlgInd) ka = kArgsToKind d ts ks Refl ld ka
algKArgsToKind d ts ks (LookupAlg ld AlgCo) ka = kArgsToKind d ts ks Refl ld ka

-- | Extract 'KArgs' from a checked algebraic datatype application.
algKindToKArgs :: foreach (u :: Ty) (ks :: List Kind) -> LookupAlg sig d ks cs -> HasKind sig g u KType -> tConSpine u :~: IsConSpine d ts -> KArgs sig g ts ks []
algKindToKArgs u ks (LookupAlg ld AlgInd) hk sp = kindToKArgs u Refl (Is ks) ld hk sp
algKindToKArgs u ks (LookupAlg ld AlgCo) hk sp = kindToKArgs u Refl (Is ks) ld hk sp

-- | Precomputed signature declaration entry with cached rigid kind and constructor table.
data SigEntry (sig :: Sig) (d :: Nat) where
    SigEntry ::
        foreach (decl :: Decl) ->
        Lookup sig d decl ->
        Maybe (rigidDecl decl :~: True) ->
        Is (substParamsKind [] (declKind (declParams decl))) ->
        DeclCons decl ->
        SigEntry sig d

-- | Precompute constructor lookup table for a declaration when it is algebraic.
buildDeclCons :: foreach (decl :: Decl) -> DeclCons decl
buildDeclCons (MkDecl ks cs) = DeclCons ks cs AlgInd (buildFoundTable cs)
buildDeclCons (MkCoDecl ks cs) = DeclCons ks cs AlgCo (buildFoundTable cs)
buildDeclCons (MkNewDecl _ _) = NoDeclCons
buildDeclCons (MkFamilyDecl _ _ _) = NoDeclCons

-- | Precompute shared lookup proofs, rigid kinds, and constructor tables for a signature.
buildSigTable :: foreach (sig :: Sig) -> NatTable (SigEntry sig)
buildSigTable sig = mapNT toEntry (buildFoundTable sig)
  where
    toEntry :: forall d. Found sig d -> SigEntry sig d
    toEntry (Found decl l) =
        SigEntry
            decl
            l
            (isTrue (rigidDecl decl) Refl)
            (Is (substParamsKind [] (declKind (declParams decl))))
            (buildDeclCons decl)

-- | Precomputed role-table lookup cache paired with its soundness proof.
data CachedRoles (sig :: Sig) where
    NoCachedRoles :: CachedRoles sig
    CachedRoles :: foreach (rt :: RoleTable) -> RolesSig sig rt -> NatTable (Found rt) -> CachedRoles sig

-- | Build a cached role table from a 'CheckRoles' value.
cacheRoles :: CheckRoles sig -> CachedRoles sig
cacheRoles NoRoles = NoCachedRoles
cacheRoles (DuringValidation _ _ _) = NoCachedRoles
cacheRoles (WithRoles rt rsig) = CachedRoles rt rsig (buildFoundTable rt)
cacheRoles (InSignature _ _ cached) = cached

-- | Optional role table for checking representational coercions.
data CheckRoles (sig :: Sig) where
    NoRoles :: CheckRoles sig
    WithRoles :: foreach (rt :: RoleTable) -> RolesSig sig rt -> CheckRoles sig
    InSignature :: Maybe (WfSig sig) -> NatTable (SigEntry sig) -> CachedRoles sig -> CheckRoles sig
    DuringValidation :: NatTable (SigEntry sig) -> Resolver sig -> List (KnownScheme sig) -> CheckRoles sig

-- | Look up a declaration entry from the cached table when available.
lookupDeclEntry :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (d :: Nat) -> Maybe (SigEntry sig d)
lookupDeclEntry _ (InSignature _ tbl _) d = lookupNT tbl d
lookupDeclEntry _ (DuringValidation tbl _ _) d = lookupNT tbl d
lookupDeclEntry sig _ d =
    lookupAt sig d >>=? \(Found decl l) ->
        Just (SigEntry decl l (isTrue (rigidDecl decl) Refl) (Is (substParamsKind [] (declKind (declParams decl)))) NoDeclCons)

-- | Look up a declaration from the cached signature table when available.
lookupDecl :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (d :: Nat) -> Maybe (Found sig d)
lookupDecl _ (InSignature _ tbl _) d = lookupNTWith tbl d Nothing (\(SigEntry decl l _ _ _) -> Just (Found decl l))
lookupDecl _ (DuringValidation tbl _ _) d = lookupNTWith tbl d Nothing (\(SigEntry decl l _ _ _) -> Just (Found decl l))
lookupDecl sig _ d = lookupAt sig d

-- | Infer the least sound role table for checking expressions in a well-formed signature.
checkRolesOf :: foreach (sig :: Sig) -> WfSig sig -> CheckRoles sig
checkRolesOf sig ws = case inferLeastRoles sig ws of
    HasLeastRoles rt (MkLeastRoles rsig _) -> WithRoles rt rsig

-- | Reuse the validated signature and its roles across a sequence of checks.
checkedRolesOf :: foreach (sig :: Sig) -> WfSig sig -> CheckRoles sig
checkedRolesOf sig ws = InSignature (Just ws) (buildSigTable sig) (cacheRoles (checkRolesOf sig ws))

-- | A raw caller needs a generic signature proof only if it demands an axiom endpoint.
prepareRoles :: foreach (sig :: Sig) -> CheckRoles sig -> CheckRoles sig
prepareRoles sig NoRoles = InSignature (wfSig sig) (buildSigTable sig) NoCachedRoles
prepareRoles sig (WithRoles rt rsig) = InSignature (wfSig sig) (buildSigTable sig) (CachedRoles rt rsig (buildFoundTable rt))
prepareRoles _ cr = cr

-- | Run a role check with the same role table inside a validated signature.
withRoleTable :: CheckRoles sig -> (foreach (rt :: RoleTable) -> RolesSig sig rt -> Maybe (NatTable (Found rt)) -> Maybe a) -> Maybe a
withRoleTable NoRoles _ = Nothing
withRoleTable (DuringValidation _ _ _) _ = Nothing
withRoleTable (WithRoles rt evidence) k = k rt evidence Nothing
withRoleTable (InSignature _ _ NoCachedRoles) _ = Nothing
withRoleTable (InSignature _ _ (CachedRoles rt evidence rtbl)) k = k rt evidence (Just rtbl)

-- | Decide whether a kind telescope and type-argument list have equal length.
checkSameLenKinds :: foreach (ks :: List Kind) (ts :: List Ty) -> Maybe (sameLenKinds ks ts :~: True)
checkSameLenKinds [] [] = Just Refl
checkSameLenKinds (_ : ks) (_ : ts) = checkSameLenKinds ks ts
checkSameLenKinds [] (_ : _) = Nothing
checkSameLenKinds (_ : _) [] = Nothing

-- | Check that a kind is well formed in context @g@.
wfKind :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (k :: Kind) -> Maybe (WfKind sig g k)
wfKind sig roles g k = let cr = prepareRoles sig roles in validatedContext sig cr g >>=? \wg -> wfKindWithContext sig cr g wg k

wfKindWithContext :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (k :: Kind) -> Maybe (WfKind sig g k)
wfKindWithContext sig cr g wg k =
    I.elaborateK (lenCtx g) (lenCtx g) k >>=? \(I.ImageK (Is scoped) Refl) ->
        wfFiniteKind sig cr g wg scoped

-- | Check scope-indexed kind syntax.
wfFiniteKind :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (k :: I.Kind (LocalScope g)) -> Maybe (WfKind sig g (I.forgetK k))
wfFiniteKind _ _ _ _ I.KType = Just WfKType
wfFiniteKind _ _ _ _ (I.KUnboxed _) = Nothing
wfFiniteKind sig cr g wg (I.KTy a) = case a of
    I.TPrim _ -> Just WfKPrimIndex
    _ -> checkFiniteKind sig cr g wg a KType >>=? \ka -> Just (WfKTy ka)
wfFiniteKind sig cr g wg (I.KFun m k1 k2) =
    checkFiniteKind sig cr g wg m (KTy TMatchability) >>=? \km ->
        wfFiniteKind sig cr g wg k1 >>=? \wk1 ->
            wfFiniteKind sig cr (EType (I.forgetK k1) : g) (ExtendCtx (TypeEntry wk1) wg) k2 >>=? \wk2 ->
                typeRetKindDec (I.forgetK k2) >>=? \trk -> Just (WfKFun km wk1 wk2 trk)
wfFiniteKind sig cr g wg (I.KCoFun t1 t2 k) =
    synthFiniteKind sig cr g wg t1 >>=? \(SynthKind _ k1) ->
        synthFiniteKind sig cr g wg t2 >>=? \(SynthKind _ k2) ->
            wfFiniteKind sig cr (ECoer (I.forgetTy t1) (I.forgetTy t2) : g) (ExtendCtx (NomEntry k1 k2) wg) k >>=? \wk ->
                typeRetKindDec (I.forgetK k) >>=? \trk -> Just (WfKCoFun k1 k2 wk trk)

-- | The field multiplicities and types of a telescope, when every slot is a field.
data ConFields (slots :: List Slot) where
    ConFields :: foreach (mpis :: List Ty) (fs :: List Ty) -> FieldsOf slots mpis fs -> ConFields slots

-- | Check that every slot of a telescope is a field.
fieldsOfCheck :: foreach (slots :: List Slot) -> Maybe (ConFields slots)
fieldsOfCheck (SPrimField _ : _) = Nothing
fieldsOfCheck [] = Just (ConFields [] [] FieldsOfNil)
fieldsOfCheck (SField mp f : slots) = fieldsOfCheck slots >>=? \(ConFields mpis fs fo) -> Just (ConFields (mp : mpis) (f : fs) (FieldsOfCons fo))
fieldsOfCheck (SEx _ : _) = Nothing
fieldsOfCheck (SEq _ : _) = Nothing
fieldsOfCheck (SEqR _ : _) = Nothing
fieldsOfCheck (SSizeOrd _ _ _ _ : _) = Nothing

-- | The kind of a promoted constructor.
proKind ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (d :: Nat) (i :: Nat) (ts :: List (I.Ty (LocalScope g))) (fs :: List (I.Ty (LocalScope g))) ->
    Maybe (HasKind sig g (TPro d i (I.forgetTys ts) (I.forgetTys fs)) (KTy (tConApp d (I.forgetTys ts))))
proKind sig cr g wg d i ts fs =
    lookupAlgEntry sig cr d >>=? \(FoundAlg _ ks cs l alg ctbl) ->
        lookupConTable cs alg ctbl i >>=? \(Found con lc) ->
            case con of
                MkCon slots ->
                    fieldsOfCheck slots >>=? \(ConFields _ fts fo) ->
                        bindMaybeDep2
                            (checkFiniteKArgs (checksForTypes sig cr g wg ts) ks [])
                            (checkFiniteKFields (checksForTypes sig cr g wg fs) fts (tyArgs (revTys (I.forgetTys ts))))
                            (\kts kf -> Just (KPro (LookupAlg l alg) kts lc fo kf))

-- | Synthesize the kind of a type ('KType', @KTy a@, or @KFun m k1 k2@).
synthKind :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (t :: Ty) -> Maybe (SynthKind sig g t)
synthKind sig cr g wg t =
    I.elaborateTy (lenCtx g) (lenCtx g) t >>=? \(I.ImageTy (Is scoped) Refl) ->
        synthFiniteKind sig cr g wg scoped

-- | Check scope-indexed type syntax.
synthFiniteKind :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (t :: I.Ty (LocalScope g)) -> Maybe (SynthKind sig g (I.forgetTy t))
synthFiniteKind _ _ _ _ (I.THidden _) = Nothing
synthFiniteKind _ _ _ _ I.TMatchability = Just (SynthKind KType KMatchability)
synthFiniteKind _ _ _ _ I.TMultiplicity = Just (SynthKind KType KMultiplicity)
synthFiniteKind _ _ _ _ I.TMultOne = Just (SynthKind (KTy TMultiplicity) KMultOne)
synthFiniteKind _ _ _ _ I.TMultMany = Just (SynthKind (KTy TMultiplicity) KMultMany)
synthFiniteKind sig cr g wg (I.TMultMul p q) =
    bindMaybeDep2 (checkFiniteKind sig cr g wg p (KTy TMultiplicity)) (checkFiniteKind sig cr g wg q (KTy TMultiplicity)) $ \kp kq ->
        Just (SynthKind (KTy TMultiplicity) (KMultMul kp kq))
synthFiniteKind _ _ _ _ I.TSize = Just (SynthKind KType KSize)
synthFiniteKind _ _ _ _ I.TExtSize = Just (SynthKind KType KExtSize)
synthFiniteKind _ _ _ _ I.TSize0 = Just (SynthKind (KTy TSize) KSize0)
synthFiniteKind sig cr g wg (I.TSizeUp i) =
    checkFiniteKind sig cr g wg i (KTy TSize) >>=? \ki -> Just (SynthKind (KTy TSize) (KSizeUp ki))
synthFiniteKind sig cr g wg (I.TSizeMax i j) =
    bindMaybeDep2 (checkFiniteKind sig cr g wg i (KTy TSize)) (checkFiniteKind sig cr g wg j (KTy TSize)) $ \ki kj ->
        Just (SynthKind (KTy TSize) (KSizeMax ki kj))
synthFiniteKind sig cr g wg (I.TSizeFin i) =
    checkFiniteKind sig cr g wg i (KTy TSize) >>=? \ki -> Just (SynthKind (KTy TExtSize) (KSizeFin ki))
synthFiniteKind _ _ _ _ I.TSizeInfty = Just (SynthKind (KTy TExtSize) KSizeInfty)
synthFiniteKind sig cr g wg (I.TSizeLt s i j) =
    bindMaybeDep2 (checkFiniteKind sig cr g wg i (KTy TSize)) (checkFiniteKind sig cr g wg j (sizeSortKind s)) $ \ki kj ->
        Just (SynthKind (KUnboxed ZeroBitRep) (KSizeLt ki kj))
synthFiniteKind sig cr g wg (I.TSizeLe s i j) =
    bindMaybeDep2 (checkFiniteKind sig cr g wg i (sizeSortKind s)) (checkFiniteKind sig cr g wg j (sizeSortKind s)) $ \ki kj ->
        Just (SynthKind (KUnboxed ZeroBitRep) (KSizeLe ki kj))
synthFiniteKind sig cr g wg (I.TSizeSub a b) =
    bindMaybeDep2 (checkFiniteKind sig cr g wg a KType) (checkFiniteKind sig cr g wg b KType) $ \ka kb ->
        Just (SynthKind (KUnboxed ZeroBitRep) (KSizeSub ka kb))
synthFiniteKind sig cr g wg (I.TDelayed s i f) =
    checkFiniteKind sig cr g wg i (sizeSortKind s) >>=? \ki ->
        synthFiniteKind sig cr g wg f >>=? \case
            SynthKind (KFun _ (KTy TSize) KType) kf -> Just (SynthKind KType (KDelayed ki kf))
            _ -> Nothing
synthFiniteKind sig cr g wg (I.TSizeArr p b) =
    bindMaybeDep2 (checkFiniteKind sig cr g wg p (KUnboxed ZeroBitRep)) (checkFiniteKind sig cr g wg b KType) $ \kp kb ->
        Just (SynthKind KType (KSizeArr kp kb))
synthFiniteKind _ _ g wg (I.TVar x) = kindFromEntry (lookupFinite g x)
synthFiniteKind sig cr g wg (I.TArr _ mf mp a b) =
    bindMaybeDep2 (checkFiniteKind sig cr g wg mf (KTy TMatchability)) (checkFiniteKind sig cr g wg mp (KTy TMultiplicity)) $ \km kmp ->
        checkFiniteKind sig cr g wg a KType >>=? \ka ->
            case b of
                I.TSolo field -> checkFiniteKind sig cr g wg field KType >>=? \kf -> Just (SynthKind KType (KArrSolo km kmp ka kf))
                I.TPrim _ -> Just (SynthKind KType (KArrPrim km kmp ka))
                _ -> checkFiniteKind sig cr g wg b KType >>=? \kb -> Just (SynthKind KType (KArr km kmp ka kb))
synthFiniteKind sig cr g wg (I.TAll _ mf k b) =
    checkFiniteKind sig cr g wg mf (KTy TMatchability) >>=? \km ->
        wfFiniteKind sig cr g wg k >>=? \wk ->
            checkFiniteKind sig cr (EType (I.forgetK k) : g) (ExtendCtx (TypeEntry wk) wg) b KType >>=? \kb -> Just (SynthKind KType (KAll km wk kb))
synthFiniteKind sig cr g wg (I.TExists _ k b) =
    wfFiniteKind sig cr g wg k >>=? \wk ->
        checkFiniteKind sig cr (EType (I.forgetK k) : g) (ExtendCtx (TypeEntry wk) wg) b KType >>=? \kb -> Just (SynthKind KType (KExists wk kb))
synthFiniteKind sig cr g wg (I.TPi tm vis mp a b) =
    canonicalRetained tm vis (I.forgetTy mp) (I.forgetTy a) (I.forgetTy b) >>=? \canonical ->
        checkFiniteKind sig cr g wg mp (KTy TMultiplicity) >>=? \kmp ->
            checkFiniteKind sig cr g wg a KType >>=? \ka ->
                checkFiniteKind sig cr (ERet (I.forgetTy a) : g) (ExtendCtx (RetEntry (LiftedResult ka)) wg) b KType >>=? \kb -> Just (SynthKind KType (KPi canonical kmp ka kb))
synthFiniteKind sig cr g wg (I.TCoArr t1 t2 b) =
    synthFiniteKind sig cr g wg t1 >>=? \(SynthKind _ k1) ->
        synthFiniteKind sig cr g wg t2 >>=? \(SynthKind _ k2) ->
            checkFiniteKind sig cr (ECoer (I.forgetTy t1) (I.forgetTy t2) : g) (ExtendCtx (NomEntry k1 k2) wg) b KType >>=? \kb -> Just (SynthKind KType (KCoArr k1 k2 kb))
synthFiniteKind sig cr g wg (I.TCoArrR t1 t2 b) =
    checkFiniteKind sig cr g wg t1 KType >>=? \k1 ->
        checkFiniteKind sig cr g wg t2 KType >>=? \k2 ->
            checkFiniteKind sig cr (ECoerR (I.forgetTy t1) (I.forgetTy t2) : g) (ExtendCtx (RepEntry k1 k2) wg) b KType >>=? \kb -> Just (SynthKind KType (KCoArrR k1 k2 kb))
synthFiniteKind sig cr g wg (I.TSolo a) =
    checkFiniteKind sig cr g wg a KType >>=? \ka -> Just (SynthKind (KUnboxed LiftedSoloRep) (KSolo ka))
synthFiniteKind _ _ _ _ (I.TPrim p) = Just (SynthKind (KUnboxed (primRep p)) KPrim)
synthFiniteKind sig cr g wg (I.TFam f args) =
    lookupDecl sig cr f >>=? \(Found decl l) -> case decl of
        MkFamilyDecl ks _ _ -> checkFiniteKArgs (checksForTypes sig cr g wg args) ks [] >>=? \ka -> Just (SynthKind KType (KFamily l ka))
        MkDecl _ _ -> Nothing
        MkCoDecl _ _ -> Nothing
        MkNewDecl _ _ -> Nothing
synthFiniteKind sig cr _ _ (I.TCon d) =
    lookupDeclEntry sig cr d >>=? \(SigEntry _ l rigid (Is k) _) ->
        rigid >>=? \Refl -> Just (SynthKind k (KCon l))
synthFiniteKind sig cr g wg (I.TApp f a) =
    synthFiniteKind sig cr g wg f >>=? \(SynthKind kf df) ->
        case kf of
            KFun m k1 k2 ->
                checkFiniteKind sig cr g wg a k1 >>=? \da ->
                    typeRetKindDec k2 >>=? \trk ->
                        Just (SynthKind (substKind Zero (typeRepl (I.forgetTy a)) k2) (KApp df da trk))
            KUnboxed _ -> Nothing
            KType -> Nothing
            KTy _ -> Nothing
            KCoFun _ _ _ -> Nothing
synthFiniteKind sig cr g wg (I.TCast t kco) =
    kcoSynthFinite sig cr g wg kco >>=? \(KCoSynth k1 k2 dkco) ->
        tcastKindSynth sig cr g wg t k1 k2 dkco
synthFiniteKind sig cr g wg (I.TCApp f co) =
    synthFiniteKind sig cr g wg f >>=? \(SynthKind kf df) ->
        case kf of
            KCoFun t1 t2 k -> case relCtxLength g of
                Refl ->
                    coSynthFinite sig cr (relCtx g) (relWfCtx g wg) co >>=? \(CoSynth u1 u2 dco) ->
                        eqTy t1 u1 >>=? \Refl ->
                            eqTy t2 u2 >>=? \Refl ->
                                typeRetKindDec k >>=? \trk ->
                                    Just (SynthKind (substKind Zero (coerRepl (I.forgetCo co)) k) (KCApp df dco trk))
            KUnboxed _ -> Nothing
            KType -> Nothing
            KTy _ -> Nothing
            KFun _ _ _ -> Nothing
synthFiniteKind sig cr g wg (I.TPro d i ts fs) = proKind sig cr g wg d i ts fs >>=? \kt -> Just (SynthKind (KTy (tConApp d (I.forgetTys ts))) kt)
synthFiniteKind sig cr g wg (I.TTm e) =
    synthRelevant sig cr g wg e >>=? \(Synth a de) ->
        eqTy (reflect (I.forgetE e)) (TTm (I.forgetE e)) >>=? \eq ->
            Just (SynthKind (KTy a) (KTm de eq))

-- | Reuse a checked declaration only when checking supplied a well-formed signature.
knownSignature :: CheckRoles sig -> Maybe (WfSig sig)
knownSignature (InSignature ws _ _) = ws
knownSignature _ = Nothing

-- | Use an existing context declaration or the demanded type of a coercion.
nominalKind ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (co :: I.Co (LocalScope g)) (t :: Ty) ->
    CoHas sig g (I.forgetCo co) a b ->
    End a b t ->
    Maybe (SynthKind sig g t)
nominalKind sig cr g wg (I.CoAll _ _ k c) _ (CAll km wk d) LeftEnd = case coEnds sig (EType (I.forgetK k) : g) (I.forgetCo c) d of
    Is2 y _ -> nominalAt sig cr (EType (I.forgetK k) : g) (ExtendCtx (TypeEntry wk) wg) c y KType d LeftEnd >>=? \kb -> Just (SynthKind KType (KAll km wk kb))
nominalKind sig cr g wg (I.CoMultMul c1 c2) _ (CMultMul d1 d2) LeftEnd = case (coEnds sig g (I.forgetCo c1) d1, coEnds sig g (I.forgetCo c2) d2) of
    (Is2 p _, Is2 q _) -> bindMaybeDep2 (nominalAt sig cr g wg c1 p (KTy TMultiplicity) d1 LeftEnd) (nominalAt sig cr g wg c2 q (KTy TMultiplicity) d2 LeftEnd) $ \kp kq -> Just (SynthKind (KTy TMultiplicity) (KMultMul kp kq))
nominalKind sig cr g wg (I.CoMultMul c1 c2) _ (CMultMul d1 d2) RightEnd = case (coEnds sig g (I.forgetCo c1) d1, coEnds sig g (I.forgetCo c2) d2) of
    (Is2 _ p, Is2 _ q) -> bindMaybeDep2 (nominalAt sig cr g wg c1 p (KTy TMultiplicity) d1 RightEnd) (nominalAt sig cr g wg c2 q (KTy TMultiplicity) d2 RightEnd) $ \kp kq -> Just (SynthKind (KTy TMultiplicity) (KMultMul kp kq))
nominalKind sig cr g wg (I.CoArr _ _ cpi c e) _ (CArr km dp d h) LeftEnd = case (coEnds sig g (I.forgetCo cpi) dp, coEnds sig g (I.forgetCo c) d, coEnds sig g (I.forgetCo e) h) of
    (Is2 mp _, Is2 x _, Is2 y _) ->
        nominalAt sig cr g wg cpi mp (KTy TMultiplicity) dp LeftEnd >>=? \kmp ->
            nominalAt sig cr g wg c x KType d LeftEnd >>=? \ka -> case y of
                TPrim _ -> Just (SynthKind KType (KArrPrim km kmp ka))
                TSolo _ -> nominalAt sig cr g wg e y (KUnboxed LiftedSoloRep) h LeftEnd >>=? \(KSolo kf) -> Just (SynthKind KType (KArrSolo km kmp ka kf))
                _ -> nominalAt sig cr g wg e y KType h LeftEnd >>=? \kb -> Just (SynthKind KType (KArr km kmp ka kb))
nominalKind sig cr g wg (I.CoAll _ _ k c) _ (CAll km wk d) RightEnd = case coEnds sig (EType (I.forgetK k) : g) (I.forgetCo c) d of
    Is2 _ y -> nominalAt sig cr (EType (I.forgetK k) : g) (ExtendCtx (TypeEntry wk) wg) c y KType d RightEnd >>=? \kb -> Just (SynthKind KType (KAll km wk kb))
nominalKind sig cr g wg (I.CoArr _ _ cpi c e) _ (CArr km dp d h) RightEnd = case (coEnds sig g (I.forgetCo cpi) dp, coEnds sig g (I.forgetCo c) d, coEnds sig g (I.forgetCo e) h) of
    (Is2 _ mp, Is2 _ x, Is2 _ y) ->
        nominalAt sig cr g wg cpi mp (KTy TMultiplicity) dp RightEnd >>=? \kmp ->
            nominalAt sig cr g wg c x KType d RightEnd >>=? \ka -> case y of
                TPrim _ -> Just (SynthKind KType (KArrPrim km kmp ka))
                TSolo _ -> nominalAt sig cr g wg e y (KUnboxed LiftedSoloRep) h RightEnd >>=? \(KSolo kf) -> Just (SynthKind KType (KArrSolo km kmp ka kf))
                _ -> nominalAt sig cr g wg e y KType h RightEnd >>=? \kb -> Just (SynthKind KType (KArr km kmp ka kb))
nominalKind sig cr g wg (I.CoSym c) t (CSym d) LeftEnd = nominalKind sig cr g wg c t d RightEnd
nominalKind sig cr g wg (I.CoTrans c _) t (CTrans d _) LeftEnd = nominalKind sig cr g wg c t d LeftEnd
nominalKind sig cr g wg (I.CoCon d cs) _ (CCon ds _ _) LeftEnd = constructorKind sig cr d >>=? \kf -> constructorArguments sig cr g wg cs ds (TCon d) kf LeftEnd
nominalKind sig cr g wg (I.CoPro d i ts cs) _ (CPro ds _ _) LeftEnd = promotedEnd sig cr g wg d i ts cs ds LeftEnd
nominalKind sig cr g wg (I.CoSym c) t (CSym d) RightEnd = nominalKind sig cr g wg c t d LeftEnd
nominalKind sig cr g wg (I.CoTrans _ c) t (CTrans _ d) RightEnd = nominalKind sig cr g wg c t d RightEnd
nominalKind sig cr g wg (I.CoCon d cs) _ (CCon ds _ _) RightEnd = constructorKind sig cr d >>=? \kf -> constructorArguments sig cr g wg cs ds (TCon d) kf RightEnd
nominalKind sig cr g wg (I.CoPro d i ts cs) _ (CPro ds _ _) RightEnd = promotedEnd sig cr g wg d i ts cs ds RightEnd
nominalKind sig cr g wg (I.CoRefl raw) _ (CRefl _) side = case sameEndpoint side of
    Refl -> synthFiniteKind sig cr g wg raw
nominalKind sig _ g wg (I.CoVar _) t (CVar l) LeftEnd = case lookupEntryWf sig g wg l of
    NomEntry ka _ -> case kindOfD sig g t ka of Is k -> Just (SynthKind k ka)
nominalKind sig _ g wg (I.CoVar _) t (CVar l) RightEnd = case lookupEntryWf sig g wg l of
    NomEntry _ kb -> case kindOfD sig g t kb of Is k -> Just (SynthKind k kb)
nominalKind sig cr g wg (I.CoStep e _) _ (CStep _ _ _) LeftEnd = synthRelevant sig cr g wg e >>=? canonicalTermKind (I.forgetE e)
nominalKind sig cr g wg (I.CoStep _ e) _ (CStep _ de _) RightEnd = case typeOfD sig (relCtx g) (I.forgetE e) de of
    Is a -> reflectedKind sig cr g wg e de >>=? \k -> Just (SynthKind (KTy a) k)
nominalKind sig cr g wg (I.CoCall f cs) _ (CCall ds _ _) LeftEnd = case coEndsArgs sig g (I.forgetCos cs) ds of
    Is2 as _ -> callKind sig cr g wg f cs as ds LeftEnd
nominalKind sig cr g wg (I.CoCall f cs) _ (CCall ds _ _) RightEnd = case coEndsArgs sig g (I.forgetCos cs) ds of
    Is2 _ bs -> callKind sig cr g wg f cs bs ds RightEnd
nominalKind sig _ g _ (I.CoGRefl t _) _ (CGRefl kt _ _) LeftEnd = case kindOfD sig g (I.forgetTy t) kt of
    Is k -> Just (SynthKind k kt)
nominalKind sig cr g wg (I.CoGRefl t c) _ (CGRefl kt dc _) RightEnd = coherentTerm sig cr g wg t c kt dc >>=? \(Synth a de) -> Just (SynthKind (KTy a) (KTm de Refl))
nominalKind sig cr g wg co t dc side = case co of
    I.CoFieldR j _ xs kos es c -> case dc of
        CFieldR d le re ld lc sl sa ok _ _ ->
            knownSignature cr >>=? \ws -> case rcoEnds sig g (I.forgetRCo c) d of
                Is2 src dst -> case side of
                    LeftEnd -> fromField sig g src src (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es) t ws le le ld lc sa ok (representationalKind sig cr g wg c src d LeftEnd)
                    RightEnd ->
                        rightField
                            sig
                            g
                            src
                            dst
                            (I.forgetTys xs)
                            (I.forgetRArgs kos)
                            (I.forgetEs es)
                            t
                            ws
                            le
                            re
                            ld
                            lc
                            sa
                            ok
                            (representationalKind sig cr g wg c src d LeftEnd)
                            (representationalKind sig cr g wg c dst d RightEnd)
                            (\(Is slots) (Is as) (Is bs) -> repProjection slots j (I.forgetRCo c) as bs (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es) d le re ld lc sl ok)
    I.CoInst (I.CoAll _ _ kk body) arg -> case dc of
        CInst (CAll _ wk db) darg kt1 kt2 -> case coEnds sig (EType (I.forgetK kk) : g) (I.forgetCo body) db of
            Is2 b1 b2 -> case coEnds sig g (I.forgetCo arg) darg of
                Is2 t1 t2 -> case side of
                    LeftEnd -> instantiateForallBody sig lookupEntry g (I.forgetK kk) b1 t1 (Just kt1) (nominalKind sig cr (EType (I.forgetK kk) : g) (ExtendCtx (TypeEntry wk) wg) body b1 db LeftEnd) <|> existing
                    RightEnd -> instantiateForallBody sig lookupEntry g (I.forgetK kk) b2 t2 (Just kt2) (nominalKind sig cr (EType (I.forgetK kk) : g) (ExtendCtx (TypeEntry wk) wg) body b2 db RightEnd) <|> existing
    I.CoInst c arg -> case dc of
        CInst d darg kt1 kt2 -> case coEnds sig g (I.forgetCo c) d of
            Is2 left@(TAll _ _ k1 b1) right@(TAll _ _ k2 b2) -> case coEnds sig g (I.forgetCo arg) darg of
                Is2 t1 t2 -> case side of
                    LeftEnd -> instantiateForall sig lookupEntry g k1 b1 t1 (Just kt1) (nominalKind sig cr g wg c left d LeftEnd) <|> existing
                    RightEnd -> instantiateForall sig lookupEntry g k2 b2 t2 (Just kt2) (nominalKind sig cr g wg c right d RightEnd) <|> existing
    I.CoInstR c arg -> case dc of
        CInstR d darg kt1 kt2 -> case coEnds sig g (I.forgetCo c) d of
            Is2 left@(TPi _ _ _ a1 _) right@(TPi _ _ _ a2 _) -> case coEnds sig g (I.forgetCo arg) darg of
                Is2 t1 t2 -> case side of
                    LeftEnd -> instantiateFun sig lookupEntry g left RetainedFun (unreflect t1) (nominalKind sig cr g wg c left d LeftEnd) (\_ -> endTermIn sig cr g wg arg t1 a1 darg kt1 LeftEnd) <|> existing
                    RightEnd -> instantiateFun sig lookupEntry g right RetainedFun (unreflect t2) (nominalKind sig cr g wg c right d RightEnd) (\_ -> endTermIn sig cr g wg arg t2 a2 darg kt2 RightEnd) <|> existing
    I.CoCoInst c c1 c2 -> case dc of
        CCoInst d d1 d2 -> case coEnds sig g (I.forgetCo c) d of
            Is2 left@(TCoArr l1 r1 b1) right@(TCoArr l2 r2 b2) -> case side of
                LeftEnd -> instantiateNomCo sig lookupEntry g l1 r1 b1 (I.forgetCo c1) d1 (nominalKind sig cr g wg c left d LeftEnd) <|> existing
                RightEnd -> instantiateNomCo sig lookupEntry g l2 r2 b2 (I.forgetCo c2) d2 (nominalKind sig cr g wg c right d RightEnd) <|> existing
    I.CoPiDom c -> case dc of
        CPiDom d -> case coEnds sig g (I.forgetCo c) d of
            Is2 a b -> case side of
                LeftEnd -> (funDomain RetainedFun <$> nominalKind sig cr g wg c a d LeftEnd) <|> existing
                RightEnd -> (funDomain RetainedFun <$> nominalKind sig cr g wg c b d RightEnd) <|> existing
    I.CoKindDom kc -> case dc of
        CKindDom d -> case kcoEnds sig g (I.forgetKCo kc) d of
            Is2 (KTy x) (KTy y) -> case side of
                LeftEnd ->
                    ( kcoWfKind sig cr g wg kc (KTy x) d LeftEnd >>=? \case
                        WfKTy kx -> Just (SynthKind KType kx)
                        WfKPrimIndex -> case x of TPrim p -> Just (SynthKind (KUnboxed (primRep p)) KPrim)
                    )
                        <|> existing
                RightEnd ->
                    ( kcoWfKind sig cr g wg kc (KTy y) d RightEnd >>=? \case
                        WfKTy ky -> Just (SynthKind KType ky)
                        WfKPrimIndex -> case y of TPrim p -> Just (SynthKind (KUnboxed (primRep p)) KPrim)
                    )
                        <|> existing
    I.CoCoArrL r -> case dc of
        CCoArrL d -> case rcoEnds sig g (I.forgetRCo r) d of
            Is2 a@(TCoArr x _ _) b@(TCoArr y _ _) -> case side of
                LeftEnd -> (representationalKind sig cr g wg r a d LeftEnd >>=? \(SynthKind _ (KCoArr kx _ _)) -> case kindOfD sig g x kx of Is k -> Just (SynthKind k kx)) <|> existing
                RightEnd -> (representationalKind sig cr g wg r b d RightEnd >>=? \(SynthKind _ (KCoArr ky _ _)) -> case kindOfD sig g y ky of Is k -> Just (SynthKind k ky)) <|> existing
    I.CoCoArrR r -> case dc of
        CCoArrR d -> case rcoEnds sig g (I.forgetRCo r) d of
            Is2 a@(TCoArr _ x _) b@(TCoArr _ y _) -> case side of
                LeftEnd -> (representationalKind sig cr g wg r a d LeftEnd >>=? \(SynthKind _ (KCoArr _ kx _)) -> case kindOfD sig g x kx of Is k -> Just (SynthKind k kx)) <|> existing
                RightEnd -> (representationalKind sig cr g wg r b d RightEnd >>=? \(SynthKind _ (KCoArr _ ky _)) -> case kindOfD sig g y ky of Is k -> Just (SynthKind k ky)) <|> existing
    I.CoSelMult c -> case dc of
        CSelMult left right d -> case coEnds sig g (I.forgetCo c) d of
            Is2 a b -> case side of
                LeftEnd -> (funMultKind left <$> nominalKind sig cr g wg c a d LeftEnd) <|> existing
                RightEnd -> (funMultKind right <$> nominalKind sig cr g wg c b d RightEnd) <|> existing
    I.CoSelMultR r -> case dc of
        CSelMultR left right d -> case rcoEnds sig g (I.forgetRCo r) d of
            Is2 a b -> case side of
                LeftEnd -> (funMultKind left <$> representationalKind sig cr g wg r a d LeftEnd) <|> existing
                RightEnd -> (funMultKind right <$> representationalKind sig cr g wg r b d RightEnd) <|> existing
    I.CoDom c -> case dc of
        CDom left right d -> case coEnds sig g (I.forgetCo c) d of
            Is2 a b -> case side of
                LeftEnd -> (funDomain left <$> nominalKind sig cr g wg c a d LeftEnd) <|> existing
                RightEnd -> (funDomain right <$> nominalKind sig cr g wg c b d RightEnd) <|> existing
    I.CoCod c -> case dc of
        CCod d -> case coEnds sig g (I.forgetCo c) d of
            Is2 a@(TArr _ _ _ _ x) b@(TArr _ _ _ _ y) -> case side of
                LeftEnd -> (arrCodomain x <$> nominalKind sig cr g wg c a d LeftEnd) <|> existing
                RightEnd -> (arrCodomain y <$> nominalKind sig cr g wg c b d RightEnd) <|> existing
    I.CoNth i c -> case scopedNth i c dc side of
        Just k -> Just k
        Nothing -> existing
    _ -> existing
  where
    existing = case nominalEnd sig lookupEntry (knownSignature cr) g (I.forgetCo co) dc side of
        Just k -> Just k
        Nothing -> case localEnd sig g wg (I.forgetCo co) t dc side of
            Just k -> Just k
            Nothing -> fromNominalDeclaration sig cr g wg co t dc side KType (\h -> Just (SynthKind KType h)) $
                case sourceFamilyHead sig cr g wg co t side of
                    Just k -> Just k
                    Nothing -> canonical sig lookupEntry g t
    scopedNth :: foreach (i :: Nat) (child :: I.Co (LocalScope g)) -> CoHas sig g (CoNth i (I.forgetCo child)) a b -> End a b t -> Maybe (SynthKind sig g t)
    scopedNth i child (CNthCon d le _ l _) LeftEnd = case coEnds sig g (I.forgetCo child) d of
        Is2 u _ -> selectedSource sig cr g wg i child t d LeftEnd <|> projectSpine sig lookupEntry g u le l (nominalKind sig cr g wg child u d LeftEnd)
    scopedNth i child (CNthCon d _ re _ l) RightEnd = case coEnds sig g (I.forgetCo child) d of
        Is2 _ u -> selectedSource sig cr g wg i child t d RightEnd <|> projectSpine sig lookupEntry g u re l (nominalKind sig cr g wg child u d RightEnd)
    scopedNth i child (CNthPro d l _) LeftEnd = case coEnds sig g (I.forgetCo child) d of
        Is2 u@(TPro _ _ _ fs) _ -> selectedSource sig cr g wg i child t d LeftEnd <|> projectPromoted sig lookupEntry g fs l (nominalKind sig cr g wg child u d LeftEnd)
    scopedNth i child (CNthPro d _ l) RightEnd = case coEnds sig g (I.forgetCo child) d of
        Is2 _ u@(TPro _ _ _ fs) -> selectedSource sig cr g wg i child t d RightEnd <|> projectPromoted sig lookupEntry g fs l (nominalKind sig cr g wg child u d RightEnd)

-- | Follow the chosen side of a projection to its original scoped constructor argument.
selectedSource ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (i :: Nat) (c :: I.Co (LocalScope g)) (want :: Ty) -> CoHas sig g (I.forgetCo c) a b -> End a b chosen -> Maybe (SynthKind sig g want)
selectedSource sig cr g wg i (I.CoSym c) want (CSym h) LeftEnd = selectedSource sig cr g wg i c want h RightEnd
selectedSource sig cr g wg i (I.CoSym c) want (CSym h) RightEnd = selectedSource sig cr g wg i c want h LeftEnd
selectedSource sig cr g wg i (I.CoTrans c _) want (CTrans h _) LeftEnd = selectedSource sig cr g wg i c want h LeftEnd
selectedSource sig cr g wg i (I.CoTrans _ c) want (CTrans _ h) RightEnd = selectedSource sig cr g wg i c want h RightEnd
selectedSource sig cr g wg i (I.CoCon _ cs) want (CCon hs _ _) LeftEnd = selectedArgument sig cr g wg i cs want hs LeftEnd
selectedSource sig cr g wg i (I.CoCon _ cs) want (CCon hs _ _) RightEnd = selectedArgument sig cr g wg i cs want hs RightEnd
selectedSource sig cr g wg i (I.CoPro _ _ _ cs) want (CPro hs _ _) LeftEnd = selectedArgument sig cr g wg i cs want hs LeftEnd
selectedSource sig cr g wg i (I.CoPro _ _ _ cs) want (CPro hs _ _) RightEnd = selectedArgument sig cr g wg i cs want hs RightEnd
selectedSource _ _ _ _ _ _ _ _ _ = Nothing

-- | Recover the kind of the selected original argument on the requested side.
selectedArgument ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (i :: Nat) (cs :: List (I.Co (LocalScope g))) (want :: Ty) -> CoArgs sig g (I.forgetCos cs) as bs -> End as bs chosen -> Maybe (SynthKind sig g want)
selectedArgument _ _ _ _ _ [] _ CoArgsNil _ = Nothing
selectedArgument sig cr g wg Zero (c : _) want (CoArgsCons h _) LeftEnd = case coEnds sig g (I.forgetCo c) h of
    Is2 a _ -> eqTy a want >>=? \Refl -> nominalKind sig cr g wg c want h LeftEnd
selectedArgument sig cr g wg Zero (c : _) want (CoArgsCons h _) RightEnd = case coEnds sig g (I.forgetCo c) h of
    Is2 _ b -> eqTy b want >>=? \Refl -> nominalKind sig cr g wg c want h RightEnd
selectedArgument sig cr g wg (Succ i) (_ : cs) want (CoArgsCons _ hs) LeftEnd = selectedArgument sig cr g wg i cs want hs LeftEnd
selectedArgument sig cr g wg (Succ i) (_ : cs) want (CoArgsCons _ hs) RightEnd = selectedArgument sig cr g wg i cs want hs RightEnd

-- | These projections preserve the context of their source coercion.
data FamilySelection = FamilyNth Nat | FamilyFunction | FamilyArgument

-- | A family application has a lifted kind when its original finite arguments check.
sourceFamilyHead ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (co :: I.Co (LocalScope g)) (t :: Ty) -> End a b t -> Maybe (SynthKind sig g t)
sourceFamilyHead sig cr g wg co t side = case side of
    LeftEnd -> selectedFamilyHead sig cr g wg co t [] True
    RightEnd -> selectedFamilyHead sig cr g wg co t [] False

-- | Follow the selected side to its original equation input. Each call consumes a coercion node.
selectedFamilyHead ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (co :: I.Co (LocalScope g)) (t :: Ty) -> List FamilySelection -> Bool -> Maybe (SynthKind sig g t)
selectedFamilyHead sig cr g wg co t path left = case co of
    I.CoSym c -> selectedFamilyHead sig cr g wg c t path (not left)
    I.CoTrans c d -> if left then selectedFamilyHead sig cr g wg c t path left else selectedFamilyHead sig cr g wg d t path left
    I.CoNth i c -> selectedFamilyHead sig cr g wg c t (FamilyNth i : path) left
    I.CoAppL c -> selectedFamilyHead sig cr g wg c t (FamilyFunction : path) left
    I.CoAppR c -> selectedFamilyHead sig cr g wg c t (FamilyArgument : path) left
    I.CoCon _ cs -> selectedFamilyArg sig cr g wg cs t path left
    I.CoPro _ _ _ cs -> selectedFamilyArg sig cr g wg cs t path left
    I.CoApp c d -> case path of
        FamilyFunction : rest -> selectedFamilyHead sig cr g wg c t rest left
        FamilyArgument : rest -> selectedFamilyHead sig cr g wg d t rest left
        _ -> Nothing
    I.CoFamily f _ _ actual -> case (left, path) of
        (True, []) ->
            eqTy t (TFam f (I.forgetTys actual)) >>=? \Refl ->
                lookupDecl sig cr f >>=? \(Found decl l) -> case decl of
                    MkFamilyDecl ks _ _ -> checkFiniteKArgs (checksForTypes sig cr g wg actual) ks [] >>=? \ka -> Just (SynthKind KType (KFamily l ka))
                    _ -> Nothing
        _ -> Nothing
    _ -> Nothing

-- | A constructor projection selects its original argument. An application projection selects the last one.
selectedFamilyArg ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (cs :: List (I.Co (LocalScope g))) (t :: Ty) -> List FamilySelection -> Bool -> Maybe (SynthKind sig g t)
selectedFamilyArg sig cr g wg cs t path side = case cs of
    [] -> Nothing
    c : rest -> case path of
        FamilyNth Zero : ps -> selectedFamilyHead sig cr g wg c t ps side
        FamilyNth (Succ i) : ps -> selectedFamilyArg sig cr g wg rest t (FamilyNth i : ps) side
        FamilyArgument : ps -> case rest of
            [] -> selectedFamilyHead sig cr g wg c t ps side
            _ : _ -> selectedFamilyArg sig cr g wg rest t path side
        _ -> Nothing

-- | Recover the well-formedness of one endpoint of a kind coercion in @g@.
kcoWfKind ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (kco :: I.KCo (LocalScope g)) (k :: Kind) ->
    KCoHas sig g (I.forgetKCo kco) k1 k2 ->
    End k1 k2 k ->
    Maybe (WfKind sig g k)
kcoWfKind sig cr g wg (I.KCoRefl k) _ (KCRefl _) side = case sameEndpoint side of
    Refl -> wfFiniteKind sig cr g wg k
kcoWfKind sig cr g wg (I.KCoSym kc) k (KCSym d) LeftEnd = kcoWfKind sig cr g wg kc k d RightEnd
kcoWfKind sig cr g wg (I.KCoSym kc) k (KCSym d) RightEnd = kcoWfKind sig cr g wg kc k d LeftEnd
kcoWfKind sig cr g wg (I.KCoTrans a _) k (KCTrans da _) LeftEnd = kcoWfKind sig cr g wg a k da LeftEnd
kcoWfKind sig cr g wg (I.KCoTrans _ b) k (KCTrans _ db) RightEnd = kcoWfKind sig cr g wg b k db RightEnd
kcoWfKind _ _ _ _ (I.KCoTy _) _ (KCTy wk1 _ _) LeftEnd = Just wk1
kcoWfKind _ _ _ _ (I.KCoTy _) _ (KCTy _ wk2 _) RightEnd = Just wk2
kcoWfKind _ _ _ _ (I.KCoFunK _ _ _) _ (KCFun _ _ km1 _ _ wk1 _ wkb1 _ trk1 _ _) LeftEnd = Just (WfKFun km1 wk1 wkb1 trk1)
kcoWfKind sig _ g _ (I.KCoFunK _ kc1 kc2) _ (KCFun skt _ _ km2 d1 wk1 wk2 _ wkb2 _ trk2 d2) RightEnd = case kcoEnds sig g (I.forgetKCo kc1) d1 of
    Is2 k1a k2a -> case kcoEnds sig (EType k1a : g) (I.forgetKCo kc2) d2 of
        Is2 _ k2b -> Just (WfKFun km2 wk2 (adjustFunBodyWfKind sig g k1a k2a (I.forgetKCo kc1) k2b skt wk1 d1 wkb2) (typeRetKindAdjust k1a (I.forgetKCo kc1) k2b trk2))
kcoWfKind _ _ _ _ (I.KCoCoFun _ _ _) _ (KCCoFun kt1 ks1 _ _ wkb1 _ trk1 _ _ _ _ _) LeftEnd = Just (WfKCoFun kt1 ks1 wkb1 trk1)
kcoWfKind sig _ g _ (I.KCoCoFun e1 e2 kc) _ (KCCoFun _ _ kt2 ks2 _ wkb2 _ trk2 d1 d2 dk _) RightEnd = case coEnds sig g (I.forgetCo e1) d1 of
    Is2 t1 t2 -> case coEnds sig g (I.forgetCo e2) d2 of
        Is2 s1 s2 -> case kcoEnds sig (ECoer t1 s1 : g) (I.forgetKCo kc) dk of
            Is2 _ kb2 ->
                Just
                    ( WfKCoFun
                        kt2
                        ks2
                        (adjustCoFunBodyWfKind sig g t1 s1 t2 s2 (I.forgetCo e1) (I.forgetCo e2) kb2 d1 d2 wkb2)
                        (typeRetKindInstCo kb2 (CoTrans (CoTrans (shiftCo Zero (I.forgetCo e1)) (CoVar Zero)) (CoSym (shiftCo Zero (I.forgetCo e2)))) trk2)
                    )
kcoWfKind sig cr g wg (I.KCoAllDom r) _ (KCAllDom d) LeftEnd = case rcoEnds sig g (I.forgetRCo r) d of
    Is2 a _ -> (representationalKind sig cr g wg r a d LeftEnd >>=? \(SynthKind _ (KAll _ wk _)) -> Just wk) <|> kcoEnd sig lookupEntry (knownSignature cr) g (KCoAllDom (I.forgetRCo r)) (KCAllDom d) LeftEnd
kcoWfKind sig cr g wg (I.KCoAllDom r) _ (KCAllDom d) RightEnd = case rcoEnds sig g (I.forgetRCo r) d of
    Is2 _ b -> (representationalKind sig cr g wg r b d RightEnd >>=? \(SynthKind _ (KAll _ wk _)) -> Just wk) <|> kcoEnd sig lookupEntry (knownSignature cr) g (KCoAllDom (I.forgetRCo r)) (KCAllDom d) RightEnd

-- | A primitive representational declaration supplies both concrete kinds.
representationalKind ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (co :: I.RCo (LocalScope g)) (t :: Ty) ->
    RCoHas sig g (I.forgetRCo co) a b ->
    End a b t ->
    Maybe (SynthKind sig g t)
representationalKind sig cr g wg (I.RCoAll _ _ k c) _ (RCAll km wk d) LeftEnd = case rcoEnds sig (EType (I.forgetK k) : g) (I.forgetRCo c) d of
    Is2 y _ -> representationalAt sig cr (EType (I.forgetK k) : g) (ExtendCtx (TypeEntry wk) wg) c y KType d LeftEnd >>=? \kb -> Just (SynthKind KType (KAll km wk kb))
representationalKind sig cr g wg (I.RCoArr _ _ cpi c e) _ (RCArr km dp d h) LeftEnd = case (coEnds sig g (I.forgetCo cpi) dp, rcoEnds sig g (I.forgetRCo c) d, rcoEnds sig g (I.forgetRCo e) h) of
    (Is2 mp _, Is2 x _, Is2 y _) ->
        nominalAt sig cr g wg cpi mp (KTy TMultiplicity) dp LeftEnd >>=? \kmp ->
            representationalAt sig cr g wg c x KType d LeftEnd >>=? \ka -> case y of
                TPrim _ -> Just (SynthKind KType (KArrPrim km kmp ka))
                TSolo _ -> representationalAt sig cr g wg e y (KUnboxed LiftedSoloRep) h LeftEnd >>=? \(KSolo kf) -> Just (SynthKind KType (KArrSolo km kmp ka kf))
                _ -> representationalAt sig cr g wg e y KType h LeftEnd >>=? \kb -> Just (SynthKind KType (KArr km kmp ka kb))
representationalKind sig cr g wg (I.RCoCon d cs) _ (RCCon _ _ ds _ _) LeftEnd = constructorKind sig cr d >>=? \k -> representationArguments sig cr g wg cs ds (TCon d) k LeftEnd
representationalKind sig cr g wg (I.RCoAll _ _ k c) _ (RCAll km wk d) RightEnd = case rcoEnds sig (EType (I.forgetK k) : g) (I.forgetRCo c) d of
    Is2 _ y -> representationalAt sig cr (EType (I.forgetK k) : g) (ExtendCtx (TypeEntry wk) wg) c y KType d RightEnd >>=? \kb -> Just (SynthKind KType (KAll km wk kb))
representationalKind sig cr g wg (I.RCoArr _ _ cpi c e) _ (RCArr km dp d h) RightEnd = case (coEnds sig g (I.forgetCo cpi) dp, rcoEnds sig g (I.forgetRCo c) d, rcoEnds sig g (I.forgetRCo e) h) of
    (Is2 _ mp, Is2 _ x, Is2 _ y) ->
        nominalAt sig cr g wg cpi mp (KTy TMultiplicity) dp RightEnd >>=? \kmp ->
            representationalAt sig cr g wg c x KType d RightEnd >>=? \ka -> case y of
                TPrim _ -> Just (SynthKind KType (KArrPrim km kmp ka))
                TSolo _ -> representationalAt sig cr g wg e y (KUnboxed LiftedSoloRep) h RightEnd >>=? \(KSolo kf) -> Just (SynthKind KType (KArrSolo km kmp ka kf))
                _ -> representationalAt sig cr g wg e y KType h RightEnd >>=? \kb -> Just (SynthKind KType (KArr km kmp ka kb))
representationalKind sig cr g wg (I.RCoCon d cs) _ (RCCon _ _ ds _ _) RightEnd = constructorKind sig cr d >>=? \k -> representationArguments sig cr g wg cs ds (TCon d) k RightEnd
representationalKind sig cr g wg (I.RCoSym c) t (RCSym d) LeftEnd = representationalKind sig cr g wg c t d RightEnd
representationalKind sig cr g wg (I.RCoTrans c _) t (RCTrans d _) LeftEnd = representationalKind sig cr g wg c t d LeftEnd
representationalKind sig cr g wg (I.RCoSym c) t (RCSym d) RightEnd = representationalKind sig cr g wg c t d LeftEnd
representationalKind sig cr g wg (I.RCoTrans _ c) t (RCTrans _ d) RightEnd = representationalKind sig cr g wg c t d RightEnd
representationalKind sig cr g wg (I.RCoInst c x) _ (RCInst d kx) LeftEnd = case rcoEnds sig g (I.forgetRCo c) d of
    Is2 (TAll tm flag k body) _ -> representationalKind sig cr g wg c (TAll tm flag k body) d LeftEnd >>=? \outer -> Just (instKind sig g k body (I.forgetTy x) kx outer)
representationalKind sig cr g wg (I.RCoInst c x) _ (RCInst d kx) RightEnd = case rcoEnds sig g (I.forgetRCo c) d of
    Is2 _ (TAll tm flag k body) -> representationalKind sig cr g wg c (TAll tm flag k body) d RightEnd >>=? \outer -> Just (instKind sig g k body (I.forgetTy x) kx outer)
representationalKind sig cr g wg (I.RCoRefl raw) _ (RCRefl _) side = case sameEndpoint side of
    Refl -> synthFiniteKind sig cr g wg raw
representationalKind sig cr g wg (I.RCoSub co) t (RCSub dc) side = nominalKind sig cr g wg co t dc side
representationalKind _ _ _ _ (I.RCoSoloField _) _ (RCSoloField ka _ _) LeftEnd = Just (SynthKind KType ka)
representationalKind _ _ _ _ (I.RCoSoloField _) _ (RCSoloField _ kb _) RightEnd = Just (SynthKind KType kb)
representationalKind sig _ g wg (I.RCoVar _) t (RCVar l) LeftEnd = case lookupEntryWf sig g wg l of
    RepEntry ka _ -> Just (SynthKind KType ka)
    RepPrimEntry _ -> case t of TPrim p -> Just (SynthKind (KUnboxed (primRep p)) KPrim)
representationalKind sig _ g wg (I.RCoVar _) t (RCVar l) RightEnd = case lookupEntryWf sig g wg l of
    RepEntry _ kb -> Just (SynthKind KType kb)
    RepPrimEntry _ -> case t of TPrim p -> Just (SynthKind (KUnboxed (primRep p)) KPrim)
representationalKind sig cr g wg co t dc side = case co of
    I.RCoField j _ xs kos es c -> case dc of
        RCField d le re ld lc sl sa ok _ _ ->
            knownSignature cr >>=? \ws -> case rcoEnds sig g (I.forgetRCo c) d of
                Is2 src dst -> case side of
                    LeftEnd -> fromField sig g src src (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es) t ws le le ld lc sa ok (representationalKind sig cr g wg c src d LeftEnd)
                    RightEnd ->
                        rightField
                            sig
                            g
                            src
                            dst
                            (I.forgetTys xs)
                            (I.forgetRArgs kos)
                            (I.forgetEs es)
                            t
                            ws
                            le
                            re
                            ld
                            lc
                            sa
                            ok
                            (representationalKind sig cr g wg c src d LeftEnd)
                            (representationalKind sig cr g wg c dst d RightEnd)
                            (\(Is slots) (Is as) (Is bs) -> repProjection slots j (I.forgetRCo c) as bs (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es) d le re ld lc sl ok)
    _ -> case repEnd sig lookupEntry (knownSignature cr) g (I.forgetRCo co) dc side of
        Just k -> Just k
        Nothing -> fromRepDeclaration sig cr g wg co t dc side KType (\h -> Just (SynthKind KType h)) (canonical sig lookupEntry g t)

-- | Demand the argument at the domain of the function's checked kind.
applicationKind ::
    foreach (x :: Ty) ->
    Maybe (SynthKind sig g f) ->
    (foreach (k :: Kind) -> Maybe (HasKind sig g x k)) ->
    Maybe (SynthKind sig g (TApp f x))
applicationKind x (Just (SynthKind (KFun _ dom cod) hf)) atDomain =
    atDomain dom >>=? \ha ->
        typeRetKindDec cod >>=? \trk ->
            Just (SynthKind (substKind Zero (typeRepl x) cod) (KApp hf ha trk))
applicationKind _ _ _ = Nothing

-- | Demand a coercion argument in @relCtx g@ at the domain of a coercion-arrow kind.
coApplicationKind ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (co :: I.Co (LocalScope g)) ->
    Maybe (SynthKind sig g f) ->
    Maybe (SynthKind sig g (TCApp f (I.forgetCo co)))
coApplicationKind sig cr g wg co (Just (SynthKind (KCoFun t1 t2 cod) hf)) = case relCtxLength g of
    Refl ->
        coSynthFinite sig cr (relCtx g) (relWfCtx g wg) co >>=? \(CoSynth u1 u2 dco) ->
            eqTy t1 u1 >>=? \Refl ->
                eqTy t2 u2 >>=? \Refl ->
                    typeRetKindDec cod >>=? \trk ->
                        Just (SynthKind (substKind Zero (coerRepl (I.forgetCo co)) cod) (KCApp hf dco trk))
coApplicationKind _ _ _ _ _ _ = Nothing

fromNominalDeclaration ::
    forall a b z.
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (co :: I.Co (LocalScope g)) (t :: Ty) ->
    CoHas sig g (I.forgetCo co) a b ->
    End a b t ->
    foreach (k :: Kind) -> (HasKind sig g t k -> Maybe z) -> Maybe z -> Maybe z
fromNominalDeclaration sig cr g wg co t d LeftEnd k yes other = case nominalUses sig g (I.forgetCo co) d of
    Uses l _ -> withDeclaredKind sig cr g wg t l k yes other
fromNominalDeclaration sig cr g wg co t d RightEnd k yes other = case nominalUses sig g (I.forgetCo co) d of
    Uses _ r -> withDeclaredKind sig cr g wg t r k yes other

fromRepDeclaration ::
    forall a b z.
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (co :: I.RCo (LocalScope g)) (t :: Ty) ->
    RCoHas sig g (I.forgetRCo co) a b ->
    End a b t ->
    foreach (k :: Kind) -> (HasKind sig g t k -> Maybe z) -> Maybe z -> Maybe z
fromRepDeclaration sig cr g wg co t d LeftEnd k yes other = case reprUses sig g (I.forgetRCo co) d of
    Uses l _ -> withDeclaredKind sig cr g wg t l k yes other
fromRepDeclaration sig cr g wg co t d RightEnd k yes other = case reprUses sig g (I.forgetRCo co) d of
    Uses _ r -> withDeclaredKind sig cr g wg t r k yes other

-- | Check the selected constructor arguments at the domains supplied by their preceding arguments.
constructorArguments ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (cs :: List (I.Co (LocalScope g))) ->
    CoArgs sig g (I.forgetCos cs) as bs ->
    foreach (f :: Ty) -> SynthKind sig g f -> End as bs ts -> Maybe (SynthKind sig g (applyTyArgs f ts))
constructorArguments _ _ _ _ [] CoArgsNil _ k LeftEnd = Just k
constructorArguments _ _ _ _ [] CoArgsNil _ k RightEnd = Just k
constructorArguments sig cr g wg (c : cs) (CoArgsCons d ds) f k LeftEnd = case coEnds sig g (I.forgetCo c) d of
    Is2 a _ -> applicationKind a (Just k) (\dom -> nominalAt sig cr g wg c a dom d LeftEnd) >>=? \j -> constructorArguments sig cr g wg cs ds (TApp f a) j LeftEnd
constructorArguments sig cr g wg (c : cs) (CoArgsCons d ds) f k RightEnd = case coEnds sig g (I.forgetCo c) d of
    Is2 _ b -> applicationKind b (Just k) (\dom -> nominalAt sig cr g wg c b dom d RightEnd) >>=? \j -> constructorArguments sig cr g wg cs ds (TApp f b) j RightEnd

-- | Only the selected side of a phantom argument is required.
representationArguments ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (cs :: List (I.RArg (LocalScope g))) ->
    RCoArgs sig g (I.forgetRArgs cs) rs as bs ->
    foreach (f :: Ty) -> SynthKind sig g f -> End as bs ts -> Maybe (SynthKind sig g (applyTyArgs f ts))
representationArguments sig cr g wg operands evidence f k side = case operands of
    [] -> case evidence of
        RCoArgsNil -> case side of
            LeftEnd -> Just k
            RightEnd -> Just k
    arg : cs -> case arg of
        I.RANom c -> case evidence of
            RCoArgsNom d ds -> case side of
                LeftEnd -> case coEnds sig g (I.forgetCo c) d of
                    Is2 a _ -> applicationKind a (Just k) (\dom -> nominalAt sig cr g wg c a dom d LeftEnd) >>=? \next -> representationArguments sig cr g wg cs ds (TApp f a) next LeftEnd
                RightEnd -> case coEnds sig g (I.forgetCo c) d of
                    Is2 _ a -> applicationKind a (Just k) (\dom -> nominalAt sig cr g wg c a dom d RightEnd) >>=? \next -> representationArguments sig cr g wg cs ds (TApp f a) next RightEnd
        I.RARep c -> case evidence of
            RCoArgsRep d ds -> case side of
                LeftEnd -> case rcoEnds sig g (I.forgetRCo c) d of
                    Is2 a _ -> applicationKind a (Just k) (\dom -> representationalAt sig cr g wg c a dom d LeftEnd) >>=? \next -> representationArguments sig cr g wg cs ds (TApp f a) next LeftEnd
                RightEnd -> case rcoEnds sig g (I.forgetRCo c) d of
                    Is2 _ a -> applicationKind a (Just k) (\dom -> representationalAt sig cr g wg c a dom d RightEnd) >>=? \next -> representationArguments sig cr g wg cs ds (TApp f a) next RightEnd
        I.RAPhant l r -> case evidence of
            RCoArgsPhant ds -> case side of
                LeftEnd -> applicationKind (I.forgetTy l) (Just k) (\dom -> checkFiniteKind sig cr g wg l dom) >>=? \next -> representationArguments sig cr g wg cs ds (TApp f (I.forgetTy l)) next LeftEnd
                RightEnd -> applicationKind (I.forgetTy r) (Just k) (\dom -> checkFiniteKind sig cr g wg r dom) >>=? \next -> representationArguments sig cr g wg cs ds (TApp f (I.forgetTy r)) next RightEnd
        I.RASizeOrd _ -> Nothing
        I.RASizeSub _ -> Nothing

-- | The checked head of a rigid datatype application.
constructorKind :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (d :: Nat) -> Maybe (SynthKind sig g (TCon d))
constructorKind sig cr d =
    lookupDeclEntry sig cr d >>=? \(SigEntry _ ld rigid (Is k) _) ->
        rigid >>=? \Refl -> Just (SynthKind k (KCon ld))

-- | Match an inferred endpoint against its demanded kind.
atKind :: foreach (k :: Kind) -> Maybe (SynthKind sig g t) -> Maybe (HasKind sig g t k)
atKind k value = value >>=? \(SynthKind j h) -> eqKind k j >>=? \Refl -> Just h

-- | A promoted constructor uses the selected endpoints of its field coercions.
promotedFields ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (cs :: List (I.Co (LocalScope g))) (fts :: List Ty) (env :: List Arg) ->
    CoArgs sig g (I.forgetCos cs) as bs ->
    End as bs ts ->
    Maybe (KFields sig g ts fts env)
promotedFields _ _ _ _ [] [] _ CoArgsNil LeftEnd = Just KFieldsNil
promotedFields _ _ _ _ [] [] _ CoArgsNil RightEnd = Just KFieldsNil
promotedFields sig cr g wg (c : cs) (ft : fts) env (CoArgsCons d ds) LeftEnd = case coEnds sig g (I.forgetCo c) d of
    Is2 a _ ->
        nominalAt sig cr g wg c a (KTy (substParamsD Zero env ft)) d LeftEnd >>=? \ha ->
            promotedFields sig cr g wg cs fts (ArgTy a : env) ds LeftEnd >>=? \hs -> Just (KFieldsCons ha hs)
promotedFields sig cr g wg (c : cs) (ft : fts) env (CoArgsCons d ds) RightEnd = case coEnds sig g (I.forgetCo c) d of
    Is2 _ b ->
        nominalAt sig cr g wg c b (KTy (substParamsD Zero env ft)) d RightEnd >>=? \hb ->
            promotedFields sig cr g wg cs fts (ArgTy b : env) ds RightEnd >>=? \hs -> Just (KFieldsCons hb hs)
promotedFields _ _ _ _ _ _ _ _ _ = Nothing

promotedEnd ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (d :: Nat) (i :: Nat) (ts :: List (I.Ty (LocalScope g))) (cs :: List (I.Co (LocalScope g))) ->
    CoArgs sig g (I.forgetCos cs) as bs -> End as bs fs -> Maybe (SynthKind sig g (TPro d i (I.forgetTys ts) fs))
promotedEnd sig cr g wg d i ts cs ds side =
    lookupAlgEntry sig cr d >>=? \(FoundAlg _ ks cons ld alg ctbl) ->
        lookupConTable cons alg ctbl i >>=? \(Found (MkCon slots) lc) ->
            fieldsOfCheck slots >>=? \(ConFields _ fts fo) ->
                checkFiniteKArgs (checksForTypes sig cr g wg ts) ks [] >>=? \ka ->
                    promotedFields sig cr g wg cs fts (tyArgs (revTys (I.forgetTys ts))) ds side >>=? \kf ->
                        Just (SynthKind (KTy (tConApp d (I.forgetTys ts))) (KPro (LookupAlg ld alg) ka lc fo kf))

-- | Apply a checked function to one checked endpoint of a call argument.
callArgument :: foreach (e :: Expr) -> Synth sig g f -> Synth sig g e -> Maybe (Synth sig g (EApp f e))
callArgument _ (Synth (TArr _ _ _ a b) f) (Synth t x) = eqTy a t >>=? \Refl -> Just (Synth b (TyApp f x))
callArgument e (Synth (TPi _ _ _ a b) f) (Synth t x) = eqTy a t >>=? \Refl -> Just (Synth (instTm b e) (TyAppR f x))
callArgument _ _ _ = Nothing

callArguments ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (cs :: List (I.Co (LocalScope g))) ->
    CoArgs sig g (I.forgetCos cs) as bs ->
    foreach (f :: Expr) ->
    Synth sig (relCtx g) f ->
    End as bs args ->
    Maybe (Synth sig (relCtx g) (applyArgs f (unreflects args)))
callArguments _ _ _ _ [] CoArgsNil _ f LeftEnd = Just f
callArguments _ _ _ _ [] CoArgsNil _ f RightEnd = Just f
callArguments sig cr g wg (c : cs) (CoArgsCons d ds) f hf LeftEnd = case coEnds sig g (I.forgetCo c) d of
    Is2 a _ ->
        endTerm sig cr g wg c a d LeftEnd >>=? callArgument (unreflect a) hf >>=? \app ->
            callArguments sig cr g wg cs ds (EApp f (unreflect a)) app LeftEnd
callArguments sig cr g wg (c : cs) (CoArgsCons d ds) f hf RightEnd = case coEnds sig g (I.forgetCo c) d of
    Is2 _ b ->
        endTerm sig cr g wg c b d RightEnd >>=? callArgument (unreflect b) hf >>=? \app ->
            callArguments sig cr g wg cs ds (EApp f (unreflect b)) app RightEnd

-- | A typed term is the canonical unreflection of its reflected index.
reflectTerm :: foreach (sig :: Sig) (e :: Expr) -> Synth sig g e -> Maybe (Synth sig g (unreflect (reflect e)))
reflectTerm sig e (Synth t de) = case typedCanon sig e de of Refl -> Just (Synth t de)

-- | A term is its own type representation only when reflection preserves its syntax.
canonicalTermKind :: foreach (e :: Expr) -> Synth sig (relCtx g) e -> Maybe (SynthKind sig g (TTm e))
canonicalTermKind e (Synth a de) = eqTy (reflect e) (TTm e) >>=? \eq -> Just (SynthKind (KTy a) (KTm de eq))

-- | Reflect a checked term using the original finite arguments of its constructor.
reflectedKind ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (e :: I.Expr (LocalScope g)) -> HasType sig (relCtx g) (I.forgetE e) a -> Maybe (HasKind sig g (reflect (I.forgetE e)) (KTy a))
reflectedKind sig _ g _ (I.EVar x) de = case typeOfD sig (relCtx g) (EVar (finToNat x)) de of
    Is a -> atKind (KTy a) (kindFromEntry (lookupFinite g x))
reflectedKind sig cr g wg e@(I.ECon _ _ ts ord xs cs es) de@(TyCon ldAlg@(LookupAlg ld alg) lc _ oks) =
    case canonicalReflection (I.forgetE e) de of
        Just k -> Just k
        Nothing ->
            eqTys (I.forgetTys xs) [] >>=? \Refl ->
                eqRArgs (I.forgetRArgs cs) [] >>=? \Refl ->
                    isTrue (allTagTmLen ord (I.forgetEs es)) Refl >>=? \Refl ->
                        case lookupVal sig ld of
                            Is decl -> case alg of
                                AlgInd -> case decl of
                                    MkDecl ks cons -> case lookupVal cons lc of
                                        Is (MkCon slots) ->
                                            fieldsOfCheck slots >>=? \(ConFields _ _ fo) ->
                                                checkFiniteKArgs (checksForTypes sig cr g wg ts) ks [] >>=? \ka ->
                                                    reflectedFields sig cr g wg es (tyArgs (revTys (I.forgetTys ts))) fo oks >>=? \fs -> Just (KPro ldAlg ka lc fo fs)
                                AlgCo -> case decl of
                                    MkCoDecl ks cons -> case lookupVal cons lc of
                                        Is (MkCon slots) ->
                                            fieldsOfCheck slots >>=? \(ConFields _ _ fo) ->
                                                checkFiniteKArgs (checksForTypes sig cr g wg ts) ks [] >>=? \ka ->
                                                    reflectedFields sig cr g wg es (tyArgs (revTys (I.forgetTys ts))) fo oks >>=? \fs -> Just (KPro ldAlg ka lc fo fs)
reflectedKind _ _ _ _ e de = canonicalReflection (I.forgetE e) de

-- | Use an existing term derivation at its canonical embedded index.
canonicalReflection :: foreach (e :: Expr) -> HasType sig (relCtx g) e a -> Maybe (HasKind sig g (reflect e) (KTy a))
canonicalReflection e de = eqTy (reflect e) (TTm e) >>=? \Refl -> Just (KTm de Refl)

-- | Each promoted field uses its original term typing and its declared field type.
reflectedFields ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (es :: List (I.Expr (LocalScope g))) (env :: List Arg) ->
    FieldsOf slots mpis fts ->
    SlotsOk sig (relCtx g) slots [] [] (I.forgetEs es) env ->
    Maybe (KFields sig g (reflects (I.forgetEs es)) fts env)
reflectedFields _ _ _ _ [] _ FieldsOfNil SlotsNil = Just KFieldsNil
reflectedFields sig cr g wg (e : es) env (FieldsOfCons fs) (SlotsField d ds) =
    bindMaybeDep2 (reflectedKind sig cr g wg e d) (reflectedFields sig cr g wg es (ArgTy (reflect (I.forgetE e)) : env) fs ds) (\k ks -> Just (KFieldsCons k ks))
reflectedFields _ _ _ _ _ _ _ _ = Nothing

-- | Recover a call endpoint using its typed application spine or its original nullary head.
callKind ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (f :: I.Expr (LocalScope g)) (cs :: List (I.Co (LocalScope g))) (args :: List Ty) ->
    CoArgs sig g (I.forgetCos cs) as bs -> End as bs args -> Maybe (SynthKind sig g (reflect (applyArgs (I.forgetE f) (unreflects args))))
callKind sig cr g wg f [] [] CoArgsNil _ =
    synthRelevant sig cr g wg f >>=? \(Synth a de) ->
        reflectedKind sig cr g wg f de >>=? \k -> Just (SynthKind (KTy a) k)
callKind sig cr g wg f cs args ds side =
    synthRelevant sig cr g wg f >>=? \hf ->
        callArguments sig cr g wg cs ds (I.forgetE f) hf side >>=? \(Synth a de) ->
            canonicalReflection (applyArgs (I.forgetE f) (unreflects args)) de >>=? \k -> Just (SynthKind (KTy a) k)

-- | Type the coherence cast from the stored source kind and the child coercion.
coherentTerm ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (t :: I.Ty (LocalScope g)) (c :: I.Co (LocalScope g)) ->
    HasKind sig g (I.forgetTy t) (KTy a) ->
    CoHas sig g (I.forgetCo c) a b ->
    Maybe (Synth sig (relCtx g) (ECast (unreflect (I.forgetTy t)) (I.forgetCo c)))
coherentTerm sig cr g wg t c kt dc = case coEnds sig g (I.forgetCo c) dc of
    Is2 a b -> case relCtxLength g of
        Refl ->
            let de = unreflectTyping g (I.forgetTy t) kt
                scope = relWfCtx g wg
             in isTrue (sourceResultForm (unreflect (I.forgetTy t))) Refl >>=? \Refl ->
                    let lifted = relWkCo g dc
                     in Synth b <$> castIn a b (sourceRuntime sig (relCtx g) (unreflect (I.forgetTy t)) scope Refl de) de lifted (\k -> nominalAt sig cr (relCtx g) scope c b k lifted RightEnd)

-- | Synthesize the kind of @TCast t kco@ from the endpoints of @kco@.
tcastKindSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (t :: I.Ty (LocalScope g)) (k1 :: Kind) (k2 :: Kind) ->
    KCoHas sig g kco k1 k2 ->
    Maybe (SynthKind sig g (TCast (I.forgetTy t) kco))
tcastKindSynth sig cr g wg t k1@(KFun _ _ _) k2@(KFun _ _ _) dkco =
    checkFiniteKind sig cr g wg t k1 >>=? \dt ->
        Just (SynthKind k2 (KCast SHKFun dt dkco))
tcastKindSynth sig cr g wg t k1@(KCoFun _ _ _) k2@(KCoFun _ _ _) dkco =
    checkFiniteKind sig cr g wg t k1 >>=? \dt ->
        Just (SynthKind k2 (KCast SHKCoFun dt dkco))
tcastKindSynth _ _ _ _ _ _ _ _ = Nothing

-- | Check the kind of a type.
checkKind ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (t :: Ty) (k :: Kind) ->
    Maybe (HasKind sig g t k)
checkKind sig roles g t k = let cr = prepareRoles sig roles in validatedContext sig cr g >>=? \wg -> checkKindWithContext sig cr g wg t k

checkKindWithContext ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (t :: Ty) (k :: Kind) ->
    Maybe (HasKind sig g t k)
checkKindWithContext sig cr g wg t k =
    I.elaborateTy (lenCtx g) (lenCtx g) t >>=? \(I.ImageTy (Is scoped) Refl) ->
        checkFiniteKind sig cr g wg scoped k

{- Note [Check term indices against the expected kind]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A term index has kind KTy a. Reject other expected kinds before checking
its expression. An ill-formed family rule can put a cast by its own
axiom in the result. Synthesizing that cast before checking the expected
kind would call back into the same result. When the expected kind is
KTy a, compare the computed cast endpoint with a before kinding it.
-}

-- | Check the expected kind of a type in its existing scope.
checkFiniteKind :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (t :: I.Ty (LocalScope g)) (k :: Kind) -> Maybe (HasKind sig g (I.forgetTy t) k)
checkFiniteKind sig cr g wg (I.TTm e) k = case k of
    KTy a -> case relCtxLength g of
        Refl ->
            checkFinite sig cr (relCtx g) (relWfCtx g wg) e a >>=? \de ->
                eqTy (reflect (I.forgetE e)) (TTm (I.forgetE e)) >>=? \eq -> Just (KTm de eq)
    _ -> Nothing
checkFiniteKind sig cr g wg t k =
    synthFiniteKind sig cr g wg t >>=? \(SynthKind k' hk) ->
        eqKind k k' >>=? \Refl -> Just hk

-- | Check the arguments of a datatype against its parameter telescope.
checkKArgs ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (ts :: List Ty) (ks :: List Kind) (env :: List Ty) ->
    Maybe (KArgs sig g ts ks env)
checkKArgs sig cr g wg ts ks env =
    I.elaborateTys (lenCtx g) (lenCtx g) ts >>=? \(I.ImageTys (Is trees) Refl) ->
        checkFiniteKArgs (checksForTypes sig cr g wg trees) ks env

-- | Check type arguments at the kinds instantiated by the preceding arguments.
checkFiniteKArgs :: TypeChecks sig g ts -> foreach (ks :: List Kind) (env :: List Ty) -> Maybe (KArgs sig g ts ks env)
checkFiniteKArgs NoTypeChecks [] _ = Just KArgsNil
checkFiniteKArgs (CheckType (Is t) atKind rest) (k : ks) env =
    bindMaybeDep2 (atKind (substParamsKind env k)) (checkFiniteKArgs rest ks (t : env)) (\kt ka -> Just (KArgsCons kt ka))
checkFiniteKArgs _ _ _ = Nothing

-- | Check each promoted constructor field at its declared value kind.
checkFiniteKFields :: TypeChecks sig g fs -> foreach (fts :: List Ty) (env :: List Arg) -> Maybe (KFields sig g fs fts env)
checkFiniteKFields NoTypeChecks [] _ = Just KFieldsNil
checkFiniteKFields (CheckType (Is f) atKind rest) (ft : fts) env =
    bindMaybeDep2 (atKind (KTy (substParamsD Zero env ft))) (checkFiniteKFields rest fts (ArgTy f : env)) (\kf ks -> Just (KFieldsCons kf ks))
checkFiniteKFields _ _ _ = Nothing

-- | Capture each finite type child before traversing the declaration's telescope.
checksForTypes ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (ts :: List (I.Ty (LocalScope g))) -> TypeChecks sig g (I.forgetTys ts)
checksForTypes _ _ _ _ [] = NoTypeChecks
checksForTypes sig cr g wg (t : ts) =
    CheckType (Is (I.forgetTy t)) (\k -> checkFiniteKind sig cr g wg t k) (checksForTypes sig cr g wg ts)

-- | An expression after one step in context @g@, with the derivation of the step.
data Stepped (sig :: Sig) (g :: List Entry) (e :: Expr) where
    Stepped :: foreach (e' :: Expr) -> Step sig g e e' -> Stepped sig g e

-- | Choose the ordinary fallback only when this endpoint has no declaration request.
withDeclaredKind :: forall a. foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (t :: Ty) -> Maybe (Use sig g t) -> foreach (k :: Kind) -> (HasKind sig g t k -> Maybe a) -> Maybe a -> Maybe a
withDeclaredKind sig (DuringValidation _ (Resolver resolve) facts) g wg t (Just use) k success _ =
    case independent of
        Just (SynthKind j h) -> eqKind j k >>=? \Refl -> success h
        Nothing ->
            resolveUse sig g facts (\p whole -> resolve p g wg whole KType) use >>=? \(SynthKind j h) ->
                eqKind j k >>=? \Refl -> success h
  where
    independent = if projectedUse use then canonical sig lookupEntry g t else Nothing
withDeclaredKind _ _ _ _ _ _ _ _ fallback = fallback

-- | Check that every strict constructor field contains a bare literal.
fieldsReady :: foreach (ord :: List SlotTag) (es :: List Expr) -> Maybe (FieldsReady ELit ord es)
fieldsReady ord es = case scanFields onlyLiteral ord es of
    Just (AllReady ready) -> Just ready
    _ -> Nothing
  where
    onlyLiteral :: foreach (e :: Expr) -> Maybe (Observation ELit (PrimFieldReduction [] []) e)
    onlyLiteral (ELit l) = Just (Observed (Is l))
    onlyLiteral _ = Nothing

-- | Scan constructor fields in strict evaluation order without coercion premises.
scanPureFields ::
    foreach (sig :: Sig) (ord :: List SlotTag) (es :: List Expr) ->
    Maybe (FieldProgress ELit (PrimFieldReduction sig []) ord es)
scanPureFields _ [] [] = Just (AllReady ReadyEnd)
scanPureFields _ [] (_ : _) = Nothing
scanPureFields sig (TagTy : ord) es = scanPureFields sig ord es >>=? \res -> Just (skipErased EraseTy res)
scanPureFields sig (TagTyK : ord) es = scanPureFields sig ord es >>=? \res -> Just (skipErased EraseTyK res)
scanPureFields sig (TagTyArr : ord) es = scanPureFields sig ord es >>=? \res -> Just (skipErased EraseTyArr res)
scanPureFields sig (TagCo : ord) es = scanPureFields sig ord es >>=? \res -> Just (skipErased EraseCo res)
scanPureFields sig (TagTm : ord) (e : es) = scanPureFields sig ord es >>=? \res -> Just (skipLazy e LazyTm res)
scanPureFields sig (TagPrim : ord) (e : es) = case e of
    ELit l -> scanPureFields sig ord es >>=? \res -> Just (skipLiteral l e Refl res)
    _ -> stepPure sig e >>=? \(Stepped v st) -> Just (NextField (Is (v : es)) (FieldHere (FieldReduces st)))
scanPureFields _ (TagTm : _) [] = Nothing
scanPureFields _ (TagPrim : _) [] = Nothing

-- | Recognize premise-free values polymorphically in any context @g@.
valuePure :: forall g. foreach (sig :: Sig) (e :: Expr) -> Maybe (Value sig g e)
valuePure _ (EMatch _) = Just VMatch
valuePure _ EMultOne = Just VMultOne
valuePure _ EMultMany = Just VMultMany
valuePure _ (EMultMul _ _) = Just VMultMul
valuePure _ ESize0 = Just VSize0
valuePure _ (ESizeUp _) = Just VSizeUp
valuePure _ (ESizeMax _ _) = Just VSizeMax
valuePure _ (ESizeFin _) = Just VSizeFin
valuePure _ ESizeInfty = Just VSizeInfty
valuePure _ (ELam _ _ _ _) = Just VLam
valuePure _ (ELamR _ _ _ _ _) = Just VLamR
valuePure _ (ETLam _ _ _) = Just VTLam
valuePure _ (ECoLam _ _ _) = Just VCoLam
valuePure _ (ECoLamR _ _ _) = Just VCoLamR
valuePure _ (ESizeOrdLam _ _) = Just VSizeOrdLam
valuePure _ (ESizeSubLam _ _ _) = Just VSizeSubLam
valuePure _ (EDelay _ _ _ _) = Just VDelay
valuePure sig (ECoerceSize v sc) = isTrue (isAtomSizeSub sc) Refl >>=? \eq -> valuePure sig v >>=? \vv -> Just (VCoerceSize eq vv)
valuePure _ (ECon _ _ _ ord _ _ es) = VCon <$> fieldsReady ord es
valuePure _ (ESolo _) = Just VSolo
valuePure _ (ELit _) = Just VLit
valuePure sig (ECastR v rco) = castRValPure sig v rco >>=? \cv -> Just (VCastR cv)
valuePure sig (EPack _ _ payload) = valuePure sig payload >>=? \vp -> Just (VPack vp)
valuePure sig (ESubMult v sc) = isTrue (isAtomSubMult sc) Refl >>=? \eq -> valuePure sig v >>=? \vv -> Just (VSubMult eq vv)
valuePure _ _ = Nothing

-- | Premise-free representational-cast values polymorphically in any context @g@.
castRValPure :: forall g. foreach (sig :: Sig) (v :: Expr) (rco :: RCo) -> Maybe (CastRValue sig g v rco)
castRValPure _ (EMatch _) _ = Just CRVMatch
castRValPure _ EMultOne _ = Just CRVMultOne
castRValPure _ EMultMany _ = Just CRVMultMany
castRValPure _ (EMultMul _ _) _ = Just CRVMultMul
castRValPure _ ESize0 _ = Just CRVSize0
castRValPure _ (ESizeUp _) _ = Just CRVSizeUp
castRValPure _ (ESizeMax _ _) _ = Just CRVSizeMax
castRValPure _ (ESizeFin _) _ = Just CRVSizeFin
castRValPure _ ESizeInfty _ = Just CRVSizeInfty
castRValPure _ (ESolo _) _ = Just CRVSolo
castRValPure _ (ELit _) _ = Just CRVLit
castRValPure _ (ELam _ _ _ _) _ = Just (CRVLam LVLam)
castRValPure _ (ELamR _ _ _ _ _) _ = Just (CRVLam LVLamR)
castRValPure _ (ETLam _ _ _) _ = Just (CRVLam LVTLam)
castRValPure _ (ECoLam _ _ _) _ = Just (CRVLam LVCoLam)
castRValPure _ (ECoLamR _ _ _) _ = Just (CRVLam LVCoLamR)
castRValPure _ (ESizeOrdLam _ _) _ = Just (CRVLam LVSizeOrdLam)
castRValPure _ (ESizeSubLam _ _ _) _ = Just (CRVLam LVSizeSubLam)
castRValPure _ (EDelay _ _ _ _) _ = Just CRVDelay
castRValPure sig (ECoerceSize v sc) _ = isTrue (isAtomSizeSub sc) Refl >>=? \eq -> valuePure sig v >>=? \vv -> Just (CRVCoerceSize eq vv)
castRValPure sig (EPack _ _ payload) _ = valuePure sig payload >>=? \vp -> Just (CRVPack vp)
castRValPure sig (ESubMult v sc) _ = isTrue (isAtomSubMult sc) Refl >>=? \eq -> valuePure sig v >>=? \vv -> Just (CRVSubMult eq vv)
castRValPure _ _ _ = Nothing

-- | Decide whether a sub-multiplicity coercion is an atomic term-function coercion.
funSubMultDec :: foreach (sc :: SubMultCo) -> Maybe (FunSubMult sc)
funSubMultDec (SMCoOne _ _ _ _ _) = Just FSMOne
funSubMultDec (SMCoArr _ _ _ _ _) = Just FSMArr
funSubMultDec (SMCoPi _ _ _ _ _) = Just FSMPi
funSubMultDec _ = Nothing

{- | Premise-free single-step reduction on raw syntax. Rules that require a
coercion typing premise use 'stepOf' or 'stepOfIn'.
-}
stepPure :: foreach (sig :: Sig) (e :: Expr) -> Maybe (Stepped sig [] e)
stepPure _ (EMatch _) = Nothing
stepPure _ EMultOne = Nothing
stepPure _ EMultMany = Nothing
stepPure _ (EMultMul _ _) = Nothing
stepPure _ ESize0 = Nothing
stepPure _ (ESizeUp _) = Nothing
stepPure _ (ESizeMax _ _) = Nothing
stepPure _ (ESizeFin _) = Nothing
stepPure _ ESizeInfty = Nothing
stepPure _ (ELit _) = Nothing
stepPure _ (ESolo _) = Nothing
stepPure _ (EApp (ELam _ _ _ b) x) = Just (Stepped (substE Zero (termRepl x) b) SBeta)
stepPure _ (EApp (ELamR _ _ _ _ b) x) = Just (Stepped (substE Zero (termRepl x) b) SBetaR)
stepPure sig (EApp f@(ESubMult v sc) x) = case sc of
    SMCoOne _ _ _ _ _ -> case valuePure sig v of
        Just vv -> Just (Stepped (EApp v x) (SSubMultAppOne vv))
        Nothing -> stepPure sig f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' x) (SAppL st))
    SMCoArr _ _ _ sc1 sc2 -> case valuePure sig v of
        Just vv -> Just (Stepped (ESubMult (EApp v (ESubMult x sc1)) sc2) (SSubMultAppArr vv))
        Nothing -> stepPure sig f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' x) (SAppL st))
    SMCoPi _ _ _ _ scb -> case valuePure sig v of
        Just vv -> Just (Stepped (ESubMult (EApp v x) (substSubMultCo Zero (termRepl x) scb)) (SSubMultAppPi vv))
        Nothing -> stepPure sig f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' x) (SAppL st))
    _ -> stepPure sig f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' x) (SAppL st))
stepPure _ (EApp (ECastR (ELam tm mp a b) rco) x) =
    Just (Stepped (ECastR (EApp (ELam tm mp a b) (ECastR x (RCoSym (RCoFunDom rco)))) (RCoFunInst rco x)) SPushRApp)
stepPure _ (EApp (ECastR (ELamR tm vis mp a b) rco) x) =
    Just (Stepped (ECastR (EApp (ELamR tm vis mp a b) (ECastR x (RCoSym (RCoFunDom rco)))) (RCoFunInst rco x)) SPushRAppR)
stepPure sig (EApp f@(ECastR (ESubMult v sc) rco) x) = case (funSubMultDec sc, valuePure sig v) of
    (Just fsm, Just vv) ->
        Just (Stepped (ECastR (EApp (ESubMult v sc) (ECastR x (RCoSym (RCoFunDom rco)))) (RCoFunInst rco x)) (SPushRAppSM fsm vv))
    _ -> stepPure sig f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' x) (SAppL st))
stepPure sig (EApp f@(ECastR (ECoerceSize v (SubFun tm mf mp s1 s2)) rco) x) = case valuePure sig v of
    Just vv -> Just (Stepped (ECastR (EApp (ECoerceSize v (SubFun tm mf mp s1 s2)) (ECastR x (RCoSym (RCoFunDom rco)))) (RCoFunInst rco x)) (SPushRAppCS vv))
    Nothing -> stepPure sig f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' x) (SAppL st))
stepPure sig (EApp f@(ECoerceSize v (SubFun _ _ _ s1 s2)) x) = case valuePure sig v of
    Just vv -> Just (Stepped (ECoerceSize (EApp v (ECoerceSize x s1)) s2) (SCoerceSizeAppFun vv))
    Nothing -> stepPure sig f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' x) (SAppL st))
stepPure sig (EApp f x) = stepPure sig f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' x) (SAppL st))
stepPure _ (ETApp (ETLam _ _ b) t) = Just (Stepped (substE Zero (typeRepl t) b) STBeta)
stepPure sig (ETApp e@(ESubMult v (SMCoAll _ _ _ sc)) t) = case valuePure sig v of
    Just vv -> Just (Stepped (ESubMult (ETApp v t) (substSubMultCo Zero (typeRepl t) sc)) (SSubMultTApp vv))
    Nothing -> stepPure sig e >>=? \(Stepped e' st) -> Just (Stepped (ETApp e' t) (STAppL st))
stepPure sig (ETApp e t) = stepPure sig e >>=? \(Stepped e' st) -> Just (Stepped (ETApp e' t) (STAppL st))
stepPure _ (ECoApp (ECoLam _ _ b) co) = Just (Stepped (substE Zero (coerRepl co) b) SCoBeta)
stepPure _ (ECoAppR (ECoLamR _ _ b) co) = Just (Stepped (substE Zero (repRepl co) b) SCoBetaR)
stepPure _ (ECoApp (ECastR (ECoLam t1 t2 b) rco) co) =
    Just
        ( Stepped
            (ECastR (ECoApp (ECoLam t1 t2 b) (CoTrans (CoCoArrL rco) (CoTrans co (CoSym (CoCoArrR rco))))) (RCoCoInst rco co))
            SPushRCoApp
        )
stepPure _ (ECoAppR (ECastR (ECoLamR t1 t2 b) rco) co) =
    Just
        ( Stepped
            (ECastR (ECoAppR (ECoLamR t1 t2 b) (RCoTrans (RCoRCoArrL rco) (RCoTrans co (RCoSym (RCoRCoArrR rco))))) (RCoRCoInst rco co))
            SPushRCoAppR
        )
stepPure sig (ECoApp f co) = stepPure sig f >>=? \(Stepped f' st) -> Just (Stepped (ECoApp f' co) (SCoAppL st))
stepPure sig (ECoAppR f co) = stepPure sig f >>=? \(Stepped f' st) -> Just (Stepped (ECoAppR f' co) (SCoAppLR st))
stepPure _ (ESubMult e (SMCoRefl _)) = Just (Stepped e SSubMultRefl)
stepPure _ (ESubMult e (SMCoTrans c1 c2)) = Just (Stepped (ESubMult (ESubMult e c1) c2) SSubMultTrans)
stepPure sig (ESubMult e sc) = isTrue (isAtomSubMult sc) Refl >>=? \eq -> stepPure sig e >>=? \(Stepped e' st) -> Just (Stepped (ESubMult e' sc) (SSubMultCong eq st))
stepPure _ (ECast (EMatch m) co) = Just (Stepped (ECastR (EMatch m) (RCoSub co)) SCastMatch)
stepPure _ (ECast EMultOne co) = Just (Stepped (ECastR EMultOne (RCoSub co)) SCastMultOne)
stepPure _ (ECast EMultMany co) = Just (Stepped (ECastR EMultMany (RCoSub co)) SCastMultMany)
stepPure _ (ECast (EMultMul p q) co) = Just (Stepped (ECastR (EMultMul p q) (RCoSub co)) SCastMultMul)
stepPure _ (ECast ESize0 co) = Just (Stepped (ECastR ESize0 (RCoSub co)) SCastSize0)
stepPure _ (ECast (ESizeUp i) co) = Just (Stepped (ECastR (ESizeUp i) (RCoSub co)) SCastSizeUp)
stepPure _ (ECast (ESizeMax i j) co) = Just (Stepped (ECastR (ESizeMax i j) (RCoSub co)) SCastSizeMax)
stepPure _ (ECast (ESizeFin i) co) = Just (Stepped (ECastR (ESizeFin i) (RCoSub co)) SCastSizeFin)
stepPure _ (ECast ESizeInfty co) = Just (Stepped (ECastR ESizeInfty (RCoSub co)) SCastSizeInfty)
stepPure _ (ECast (ELit l) co) = Just (Stepped (ECastR (ELit l) (RCoSub co)) SCastLit)
stepPure _ (ECast (ESolo l) co) = Just (Stepped (ECastR (ESolo l) (RCoSub co)) SCastSolo)
stepPure _ (ECast (ELam tm mp a b) co) = Just (Stepped (ECastR (ELam tm mp a b) (RCoSub co)) (SCastLam LVLam))
stepPure _ (ECast (ELamR tm vis mp a b) co) = Just (Stepped (ECastR (ELamR tm vis mp a b) (RCoSub co)) (SCastLam LVLamR))
stepPure _ (ECast (ETLam tm k b) co) = Just (Stepped (ECastR (ETLam tm k b) (RCoSub co)) (SCastLam LVTLam))
stepPure _ (ECast (ECoLam t1 t2 b) co) = Just (Stepped (ECastR (ECoLam t1 t2 b) (RCoSub co)) (SCastLam LVCoLam))
stepPure _ (ECast (ECoLamR t1 t2 b) co) = Just (Stepped (ECastR (ECoLamR t1 t2 b) (RCoSub co)) (SCastLam LVCoLamR))
stepPure _ (ECast (ESizeOrdLam p b) co) = Just (Stepped (ECastR (ESizeOrdLam p b) (RCoSub co)) (SCastLam LVSizeOrdLam))
stepPure _ (ECast (ESizeSubLam a b e) co) = Just (Stepped (ECastR (ESizeSubLam a b e) (RCoSub co)) (SCastLam LVSizeSubLam))
stepPure _ (ECast (EDelay s i f b) co) = Just (Stepped (ECastR (EDelay s i f b) (RCoSub co)) SCastDelay)
stepPure sig (ECast e@(ECoerceSize v sc) co) = case (isTrue (isAtomSizeSub sc) Refl, valuePure sig v) of
    (Just eq, Just vv) -> Just (Stepped (ECastR (ECoerceSize v sc) (RCoSub co)) (SCastCoerceSize eq vv))
    _ -> stepPure sig e >>=? \(Stepped e' st) -> Just (Stepped (ECast e' co) (SCastCong Refl st))
stepPure sig (ECast (EPack schema w payload) co) = case valuePure sig payload of
    Just vp -> Just (Stepped (ECastR (EPack schema w payload) (RCoSub co)) (SCastPack vp))
    Nothing -> stepPure sig payload >>=? \(Stepped e' st) -> Just (Stepped (ECast (EPack schema w e') co) (SCastCong Refl (SPackCong st)))
stepPure sig (ECast e@(ESubMult v sc) co) = case (isTrue (isAtomSubMult sc) Refl, valuePure sig v) of
    (Just eq, Just vv) -> Just (Stepped (ECastR (ESubMult v sc) (RCoSub co)) (SCastSubMult eq vv))
    _ -> stepPure sig e >>=? \(Stepped e' st) -> Just (Stepped (ECast e' co) (SCastCong Refl st))
stepPure _ (ECast (ECast v c1) c2) = Just (Stepped (ECast v (CoTrans c1 c2)) SCastTrans)
stepPure _ (ECast (ECastR v rco) co) = Just (Stepped (ECastR v (RCoTrans rco (RCoSub co))) SCastNomR)
stepPure sig (ECast (ECon d j ts ord xs kos es) co) =
    scanPureFields sig ord es >>=? \case
        AllReady _ -> Nothing
        NextField (Is fs) st -> Just (Stepped (ECast (ECon d j ts ord xs kos fs) co) (SCastCong Refl (SConField st)))
stepPure sig (ECast e co) = isCastNot e >>=? \eq -> stepPure sig e >>=? \(Stepped e' st) -> Just (Stepped (ECast e' co) (SCastCong eq st))
stepPure sig (ECastR (ECon d j ts ord xs kos es) rco) =
    scanPureFields sig ord es >>=? \case
        AllReady _ -> Nothing
        NextField (Is fs) st -> Just (Stepped (ECastR (ECon d j ts ord xs kos fs) rco) (SCastRCong Refl (SConField st)))
stepPure _ (ECastR (ECast v c1) r2) = Just (Stepped (ECastR v (RCoTrans (RCoSub c1) r2)) SCastRNom)
stepPure _ (ECastR (ECastR v r1) r2) = Just (Stepped (ECastR v (RCoTrans r1 r2)) SCastRTrans)
stepPure sig (ECastR e rco) = isCastNot e >>=? \eq -> stepPure sig e >>=? \(Stepped e' st) -> Just (Stepped (ECastR e' rco) (SCastRCong eq st))
stepPure _ (ECaseMatch (EMatch Matchable) _ m _) = Just (Stepped m SCaseMatchM)
stepPure _ (ECaseMatch (EMatch Unmatchable) _ _ u) = Just (Stepped u SCaseMatchU)
stepPure _ (ECaseMatch (ECastR (EMatch Matchable) _) _ m _) = Just (Stepped m SCaseMatchCastM)
stepPure _ (ECaseMatch (ECastR (EMatch Unmatchable) _) _ _ u) = Just (Stepped u SCaseMatchCastU)
stepPure sig (ECaseMatch e r m u) = stepPure sig e >>=? \(Stepped e' st) -> Just (Stepped (ECaseMatch e' r m u) (SCaseMatchScrut st))
stepPure _ (ECaseSolo (ESolo e) arm) = Just (Stepped (EApp arm e) SCaseSolo)
stepPure sig (ECaseSolo e arm) =
    stepPure sig e >>=? \(Stepped e' st) -> Just (Stepped (ECaseSolo e' arm) (SCaseSoloScrut st))
stepPure _ (EIntAdd w (ELit (LInt a)) (ELit (LInt b))) = Just (Stepped (ELit (LInt (addMachineInt w a b))) SIntAddValues)
stepPure sig (EIntAdd w (ELit (LInt a)) b) =
    stepPure sig b >>=? \(Stepped b' s) -> Just (Stepped (EIntAdd w (ELit (LInt a)) b') (SIntAddRight (FieldReduces s)))
stepPure sig (EIntAdd w a b) =
    stepPure sig a >>=? \(Stepped a' s) -> Just (Stepped (EIntAdd w a' b) (SIntAddLeft (FieldReduces s)))
stepPure _ (ECaseLit (ELit l) _ keys alts def) = Just (Stepped (substE Zero (termRepl (ELit l)) (branchAt (findLit l keys) alts def)) SLitCase)
stepPure sig (ECaseLit e r keys alts def) = stepPure sig e >>=? \(Stepped e' st) -> Just (Stepped (ECaseLit e' r keys alts def) (SCaseLitScrut st))
stepPure sig (ECase q (ECon d i ts ord xs kos es) r alts) =
    scanPureFields sig ord es >>=? \case
        AllReady ready -> lookupAt alts i >>=? \(Found alt la) -> Just (Stepped (applyOrd ord alt xs kos es) (SCase ready la))
        NextField (Is fs) st -> Just (Stepped (ECase q (ECon d i ts ord xs kos fs) r alts) (SCaseScrut (SConField st)))
stepPure sig (ECase q e r alts) = stepPure sig e >>=? \(Stepped e' st) -> Just (Stepped (ECase q e' r alts) (SCaseScrut st))
stepPure sig (ECaseR q i e@(ECon d j ts ord [] [] es) co r alts) =
    scanPureFields sig ord es >>=? \case
        AllReady ready -> lookupAt alts j >>=? \(Found alt la) -> Just (Stepped (ECoApp (applyOrd ord alt [] [] es) co) (SCaseR ready la))
        NextField (Is fs) st ->
            let e' = ECon d j ts ord [] [] fs
             in Just (Stepped (ECaseR q i e' (CoTrans co (CoStep e e')) r alts) (SCaseRScrut (SConField st)))
stepPure sig (ECaseR q i e co r alts) =
    stepPure sig e >>=? \(Stepped e' st) -> Just (Stepped (ECaseR q i e' (CoTrans co (CoStep e e')) r alts) (SCaseRScrut st))
stepPure sig (EPack schema w payload) =
    stepPure sig payload >>=? \(Stepped e' st) -> Just (Stepped (EPack schema w e') (SPackCong st))
stepPure _ (EUnpack _ schema@(TExists _ k _) p _ body) = typeRetKindDec k >>=? \trk -> Just (Stepped (openPackBody (THidden p) (EPrivateField schema p p) body) (SUnpack trk))
stepPure _ (EUnpack _ _ _ _ _) = Nothing
stepPure sig (EPrivateField schema orig cur) = case valuePure sig cur of
    Nothing -> stepPure sig cur >>=? \(Stepped q st) -> Just (Stepped (EPrivateField schema orig q) (SSuspendScrut st))
    Just (VPack v) -> case schema of
        TExists _ k b ->
            typeRetKindDec k >>=? \trk -> case cur of
                EPack _ w field -> Just (Stepped (ECastR field (RCoReplay (instTy b w) (instTy b (THidden orig)) orig cur)) (SSuspendPack trk v))
        _ -> Nothing
    Just (VCastR (CRVPack v)) -> case schema of
        TExists _ k b ->
            typeRetKindDec k >>=? \trk -> case cur of
                ECastR (EPack source w field) gamma -> case source of
                    TExists f k1 b1 ->
                        sameKindTagDec k1 k >>=? \tags -> case pushedParts f k1 b1 k b w field gamma of
                            Is2 w2 e2 -> Just (Stepped (ECastR e2 (RCoReplay (instTy b w2) (instTy b (THidden orig)) orig cur)) (SSuspendCast trk v tags))
                    _ -> Nothing
        _ -> Nothing
    Just _ -> Nothing
stepPure sig (EObservedCase schema orig cur r arms) = case valuePure sig cur of
    Just (VPack v) -> case cur of EPack _ w e -> Just (Stepped (ECase TMultMany e r (openPackArms w (EObservedField schema orig cur) arms)) (SObservedPack v))
    Just (VCastR (CRVPack v)) -> case schema of
        TExists _ k2 b2 -> case cur of
            ECastR (EPack source w e) gamma -> case source of
                TExists f k1 b1 ->
                    sameKindTagDec k1 k2 >>=? \tags -> case pushedParts f k1 b1 k2 b2 w e gamma of
                        Is2 w2 e2 -> Just (Stepped (ECase TMultMany e2 r (openPackArms w2 (EObservedField schema orig cur) arms)) (SObservedCast v tags))
                _ -> Nothing
        _ -> Nothing
    Just _ -> Nothing
    Nothing -> stepPure sig cur >>=? \(Stepped q st) -> Just (Stepped (EObservedCase schema orig q r arms) (SObservedScrut st))
stepPure sig (EObservedField schema cur end) = case valuePure sig cur of
    Just (VPack v) -> case cur of EPack _ _ e -> Just (Stepped e (SObservedFieldPack v))
    Just (VCastR (CRVPack v)) -> case schema of
        TExists _ k2 b2 -> case cur of
            ECastR (EPack source w e) gamma -> case source of
                TExists f k1 b1 ->
                    sameKindTagDec k1 k2 >>=? \tags -> case pushedParts f k1 b1 k2 b2 w e gamma of
                        Is2 _ e2 -> Just (Stepped e2 (SObservedFieldCast v tags))
                _ -> Nothing
        _ -> Nothing
    Just _ -> Nothing
    Nothing -> stepPure sig cur >>=? \(Stepped q st) -> Just (Stepped (EObservedField schema q end) (SObservedFieldScrut st))
stepPure sig (EUnpackNested schema p r arms) = case valuePure sig p of
    Just (VPack v) -> case schema of
        TExists _ _ inner -> case p of EPack _ w e -> Just (Stepped (EUnpackCase (instTy inner w) e r (substEs (Succ Zero) (shiftRepl Zero (typeRepl w)) arms)) (SNestedPack v))
        _ -> Nothing
    Just (VCastR (CRVPack v)) -> case schema of
        TExists _ k2 b2 -> case p of
            ECastR (EPack source w e) co -> case source of
                TExists f k1 b1 ->
                    sameKindTagDec k1 k2 >>=? \tags -> case pushedParts f k1 b1 k2 b2 w e co of
                        Is2 w2 e2 -> Just (Stepped (EUnpackCase (instTy b2 w2) e2 r (substEs (Succ Zero) (shiftRepl Zero (typeRepl w2)) arms)) (SNestedCast v tags))
                _ -> Nothing
        _ -> Nothing
    Just _ -> Nothing
    Nothing -> stepPure sig p >>=? \(Stepped p' st) -> Just (Stepped (EUnpackNested schema p' r arms) (SNestedScrut st))
stepPure sig (EUnpackCase schema p r arms) = case valuePure sig p of
    Just (VPack v) -> case p of EPack _ w e -> Just (Stepped (ECase TMultMany e r (substEs Zero (typeRepl w) arms)) (SOpenCasePack v))
    Just (VCastR (CRVPack v)) -> case schema of
        TExists _ k2 b2 -> case p of
            ECastR (EPack source w e) co -> case source of
                TExists f k1 b1 ->
                    sameKindTagDec k1 k2 >>=? \tags -> case pushedParts f k1 b1 k2 b2 w e co of
                        Is2 w2 e2 -> Just (Stepped (ECase TMultMany e2 r (substEs Zero (typeRepl w2) arms)) (SOpenCaseCast v tags))
                _ -> Nothing
        _ -> Nothing
    Just _ -> Nothing
    Nothing -> stepPure sig p >>=? \(Stepped p' st) -> Just (Stepped (EUnpackCase schema p' r arms) (SOpenCaseScrut st))
stepPure _ (EUnpackPack _ _ w payload body) = Just (Stepped (openPackBody w payload body) SUnpackPack)
stepPure _ (ELet _ _ e b) = Just (Stepped (substE Zero (termRepl e) b) SLet)
stepPure _ (EFix a e) = Just (Stepped (substE Zero (termRepl (EFix a e)) e) SFix)
stepPure _ (EVar _) = Nothing
stepPure _ (ELam _ _ _ _) = Nothing
stepPure _ (ELamR _ _ _ _ _) = Nothing
stepPure _ (ETLam _ _ _) = Nothing
stepPure _ (ECoLam _ _ _) = Nothing
stepPure _ (ECoLamR _ _ _) = Nothing
stepPure sig (ECon d i ts ord xs kos es) =
    scanPureFields sig ord es >>=? \case
        AllReady _ -> Nothing
        NextField (Is fs) st -> Just (Stepped (ECon d i ts ord xs kos fs) (SConField st))
stepPure _ (ETy _) = Nothing
stepPure _ (EAbsurd _ _) = Nothing
stepPure _ (ESizeOrdLam _ _) = Nothing
stepPure _ (ESizeSubLam _ _ _) = Nothing
stepPure _ (ESizeOrdApp (ESizeOrdLam _ b) ev) = Just (Stepped (substE Zero (sizeOrdRepl ev) b) SSizeOrdBeta)
stepPure sig (ESizeOrdApp f ev) = stepPure sig f >>=? \(Stepped f' st) -> Just (Stepped (ESizeOrdApp f' ev) (SSizeOrdAppL st))
stepPure _ (ESizeSubApp (ESizeSubLam _ _ b) sc) = Just (Stepped (substE Zero (sizeSubRepl sc) b) SSizeSubBeta)
stepPure sig (ESizeSubApp f sc) = stepPure sig f >>=? \(Stepped f' st) -> Just (Stepped (ESizeSubApp f' sc) (SSizeSubAppL st))
stepPure _ (EDelay _ _ _ _) = Nothing
stepPure _ (EForce j ev (EDelay _ _ _ body)) = Just (Stepped (ESizeOrdApp (ETApp body j) ev) SForceBeta)
stepPure sig (EForce j ev d@(ECoerceSize v (SubDelay s _ _ _ _ le pw))) = case valuePure sig v of
    Just vv -> Just (Stepped (ECoerceSize (EForce j (SOrdTransLtLe s ev le) v) (instSizeSubDelay pw j ev)) (SForceSubDelay vv))
    Nothing -> stepPure sig d >>=? \(Stepped d' st) -> Just (Stepped (EForce j ev d') (SForceCong st))
stepPure sig (EForce j ev d) = stepPure sig d >>=? \(Stepped d' st) -> Just (Stepped (EForce j ev d') (SForceCong st))
stepPure _ (ECoerceSize e (SubRefl _)) = Just (Stepped e SCoerceSizeRefl)
stepPure _ (ECoerceSize e (SubTrans s1 s2)) = Just (Stepped (ECoerceSize (ECoerceSize e s1) s2) SCoerceSizeTrans)
stepPure _ (ECoerceSize e (SubCast sc co)) = Just (Stepped (ECast (ECoerceSize (ECast e (CoSym (CoSizeSubL co))) sc) (CoSizeSubR co)) SCoerceSizeCast)
stepPure sig (ECoerceSize e sc) = isTrue (isAtomSizeSub sc) Refl >>=? \eq -> stepPure sig e >>=? \(Stepped e' st) -> Just (Stepped (ECoerceSize e' sc) (SCoerceSizeCong eq st))

-- | Full contextual single-step reduction in a closed context.
stepOf :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (e :: Expr) -> Maybe (Stepped sig [] e)
stepOf sig roles e = stepOfWithContext sig (prepareRoles sig roles) [] EmptyCtx e

-- | Full contextual single-step reduction in an arbitrary context @g@.
stepOfIn :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (e :: Expr) -> Maybe (Stepped sig g e)
stepOfIn sig roles g e = let cr = prepareRoles sig roles in validatedContext sig cr g >>=? \wg -> stepOfWithContext sig cr g wg e

-- | Full contextual single-step reduction with a validated context @g@.
stepOfWithContext :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (e :: Expr) -> Maybe (Stepped sig g e)
stepOfWithContext sig cr g wg e =
    I.elaborateE (lenCtx g) (lenCtx g) e >>=? \(I.ImageE (Is scoped) Refl) ->
        stepFiniteIn sig cr g wg scoped

-- | Scan constructor fields in strict evaluation order in context @g@.
scanFiniteFieldsIn ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (ord :: List SlotTag) (es :: List (I.Expr (LocalScope g))) ->
    Maybe (FieldProgress ELit (PrimFieldReduction sig g) ord (I.forgetEs es))
scanFiniteFieldsIn _ _ _ _ [] [] = Just (AllReady ReadyEnd)
scanFiniteFieldsIn _ _ _ _ [] (_ : _) = Nothing
scanFiniteFieldsIn sig cr g wg (TagTy : ord) es =
    scanFiniteFieldsIn sig cr g wg ord es >>=? \res -> Just (skipErased EraseTy res)
scanFiniteFieldsIn sig cr g wg (TagTyK : ord) es =
    scanFiniteFieldsIn sig cr g wg ord es >>=? \res -> Just (skipErased EraseTyK res)
scanFiniteFieldsIn sig cr g wg (TagTyArr : ord) es =
    scanFiniteFieldsIn sig cr g wg ord es >>=? \res -> Just (skipErased EraseTyArr res)
scanFiniteFieldsIn sig cr g wg (TagCo : ord) es =
    scanFiniteFieldsIn sig cr g wg ord es >>=? \res -> Just (skipErased EraseCo res)
scanFiniteFieldsIn sig cr g wg (TagTm : ord) (e : es) =
    scanFiniteFieldsIn sig cr g wg ord es >>=? \res -> Just (skipLazy (I.forgetE e) LazyTm res)
scanFiniteFieldsIn sig cr g wg (TagPrim : ord) (e : es) = case e of
    I.ELit l ->
        scanFiniteFieldsIn sig cr g wg ord es >>=? \res -> Just (skipLiteral l (I.forgetE e) Refl res)
    I.ECastR (I.ELit l) rco ->
        rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth u1 u2 dr) ->
            eqTy u1 (TPrim (litType l)) >>=? \Refl ->
                eqTy u2 (TPrim (litType l)) >>=? \Refl ->
                    Just (NextField (Is (ELit l : I.forgetEs es)) (FieldHere (FieldDropsCast dr)))
    _ ->
        stepFiniteIn sig cr g wg e >>=? \(Stepped v st) ->
            Just (NextField (Is (v : I.forgetEs es)) (FieldHere (FieldReduces st)))
scanFiniteFieldsIn _ _ _ _ (TagTm : _) [] = Nothing
scanFiniteFieldsIn _ _ _ _ (TagPrim : _) [] = Nothing

-- | One reduction in a primitive observation.
data PrimitiveStepped sig g e where
    PrimitiveStepped :: foreach (e' :: Expr) -> PrimFieldReduction sig g e e' -> PrimitiveStepped sig g e

-- | Take an operand step, including an observation through a primitive cast.
observePrimitiveIn ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (e :: I.Expr (LocalScope g)) ->
    Maybe (PrimitiveStepped sig g (I.forgetE e))
observePrimitiveIn sig cr g wg (I.ECastR (I.ELit l) rco) =
    rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth u1 u2 dr) ->
        eqTy u1 (TPrim (litType l)) >>=? \Refl ->
            eqTy u2 (TPrim (litType l)) >>=? \Refl ->
                Just (PrimitiveStepped (ELit l) (FieldDropsCast dr))
observePrimitiveIn sig cr g wg e =
    stepFiniteIn sig cr g wg e >>=? \(Stepped e' s) ->
        Just (PrimitiveStepped e' (FieldReduces s))

-- | Recognize values in a validated context @g@.
valueFiniteIn ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (e :: I.Expr (LocalScope g)) ->
    Maybe (Value sig g (I.forgetE e))
valueFiniteIn _ _ _ _ (I.EMatch _) = Just VMatch
valueFiniteIn _ _ _ _ I.EMultOne = Just VMultOne
valueFiniteIn _ _ _ _ I.EMultMany = Just VMultMany
valueFiniteIn _ _ _ _ (I.EMultMul _ _) = Just VMultMul
valueFiniteIn _ _ _ _ I.ESize0 = Just VSize0
valueFiniteIn _ _ _ _ (I.ESizeUp _) = Just VSizeUp
valueFiniteIn _ _ _ _ (I.ESizeMax _ _) = Just VSizeMax
valueFiniteIn _ _ _ _ (I.ESizeFin _) = Just VSizeFin
valueFiniteIn _ _ _ _ I.ESizeInfty = Just VSizeInfty
valueFiniteIn _ _ _ _ (I.ELam _ _ _ _) = Just VLam
valueFiniteIn _ _ _ _ (I.ELamR _ _ _ _ _) = Just VLamR
valueFiniteIn _ _ _ _ (I.ETLam _ _ _) = Just VTLam
valueFiniteIn _ _ _ _ (I.ECoLam _ _ _) = Just VCoLam
valueFiniteIn _ _ _ _ (I.ECoLamR _ _ _) = Just VCoLamR
valueFiniteIn _ _ _ _ (I.ESizeOrdLam _ _) = Just VSizeOrdLam
valueFiniteIn _ _ _ _ (I.ESizeSubLam _ _ _) = Just VSizeSubLam
valueFiniteIn _ _ _ _ (I.EDelay _ _ _ _) = Just VDelay
valueFiniteIn sig cr g wg (I.ECoerceSize v sc) = isTrue (isAtomSizeSub (I.forgetSizeSub sc)) Refl >>=? \eq -> valueFiniteIn sig cr g wg v >>=? \vv -> Just (VCoerceSize eq vv)
valueFiniteIn _ _ _ _ (I.ECon _ _ _ ord _ _ es) = VCon <$> fieldsReady ord (I.forgetEs es)
valueFiniteIn _ _ _ _ (I.ESolo _) = Just VSolo
valueFiniteIn _ _ _ _ (I.ELit _) = Just VLit
valueFiniteIn sig cr g wg (I.ECastR v rco) = castRValFiniteIn sig cr g wg v rco >>=? \cv -> Just (VCastR cv)
valueFiniteIn sig cr g wg (I.EPack _ _ payload) = valueFiniteIn sig cr g wg payload >>=? \vp -> Just (VPack vp)
valueFiniteIn sig cr g wg (I.ESubMult v sc) = isTrue (isAtomSubMult (I.forgetSubMultCo sc)) Refl >>=? \eq -> valueFiniteIn sig cr g wg v >>=? \vv -> Just (VSubMult eq vv)
valueFiniteIn _ _ _ _ _ = Nothing

-- | Check whether @ECastR v rco@ is a representational-cast value in context @g@.
castRValFiniteIn ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (v :: I.Expr (LocalScope g)) (rco :: I.RCo (LocalScope g)) ->
    Maybe (CastRValue sig g (I.forgetE v) (I.forgetRCo rco))
castRValFiniteIn _ _ _ _ (I.EMatch _) _ = Just CRVMatch
castRValFiniteIn _ _ _ _ I.EMultOne _ = Just CRVMultOne
castRValFiniteIn _ _ _ _ I.EMultMany _ = Just CRVMultMany
castRValFiniteIn _ _ _ _ (I.EMultMul _ _) _ = Just CRVMultMul
castRValFiniteIn _ _ _ _ I.ESize0 _ = Just CRVSize0
castRValFiniteIn _ _ _ _ (I.ESizeUp _) _ = Just CRVSizeUp
castRValFiniteIn _ _ _ _ (I.ESizeMax _ _) _ = Just CRVSizeMax
castRValFiniteIn _ _ _ _ (I.ESizeFin _) _ = Just CRVSizeFin
castRValFiniteIn _ _ _ _ I.ESizeInfty _ = Just CRVSizeInfty
castRValFiniteIn _ _ _ _ (I.ESolo _) _ = Just CRVSolo
castRValFiniteIn _ _ _ _ (I.ELit _) _ = Just CRVLit
castRValFiniteIn _ _ _ _ (I.ELam _ _ _ _) _ = Just (CRVLam LVLam)
castRValFiniteIn _ _ _ _ (I.ELamR _ _ _ _ _) _ = Just (CRVLam LVLamR)
castRValFiniteIn _ _ _ _ (I.ETLam _ _ _) _ = Just (CRVLam LVTLam)
castRValFiniteIn _ _ _ _ (I.ECoLam _ _ _) _ = Just (CRVLam LVCoLam)
castRValFiniteIn _ _ _ _ (I.ECoLamR _ _ _) _ = Just (CRVLam LVCoLamR)
castRValFiniteIn _ _ _ _ (I.ESizeOrdLam _ _) _ = Just (CRVLam LVSizeOrdLam)
castRValFiniteIn _ _ _ _ (I.ESizeSubLam _ _ _) _ = Just (CRVLam LVSizeSubLam)
castRValFiniteIn _ _ _ _ (I.EDelay _ _ _ _) _ = Just CRVDelay
castRValFiniteIn sig cr g wg (I.ECoerceSize v sc) _ = isTrue (isAtomSizeSub (I.forgetSizeSub sc)) Refl >>=? \eq -> valueFiniteIn sig cr g wg v >>=? \vv -> Just (CRVCoerceSize eq vv)
castRValFiniteIn sig cr g wg (I.EPack _ _ payload) _ = valueFiniteIn sig cr g wg payload >>=? \vp -> Just (CRVPack vp)
castRValFiniteIn sig cr g wg (I.ESubMult v sc) _ = isTrue (isAtomSubMult (I.forgetSubMultCo sc)) Refl >>=? \eq -> valueFiniteIn sig cr g wg v >>=? \vv -> Just (CRVSubMult eq vv)
castRValFiniteIn sig cr g wg (I.ECon d _ _ ord _ _ es) rco =
    fieldsReady ord (I.forgetEs es) >>=? \ready ->
        rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth _ u2 dr) ->
            castRValSpineIn d u2 dr (tConSpine u2) Refl ready
castRValFiniteIn _ _ _ _ _ _ = Nothing

-- | See 'castRValFiniteIn'.
castRValSpineIn ::
    forall sig g u1 j ts ord xs kos es rco.
    foreach (d :: Nat) (u2 :: Ty) ->
    RCoHas sig g rco u1 u2 ->
    foreach (sp :: ConSpine) ->
    sp :~: tConSpine u2 ->
    FieldsReady ELit ord es ->
    Maybe (CastRValue sig g (ECon d j ts ord xs kos es) rco)
castRValSpineIn d _ dr (IsConSpine d' _) Refl ready = neqDec d d' >>=? \neq -> Just (CRVNew ready neq dr Refl)
castRValSpineIn _ _ dr IsCastSpine Refl ready = Just (CRVCast ready dr Refl)
castRValSpineIn _ _ _ NoConSpine _ _ = Nothing

-- | Push or downgrade a nominal cast on a constructor using its checked coercion.
pushFiniteIn ::
    forall g u1.
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (d :: Nat) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (co :: Co) (u2 :: Ty) ->
    CoHas sig g co u1 u2 ->
    foreach (sp :: ConSpine) ->
    sp :~: tConSpine u2 ->
    FieldsReady ELit ord es ->
    Maybe (Stepped sig g (ECast (ECon d j ts ord xs kos es) co))
pushFiniteIn sig cr d j _ ord xs kos es co _ dc (IsConSpine d' ts') Refl ready =
    bindDecMaybe (decEqNat d d') $ \Refl ->
        lookupAlgEntry sig cr d >>=? \(FoundAlg _ ks cs ld alg ctbl) ->
            lookupConTable cs alg ctbl j >>=? \(Found con lc) -> case con of
                MkCon slots ->
                    eqTags ord (slotOrder slots) >>=? \Refl ->
                        let c0 = kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero
                         in Just
                                ( Stepped
                                    (ECon d j ts' (slotOrder slots) (kpushXs slots c0 xs kos es) (kpushKos slots c0 xs kos es) (kpushEs slots c0 xs kos es))
                                    (SPush (LookupAlg ld alg) lc ready dc Refl)
                                )
pushFiniteIn _ _ d j ts ord xs kos es co _ dc IsCastSpine Refl ready =
    Just (Stepped (ECastR (ECon d j ts ord xs kos es) (RCoSub co)) (SCastCon ready dc Refl))
pushFiniteIn _ _ _ _ _ _ _ _ _ _ _ _ NoConSpine _ _ = Nothing

-- | Push a representational cast into a constructor using its checked coercion.
pushRFiniteIn ::
    forall sig g u1 ts.
    foreach (d :: Nat) (j :: Nat) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (rco :: RCo) (u2 :: Ty) ->
    RCoHas sig g rco u1 u2 ->
    foreach (sp :: ConSpine) ->
    sp :~: tConSpine u2 ->
    FieldsReady ELit ord es ->
    Maybe (Stepped sig g (ECastR (ECon d j ts ord xs kos es) rco))
pushRFiniteIn d j ord xs kos es rco _ dr (IsConSpine d' ts') Refl ready =
    bindDecMaybe (decEqNat d d') $ \Refl ->
        Just
            ( Stepped
                (ECon d j ts' ord (pushXsOrdR ord j rco xs Zero xs kos es) (pushKosOrdR ord j rco xs Zero kos es kos es) (pushEsOrdR ord j rco xs Zero kos es kos es))
                (SPushRCon ready dr Refl)
            )
pushRFiniteIn _ _ _ _ _ _ _ _ _ IsCastSpine _ _ = Nothing
pushRFiniteIn _ _ _ _ _ _ _ _ _ NoConSpine _ _ = Nothing

{- | Contextual single-step reduction on scope-indexed syntax. Structurally
recursive on the finite AST together with 'coSynthFinite' and 'rcoSynthFinite'.
-}
stepFiniteIn ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (e :: I.Expr (LocalScope g)) ->
    Maybe (Stepped sig g (I.forgetE e))
stepFiniteIn _ _ _ _ (I.EMatch _) = Nothing
stepFiniteIn _ _ _ _ I.EMultOne = Nothing
stepFiniteIn _ _ _ _ I.EMultMany = Nothing
stepFiniteIn _ _ _ _ (I.EMultMul _ _) = Nothing
stepFiniteIn _ _ _ _ I.ESize0 = Nothing
stepFiniteIn _ _ _ _ (I.ESizeUp _) = Nothing
stepFiniteIn _ _ _ _ (I.ESizeMax _ _) = Nothing
stepFiniteIn _ _ _ _ (I.ESizeFin _) = Nothing
stepFiniteIn _ _ _ _ I.ESizeInfty = Nothing
stepFiniteIn _ _ _ _ (I.ELit _) = Nothing
stepFiniteIn _ _ _ _ (I.ESolo _) = Nothing
stepFiniteIn _ _ _ _ (I.EApp (I.ELam _ _ _ b) x) = Just (Stepped (substE Zero (termRepl (I.forgetE x)) (I.forgetE b)) SBeta)
stepFiniteIn _ _ _ _ (I.EApp (I.ELamR _ _ _ _ b) x) = Just (Stepped (substE Zero (termRepl (I.forgetE x)) (I.forgetE b)) SBetaR)
stepFiniteIn sig cr g wg (I.EApp f@(I.ESubMult v sc) x) = case sc of
    I.SMCoOne _ _ _ _ _ -> case valueFiniteIn sig cr g wg v of
        Just vv -> Just (Stepped (EApp (I.forgetE v) (I.forgetE x)) (SSubMultAppOne vv))
        Nothing -> stepFiniteIn sig cr g wg f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' (I.forgetE x)) (SAppL st))
    I.SMCoArr _ _ _ sc1 sc2 -> case valueFiniteIn sig cr g wg v of
        Just vv -> Just (Stepped (ESubMult (EApp (I.forgetE v) (ESubMult (I.forgetE x) (I.forgetSubMultCo sc1))) (I.forgetSubMultCo sc2)) (SSubMultAppArr vv))
        Nothing -> stepFiniteIn sig cr g wg f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' (I.forgetE x)) (SAppL st))
    I.SMCoPi _ _ _ _ scb -> case valueFiniteIn sig cr g wg v of
        Just vv -> Just (Stepped (ESubMult (EApp (I.forgetE v) (I.forgetE x)) (substSubMultCo Zero (termRepl (I.forgetE x)) (I.forgetSubMultCo scb))) (SSubMultAppPi vv))
        Nothing -> stepFiniteIn sig cr g wg f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' (I.forgetE x)) (SAppL st))
    _ -> stepFiniteIn sig cr g wg f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' (I.forgetE x)) (SAppL st))
stepFiniteIn _ _ _ _ (I.EApp (I.ECastR (I.ELam tm mp a b) rco) x) =
    Just (Stepped (ECastR (EApp (ELam tm (I.forgetTy mp) (I.forgetTy a) (I.forgetE b)) (ECastR (I.forgetE x) (RCoSym (RCoFunDom (I.forgetRCo rco))))) (RCoFunInst (I.forgetRCo rco) (I.forgetE x))) SPushRApp)
stepFiniteIn _ _ _ _ (I.EApp (I.ECastR (I.ELamR tm vis mp a b) rco) x) =
    Just (Stepped (ECastR (EApp (ELamR tm vis (I.forgetTy mp) (I.forgetTy a) (I.forgetE b)) (ECastR (I.forgetE x) (RCoSym (RCoFunDom (I.forgetRCo rco))))) (RCoFunInst (I.forgetRCo rco) (I.forgetE x))) SPushRAppR)
stepFiniteIn sig cr g wg (I.EApp f@(I.ECastR (I.ESubMult v sc) rco) x) = case (funSubMultDec (I.forgetSubMultCo sc), valueFiniteIn sig cr g wg v) of
    (Just fsm, Just vv) ->
        Just (Stepped (ECastR (EApp (ESubMult (I.forgetE v) (I.forgetSubMultCo sc)) (ECastR (I.forgetE x) (RCoSym (RCoFunDom (I.forgetRCo rco))))) (RCoFunInst (I.forgetRCo rco) (I.forgetE x))) (SPushRAppSM fsm vv))
    _ -> stepFiniteIn sig cr g wg f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' (I.forgetE x)) (SAppL st))
stepFiniteIn sig cr g wg (I.EApp f@(I.ECastR (I.ECoerceSize v (I.SubFun tm mf mp s1 s2)) rco) x) = case valueFiniteIn sig cr g wg v of
    Just vv ->
        Just (Stepped (ECastR (EApp (ECoerceSize (I.forgetE v) (SubFun tm (I.forgetTy mf) (I.forgetTy mp) (I.forgetSizeSub s1) (I.forgetSizeSub s2))) (ECastR (I.forgetE x) (RCoSym (RCoFunDom (I.forgetRCo rco))))) (RCoFunInst (I.forgetRCo rco) (I.forgetE x))) (SPushRAppCS vv))
    Nothing -> stepFiniteIn sig cr g wg f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' (I.forgetE x)) (SAppL st))
stepFiniteIn sig cr g wg (I.EApp f@(I.ECoerceSize v (I.SubFun _ _ _ s1 s2)) x) = case valueFiniteIn sig cr g wg v of
    Just vv ->
        Just (Stepped (ECoerceSize (EApp (I.forgetE v) (ECoerceSize (I.forgetE x) (I.forgetSizeSub s1))) (I.forgetSizeSub s2)) (SCoerceSizeAppFun vv))
    Nothing -> stepFiniteIn sig cr g wg f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' (I.forgetE x)) (SAppL st))
stepFiniteIn sig cr g wg (I.EApp f x) =
    stepFiniteIn sig cr g wg f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' (I.forgetE x)) (SAppL st))
stepFiniteIn _ _ _ _ (I.ETApp (I.ETLam _ _ b) t) = Just (Stepped (substE Zero (typeRepl (I.forgetTy t)) (I.forgetE b)) STBeta)
stepFiniteIn sig cr g wg (I.ETApp e@(I.ESubMult v (I.SMCoAll _ _ _ sc)) t) = case valueFiniteIn sig cr g wg v of
    Just vv -> Just (Stepped (ESubMult (ETApp (I.forgetE v) (I.forgetTy t)) (substSubMultCo Zero (typeRepl (I.forgetTy t)) (I.forgetSubMultCo sc))) (SSubMultTApp vv))
    Nothing -> stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ETApp e' (I.forgetTy t)) (STAppL st))
stepFiniteIn sig cr g wg (I.ETApp (I.ECastR (I.ETLam tm I.KType b) rco) t) =
    rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth u1 u2 dr) -> case u1 of
        TAll _ _ KType _ -> case u2 of
            TAll _ _ KType _ ->
                Just (Stepped (ECastR (ETApp (ETLam tm KType (I.forgetE b)) (I.forgetTy t)) (RCoInst (I.forgetRCo rco) (I.forgetTy t))) (SPushRTApp dr))
            _ -> Nothing
        _ -> Nothing
stepFiniteIn sig cr g wg (I.ETApp (I.ECastR (I.ETLam tm (I.KTy a) b) rco) t) =
    rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth u1 u2 dr) -> case u1 of
        TAll _ _ (KTy a1) _ -> case u2 of
            TAll _ _ (KTy _) _ ->
                eqTy a1 (I.forgetTy a) >>=? \Refl ->
                    Just (Stepped (ECastR (ETApp (ETLam tm (KTy (I.forgetTy a)) (I.forgetE b)) (TTm (ECast (unreflect (I.forgetTy t)) (CoSym (CoKindDom (KCoAllDom (I.forgetRCo rco))))))) (RCoInstK (I.forgetRCo rco) (I.forgetTy t))) (SPushRTAppK dr))
            _ -> Nothing
        _ -> Nothing
stepFiniteIn sig cr g wg (I.ETApp (I.ECastR (I.ETLam tm (I.KFun m k1 k2) b) rco) t) =
    rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth u1 u2 dr) -> case u1 of
        TAll _ _ (KFun m1 k1a k1b) _ -> case u2 of
            TAll _ _ (KFun _ _ _) _ ->
                eqTy m1 (I.forgetTy m) >>=? \Refl ->
                    eqKind k1a (I.forgetK k1) >>=? \Refl ->
                        eqKind k1b (I.forgetK k2) >>=? \Refl ->
                            Just (Stepped (ECastR (ETApp (ETLam tm (KFun (I.forgetTy m) (I.forgetK k1) (I.forgetK k2)) (I.forgetE b)) (TCast (I.forgetTy t) (KCoSym (KCoAllDom (I.forgetRCo rco))))) (RCoInstArr (I.forgetRCo rco) (I.forgetTy t))) (SPushRTAppArr SHKFun dr))
            _ -> Nothing
        _ -> Nothing
stepFiniteIn sig cr g wg (I.ETApp (I.ECastR (I.ETLam tm (I.KCoFun t1 s1 k) b) rco) t) =
    rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth u1 u2 dr) -> case u1 of
        TAll _ _ (KCoFun t1' s1' k1') _ -> case u2 of
            TAll _ _ (KCoFun _ _ _) _ ->
                eqTy t1' (I.forgetTy t1) >>=? \Refl ->
                    eqTy s1' (I.forgetTy s1) >>=? \Refl ->
                        eqKind k1' (I.forgetK k) >>=? \Refl ->
                            Just (Stepped (ECastR (ETApp (ETLam tm (KCoFun (I.forgetTy t1) (I.forgetTy s1) (I.forgetK k)) (I.forgetE b)) (TCast (I.forgetTy t) (KCoSym (KCoAllDom (I.forgetRCo rco))))) (RCoInstArr (I.forgetRCo rco) (I.forgetTy t))) (SPushRTAppArr SHKCoFun dr))
            _ -> Nothing
        _ -> Nothing
stepFiniteIn sig cr g wg (I.ETApp e@(I.ECastR (I.ESubMult v (I.SMCoAll tm mf k sc)) rco) t) = case valueFiniteIn sig cr g wg v of
    Nothing -> stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ETApp e' (I.forgetTy t)) (STAppL st))
    Just vv ->
        rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth u1 u2 dr) -> case k of
            I.KType -> case u1 of
                TAll _ _ KType _ -> case u2 of
                    TAll _ _ KType _ ->
                        Just (Stepped (ECastR (ETApp (ESubMult (I.forgetE v) (SMCoAll tm (I.forgetTy mf) KType (I.forgetSubMultCo sc))) (I.forgetTy t)) (RCoInst (I.forgetRCo rco) (I.forgetTy t))) (SPushRTAppSM vv dr))
                    _ -> Nothing
                _ -> Nothing
            I.KTy a -> case u1 of
                TAll _ _ (KTy a1) _ -> case u2 of
                    TAll _ _ (KTy _) _ ->
                        eqTy a1 (I.forgetTy a) >>=? \Refl ->
                            Just (Stepped (ECastR (ETApp (ESubMult (I.forgetE v) (SMCoAll tm (I.forgetTy mf) (KTy (I.forgetTy a)) (I.forgetSubMultCo sc))) (TTm (ECast (unreflect (I.forgetTy t)) (CoSym (CoKindDom (KCoAllDom (I.forgetRCo rco))))))) (RCoInstK (I.forgetRCo rco) (I.forgetTy t))) (SPushRTAppKSM vv dr))
                    _ -> Nothing
                _ -> Nothing
            I.KFun m k1 k2 -> case u1 of
                TAll _ _ (KFun m1 k1a k1b) _ -> case u2 of
                    TAll _ _ (KFun _ _ _) _ ->
                        eqTy m1 (I.forgetTy m) >>=? \Refl ->
                            eqKind k1a (I.forgetK k1) >>=? \Refl ->
                                eqKind k1b (I.forgetK k2) >>=? \Refl ->
                                    Just (Stepped (ECastR (ETApp (ESubMult (I.forgetE v) (SMCoAll tm (I.forgetTy mf) (KFun (I.forgetTy m) (I.forgetK k1) (I.forgetK k2)) (I.forgetSubMultCo sc))) (TCast (I.forgetTy t) (KCoSym (KCoAllDom (I.forgetRCo rco))))) (RCoInstArr (I.forgetRCo rco) (I.forgetTy t))) (SPushRTAppArrSM vv SHKFun dr))
                    _ -> Nothing
                _ -> Nothing
            I.KCoFun t1 s1 k1 -> case u1 of
                TAll _ _ (KCoFun t1' s1' k1') _ -> case u2 of
                    TAll _ _ (KCoFun _ _ _) _ ->
                        eqTy t1' (I.forgetTy t1) >>=? \Refl ->
                            eqTy s1' (I.forgetTy s1) >>=? \Refl ->
                                eqKind k1' (I.forgetK k1) >>=? \Refl ->
                                    Just (Stepped (ECastR (ETApp (ESubMult (I.forgetE v) (SMCoAll tm (I.forgetTy mf) (KCoFun (I.forgetTy t1) (I.forgetTy s1) (I.forgetK k1)) (I.forgetSubMultCo sc))) (TCast (I.forgetTy t) (KCoSym (KCoAllDom (I.forgetRCo rco))))) (RCoInstArr (I.forgetRCo rco) (I.forgetTy t))) (SPushRTAppArrSM vv SHKCoFun dr))
                    _ -> Nothing
                _ -> Nothing
            I.KUnboxed _ -> Nothing
stepFiniteIn sig cr g wg (I.ETApp e t) =
    stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ETApp e' (I.forgetTy t)) (STAppL st))
stepFiniteIn _ _ _ _ (I.ECoApp (I.ECoLam _ _ b) co) = Just (Stepped (substE Zero (coerRepl (I.forgetCo co)) (I.forgetE b)) SCoBeta)
stepFiniteIn _ _ _ _ (I.ECoAppR (I.ECoLamR _ _ b) co) = Just (Stepped (substE Zero (repRepl (I.forgetRCo co)) (I.forgetE b)) SCoBetaR)
stepFiniteIn _ _ _ _ (I.ECoApp (I.ECastR (I.ECoLam t1 t2 b) rco) co) =
    Just
        ( Stepped
            (ECastR (ECoApp (ECoLam (I.forgetTy t1) (I.forgetTy t2) (I.forgetE b)) (CoTrans (CoCoArrL (I.forgetRCo rco)) (CoTrans (I.forgetCo co) (CoSym (CoCoArrR (I.forgetRCo rco)))))) (RCoCoInst (I.forgetRCo rco) (I.forgetCo co)))
            SPushRCoApp
        )
stepFiniteIn _ _ _ _ (I.ECoAppR (I.ECastR (I.ECoLamR t1 t2 b) rco) co) =
    Just
        ( Stepped
            (ECastR (ECoAppR (ECoLamR (I.forgetTy t1) (I.forgetTy t2) (I.forgetE b)) (RCoTrans (RCoRCoArrL (I.forgetRCo rco)) (RCoTrans (I.forgetRCo co) (RCoSym (RCoRCoArrR (I.forgetRCo rco)))))) (RCoRCoInst (I.forgetRCo rco) (I.forgetRCo co)))
            SPushRCoAppR
        )
stepFiniteIn sig cr g wg (I.ECoApp f co) =
    stepFiniteIn sig cr g wg f >>=? \(Stepped f' st) -> Just (Stepped (ECoApp f' (I.forgetCo co)) (SCoAppL st))
stepFiniteIn sig cr g wg (I.ECoAppR f co) =
    stepFiniteIn sig cr g wg f >>=? \(Stepped f' st) -> Just (Stepped (ECoAppR f' (I.forgetRCo co)) (SCoAppLR st))
stepFiniteIn sig cr g wg (I.ESubMult e sc) = case sc of
    I.SMCoRefl _ -> Just (Stepped (I.forgetE e) SSubMultRefl)
    I.SMCoTrans c1 c2 -> Just (Stepped (ESubMult (ESubMult (I.forgetE e) (I.forgetSubMultCo c1)) (I.forgetSubMultCo c2)) SSubMultTrans)
    I.SMCoOne _ _ _ _ _ -> stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ESubMult e' (I.forgetSubMultCo sc)) (SSubMultCong Refl st))
    I.SMCoArr _ _ _ _ _ -> stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ESubMult e' (I.forgetSubMultCo sc)) (SSubMultCong Refl st))
    I.SMCoAll _ _ _ _ -> stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ESubMult e' (I.forgetSubMultCo sc)) (SSubMultCong Refl st))
    I.SMCoPi _ _ _ _ _ -> stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ESubMult e' (I.forgetSubMultCo sc)) (SSubMultCong Refl st))
stepFiniteIn _ _ _ _ (I.ECast (I.EMatch m) co) = Just (Stepped (ECastR (EMatch m) (RCoSub (I.forgetCo co))) SCastMatch)
stepFiniteIn _ _ _ _ (I.ECast I.EMultOne co) = Just (Stepped (ECastR EMultOne (RCoSub (I.forgetCo co))) SCastMultOne)
stepFiniteIn _ _ _ _ (I.ECast I.EMultMany co) = Just (Stepped (ECastR EMultMany (RCoSub (I.forgetCo co))) SCastMultMany)
stepFiniteIn _ _ _ _ (I.ECast (I.EMultMul p q) co) = Just (Stepped (ECastR (EMultMul (I.forgetE p) (I.forgetE q)) (RCoSub (I.forgetCo co))) SCastMultMul)
stepFiniteIn _ _ _ _ (I.ECast I.ESize0 co) = Just (Stepped (ECastR ESize0 (RCoSub (I.forgetCo co))) SCastSize0)
stepFiniteIn _ _ _ _ (I.ECast (I.ESizeUp i) co) = Just (Stepped (ECastR (ESizeUp (I.forgetE i)) (RCoSub (I.forgetCo co))) SCastSizeUp)
stepFiniteIn _ _ _ _ (I.ECast (I.ESizeMax i j) co) = Just (Stepped (ECastR (ESizeMax (I.forgetE i) (I.forgetE j)) (RCoSub (I.forgetCo co))) SCastSizeMax)
stepFiniteIn _ _ _ _ (I.ECast (I.ESizeFin i) co) = Just (Stepped (ECastR (ESizeFin (I.forgetE i)) (RCoSub (I.forgetCo co))) SCastSizeFin)
stepFiniteIn _ _ _ _ (I.ECast I.ESizeInfty co) = Just (Stepped (ECastR ESizeInfty (RCoSub (I.forgetCo co))) SCastSizeInfty)
stepFiniteIn _ _ _ _ (I.ECast (I.ELit l) co) = Just (Stepped (ECastR (ELit l) (RCoSub (I.forgetCo co))) SCastLit)
stepFiniteIn _ _ _ _ (I.ECast (I.ESolo e) co) = Just (Stepped (ECastR (ESolo (I.forgetE e)) (RCoSub (I.forgetCo co))) SCastSolo)
stepFiniteIn _ _ _ _ (I.ECast (I.ELam tm mp a b) co) = Just (Stepped (ECastR (ELam tm (I.forgetTy mp) (I.forgetTy a) (I.forgetE b)) (RCoSub (I.forgetCo co))) (SCastLam LVLam))
stepFiniteIn _ _ _ _ (I.ECast (I.ELamR tm vis mp a b) co) = Just (Stepped (ECastR (ELamR tm vis (I.forgetTy mp) (I.forgetTy a) (I.forgetE b)) (RCoSub (I.forgetCo co))) (SCastLam LVLamR))
stepFiniteIn _ _ _ _ (I.ECast (I.ETLam tm k b) co) = Just (Stepped (ECastR (ETLam tm (I.forgetK k) (I.forgetE b)) (RCoSub (I.forgetCo co))) (SCastLam LVTLam))
stepFiniteIn _ _ _ _ (I.ECast (I.ECoLam t1 t2 b) co) = Just (Stepped (ECastR (ECoLam (I.forgetTy t1) (I.forgetTy t2) (I.forgetE b)) (RCoSub (I.forgetCo co))) (SCastLam LVCoLam))
stepFiniteIn _ _ _ _ (I.ECast (I.ECoLamR t1 t2 b) co) = Just (Stepped (ECastR (ECoLamR (I.forgetTy t1) (I.forgetTy t2) (I.forgetE b)) (RCoSub (I.forgetCo co))) (SCastLam LVCoLamR))
stepFiniteIn _ _ _ _ (I.ECast (I.ESizeOrdLam p b) co) = Just (Stepped (ECastR (ESizeOrdLam (I.forgetTy p) (I.forgetE b)) (RCoSub (I.forgetCo co))) (SCastLam LVSizeOrdLam))
stepFiniteIn _ _ _ _ (I.ECast (I.ESizeSubLam a b e) co) = Just (Stepped (ECastR (ESizeSubLam (I.forgetTy a) (I.forgetTy b) (I.forgetE e)) (RCoSub (I.forgetCo co))) (SCastLam LVSizeSubLam))
stepFiniteIn _ _ _ _ (I.ECast (I.EDelay s i f b) co) = Just (Stepped (ECastR (EDelay s (I.forgetTy i) (I.forgetTy f) (I.forgetE b)) (RCoSub (I.forgetCo co))) SCastDelay)
stepFiniteIn sig cr g wg (I.ECast e@(I.ECoerceSize v sc) co) = case (isTrue (isAtomSizeSub (I.forgetSizeSub sc)) Refl, valueFiniteIn sig cr g wg v) of
    (Just eq, Just vv) -> Just (Stepped (ECastR (ECoerceSize (I.forgetE v) (I.forgetSizeSub sc)) (RCoSub (I.forgetCo co))) (SCastCoerceSize eq vv))
    _ -> stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ECast e' (I.forgetCo co)) (SCastCong Refl st))
stepFiniteIn sig cr g wg (I.ECast (I.EPack schema w payload) co) = case valueFiniteIn sig cr g wg payload of
    Just vp -> Just (Stepped (ECastR (EPack (I.forgetTy schema) (I.forgetTy w) (I.forgetE payload)) (RCoSub (I.forgetCo co))) (SCastPack vp))
    Nothing -> stepFiniteIn sig cr g wg payload >>=? \(Stepped e' st) -> Just (Stepped (ECast (EPack (I.forgetTy schema) (I.forgetTy w) e') (I.forgetCo co)) (SCastCong Refl (SPackCong st)))
stepFiniteIn sig cr g wg (I.ECast e@(I.ESubMult v sc) co) = case (isTrue (isAtomSubMult (I.forgetSubMultCo sc)) Refl, valueFiniteIn sig cr g wg v) of
    (Just eq, Just vv) -> Just (Stepped (ECastR (ESubMult (I.forgetE v) (I.forgetSubMultCo sc)) (RCoSub (I.forgetCo co))) (SCastSubMult eq vv))
    _ -> stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ECast e' (I.forgetCo co)) (SCastCong Refl st))
stepFiniteIn _ _ _ _ (I.ECast (I.ECast v c1) c2) =
    Just (Stepped (ECast (I.forgetE v) (CoTrans (I.forgetCo c1) (I.forgetCo c2))) SCastTrans)
stepFiniteIn _ _ _ _ (I.ECast (I.ECastR v rco) co) =
    Just (Stepped (ECastR (I.forgetE v) (RCoTrans (I.forgetRCo rco) (RCoSub (I.forgetCo co)))) SCastNomR)
stepFiniteIn sig cr g wg (I.ECast (I.ECon d j ts ord xs kos es) co) =
    scanFiniteFieldsIn sig cr g wg ord es >>=? \case
        AllReady ready ->
            coSynthFinite sig cr g wg co >>=? \(CoSynth _ u2 dc) ->
                pushFiniteIn sig cr d j (I.forgetTys ts) ord (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es) (I.forgetCo co) u2 dc (tConSpine u2) Refl ready
        NextField (Is fs) st -> Just (Stepped (ECast (ECon d j (I.forgetTys ts) ord (I.forgetTys xs) (I.forgetRArgs kos) fs) (I.forgetCo co)) (SCastCong Refl (SConField st)))
stepFiniteIn sig cr g wg (I.ECast e co) =
    isCastNot (I.forgetE e) >>=? \eq ->
        stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ECast e' (I.forgetCo co)) (SCastCong eq st))
stepFiniteIn sig cr g wg (I.ECastR (I.ECon d j ts ord xs kos es) rco) =
    scanFiniteFieldsIn sig cr g wg ord es >>=? \case
        AllReady ready ->
            rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth _ u2 dr) ->
                pushRFiniteIn d j ord (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es) (I.forgetRCo rco) u2 dr (tConSpine u2) Refl ready
        NextField (Is fs) st -> Just (Stepped (ECastR (ECon d j (I.forgetTys ts) ord (I.forgetTys xs) (I.forgetRArgs kos) fs) (I.forgetRCo rco)) (SCastRCong Refl (SConField st)))
stepFiniteIn _ _ _ _ (I.ECastR (I.ECast v c1) r2) =
    Just (Stepped (ECastR (I.forgetE v) (RCoTrans (RCoSub (I.forgetCo c1)) (I.forgetRCo r2))) SCastRNom)
stepFiniteIn _ _ _ _ (I.ECastR (I.ECastR v r1) r2) =
    Just (Stepped (ECastR (I.forgetE v) (RCoTrans (I.forgetRCo r1) (I.forgetRCo r2))) SCastRTrans)
stepFiniteIn sig cr g wg (I.ECastR e rco) =
    isCastNot (I.forgetE e) >>=? \eq ->
        stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ECastR e' (I.forgetRCo rco)) (SCastRCong eq st))
stepFiniteIn _ _ _ _ (I.ECaseMatch (I.EMatch Matchable) _ m _) = Just (Stepped (I.forgetE m) SCaseMatchM)
stepFiniteIn _ _ _ _ (I.ECaseMatch (I.EMatch Unmatchable) _ _ u) = Just (Stepped (I.forgetE u) SCaseMatchU)
stepFiniteIn _ _ _ _ (I.ECaseMatch (I.ECastR (I.EMatch Matchable) _) _ m _) = Just (Stepped (I.forgetE m) SCaseMatchCastM)
stepFiniteIn _ _ _ _ (I.ECaseMatch (I.ECastR (I.EMatch Unmatchable) _) _ _ u) = Just (Stepped (I.forgetE u) SCaseMatchCastU)
stepFiniteIn sig cr g wg (I.ECaseMatch e r m u) =
    stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ECaseMatch e' (I.forgetTy r) (I.forgetE m) (I.forgetE u)) (SCaseMatchScrut st))
stepFiniteIn _ _ _ _ (I.ECaseSolo (I.ESolo e) arm) = Just (Stepped (EApp (I.forgetE arm) (I.forgetE e)) SCaseSolo)
stepFiniteIn sig cr g wg (I.ECaseSolo (I.ECastR (I.ESolo e) rco) arm) =
    rcoSynthFinite sig cr g wg rco >>=? \case
        RCoSynth (TSolo _) (TSolo _) d ->
            Just (Stepped (EApp (I.forgetE arm) (ECastR (I.forgetE e) (RCoSoloField (I.forgetRCo rco)))) (SCaseSoloCast d))
        _ -> Nothing
stepFiniteIn sig cr g wg (I.ECaseSolo e arm) =
    stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ECaseSolo e' (I.forgetE arm)) (SCaseSoloScrut st))
stepFiniteIn _ _ _ _ (I.EIntAdd w (I.ELit (LInt a)) (I.ELit (LInt b))) =
    Just (Stepped (ELit (LInt (addMachineInt w a b))) SIntAddValues)
stepFiniteIn sig cr g wg (I.EIntAdd w (I.ELit (LInt a)) b) =
    observePrimitiveIn sig cr g wg b >>=? \(PrimitiveStepped b' s) ->
        Just (Stepped (EIntAdd w (ELit (LInt a)) b') (SIntAddRight s))
stepFiniteIn sig cr g wg (I.EIntAdd w a b) =
    observePrimitiveIn sig cr g wg a >>=? \(PrimitiveStepped a' s) ->
        Just (Stepped (EIntAdd w a' (I.forgetE b)) (SIntAddLeft s))
stepFiniteIn _ _ _ _ (I.ECaseLit (I.ELit l) _ keys alts def) =
    Just (Stepped (substE Zero (termRepl (ELit l)) (branchAt (findLit l keys) (I.forgetEs alts) (I.forgetE def))) SLitCase)
stepFiniteIn sig cr g wg (I.ECaseLit (I.ECastR (I.ELit l) rco) _ keys alts def) =
    rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth u1 u2 dr) ->
        eqTy u1 (TPrim (litType l)) >>=? \Refl ->
            eqTy u2 (TPrim (litType l)) >>=? \Refl ->
                Just (Stepped (substE Zero (termRepl (ELit l)) (branchAt (findLit l keys) (I.forgetEs alts) (I.forgetE def))) (SLitCaseCast dr))
stepFiniteIn sig cr g wg (I.ECaseLit e r keys alts def) =
    stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ECaseLit e' (I.forgetTy r) keys (I.forgetEs alts) (I.forgetE def)) (SCaseLitScrut st))
stepFiniteIn sig cr g wg (I.ECase q (I.ECon d i ts ord xs kos es) r alts) =
    scanFiniteFieldsIn sig cr g wg ord es >>=? \case
        AllReady ready -> lookupAt (I.forgetEs alts) i >>=? \(Found alt la) -> Just (Stepped (applyOrd ord alt (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es)) (SCase ready la))
        NextField (Is fs) st -> Just (Stepped (ECase (I.forgetTy q) (ECon d i (I.forgetTys ts) ord (I.forgetTys xs) (I.forgetRArgs kos) fs) (I.forgetTy r) (I.forgetEs alts)) (SCaseScrut (SConField st)))
stepFiniteIn sig cr g wg (I.ECase q e r alts) =
    stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ECase (I.forgetTy q) e' (I.forgetTy r) (I.forgetEs alts)) (SCaseScrut st))
stepFiniteIn sig cr g wg (I.ECaseR q i (I.ECon d j ts ord [] [] es) co r alts) =
    scanFiniteFieldsIn sig cr g wg ord es >>=? \case
        AllReady ready -> lookupAt (I.forgetEs alts) j >>=? \(Found alt la) -> Just (Stepped (ECoApp (applyOrd ord alt [] [] (I.forgetEs es)) (I.forgetCo co)) (SCaseR ready la))
        NextField (Is fs) st ->
            let e0 = ECon d j (I.forgetTys ts) ord [] [] (I.forgetEs es)
                e' = ECon d j (I.forgetTys ts) ord [] [] fs
             in Just (Stepped (ECaseR (I.forgetTy q) (I.forgetTy i) e' (CoTrans (I.forgetCo co) (CoStep e0 e')) (I.forgetTy r) (I.forgetEs alts)) (SCaseRScrut (SConField st)))
stepFiniteIn sig cr g wg (I.ECaseR q i e co r alts) =
    stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ECaseR (I.forgetTy q) (I.forgetTy i) e' (CoTrans (I.forgetCo co) (CoStep (I.forgetE e) e')) (I.forgetTy r) (I.forgetEs alts)) (SCaseRScrut st))
stepFiniteIn sig cr g wg (I.EPack schema w payload) =
    stepFiniteIn sig cr g wg payload >>=? \(Stepped e' st) -> Just (Stepped (EPack (I.forgetTy schema) (I.forgetTy w) e') (SPackCong st))
stepFiniteIn _ _ _ _ (I.EUnpack _ schema@(I.TExists _ k _) p _ body) =
    typeRetKindDec (I.forgetK k) >>=? \trk ->
        Just (Stepped (openPackBody (THidden (I.forgetE p)) (EPrivateField (I.forgetTy schema) (I.forgetE p) (I.forgetE p)) (I.forgetE body)) (SUnpack trk))
stepFiniteIn _ _ _ _ (I.EUnpack _ _ _ _ _) = Nothing
stepFiniteIn sig cr g wg (I.EPrivateField schema orig cur) = case cur of
    I.EPack _ w field -> case valueFiniteIn sig cr g wg field of
        Just v -> case schema of
            I.TExists _ k b ->
                typeRetKindDec (I.forgetK k) >>=? \trk ->
                    Just (Stepped (ECastR (I.forgetE field) (RCoReplay (instTy (I.forgetTy b) (I.forgetTy w)) (instTy (I.forgetTy b) (THidden (I.forgetE orig))) (I.forgetE orig) (I.forgetE cur))) (SSuspendPack trk v))
            _ -> Nothing
        Nothing -> stepFiniteIn sig cr g wg cur >>=? \(Stepped q st) -> Just (Stepped (EPrivateField (I.forgetTy schema) (I.forgetE orig) q) (SSuspendScrut st))
    I.ECastR (I.EPack source w field) gamma -> case valueFiniteIn sig cr g wg field of
        Just v -> case schema of
            I.TExists _ k b ->
                typeRetKindDec (I.forgetK k) >>=? \trk -> case source of
                    I.TExists f k1 b1 ->
                        sameKindTagDec (I.forgetK k1) (I.forgetK k) >>=? \tags ->
                            case pushedParts f (I.forgetK k1) (I.forgetTy b1) (I.forgetK k) (I.forgetTy b) (I.forgetTy w) (I.forgetE field) (I.forgetRCo gamma) of
                                Is2 w2 e2 -> Just (Stepped (ECastR e2 (RCoReplay (instTy (I.forgetTy b) w2) (instTy (I.forgetTy b) (THidden (I.forgetE orig))) (I.forgetE orig) (I.forgetE cur))) (SSuspendCast trk v tags))
                    _ -> Nothing
            _ -> Nothing
        Nothing -> stepFiniteIn sig cr g wg cur >>=? \(Stepped q st) -> Just (Stepped (EPrivateField (I.forgetTy schema) (I.forgetE orig) q) (SSuspendScrut st))
    _ -> stepFiniteIn sig cr g wg cur >>=? \(Stepped q st) -> Just (Stepped (EPrivateField (I.forgetTy schema) (I.forgetE orig) q) (SSuspendScrut st))
stepFiniteIn sig cr g wg (I.EObservedCase schema orig cur r arms) = case cur of
    I.EPack _ w e -> case valueFiniteIn sig cr g wg e of
        Just v -> Just (Stepped (ECase TMultMany (I.forgetE e) (I.forgetTy r) (openPackArms (I.forgetTy w) (EObservedField (I.forgetTy schema) (I.forgetE orig) (I.forgetE cur)) (I.forgetEs arms))) (SObservedPack v))
        Nothing -> stepFiniteIn sig cr g wg cur >>=? \(Stepped q st) -> Just (Stepped (EObservedCase (I.forgetTy schema) (I.forgetE orig) q (I.forgetTy r) (I.forgetEs arms)) (SObservedScrut st))
    I.ECastR (I.EPack source w e) gamma -> case valueFiniteIn sig cr g wg e of
        Just v -> case schema of
            I.TExists _ k2 b2 -> case source of
                I.TExists f k1 b1 ->
                    sameKindTagDec (I.forgetK k1) (I.forgetK k2) >>=? \tags ->
                        case pushedParts f (I.forgetK k1) (I.forgetTy b1) (I.forgetK k2) (I.forgetTy b2) (I.forgetTy w) (I.forgetE e) (I.forgetRCo gamma) of
                            Is2 w2 e2 -> Just (Stepped (ECase TMultMany e2 (I.forgetTy r) (openPackArms w2 (EObservedField (I.forgetTy schema) (I.forgetE orig) (I.forgetE cur)) (I.forgetEs arms))) (SObservedCast v tags))
                _ -> Nothing
            _ -> Nothing
        Nothing -> stepFiniteIn sig cr g wg cur >>=? \(Stepped q st) -> Just (Stepped (EObservedCase (I.forgetTy schema) (I.forgetE orig) q (I.forgetTy r) (I.forgetEs arms)) (SObservedScrut st))
    _ -> stepFiniteIn sig cr g wg cur >>=? \(Stepped q st) -> Just (Stepped (EObservedCase (I.forgetTy schema) (I.forgetE orig) q (I.forgetTy r) (I.forgetEs arms)) (SObservedScrut st))
stepFiniteIn sig cr g wg (I.EObservedField schema cur end) = case cur of
    I.EPack _ _ e -> case valueFiniteIn sig cr g wg e of
        Just v -> Just (Stepped (I.forgetE e) (SObservedFieldPack v))
        Nothing -> stepFiniteIn sig cr g wg cur >>=? \(Stepped q st) -> Just (Stepped (EObservedField (I.forgetTy schema) q (I.forgetE end)) (SObservedFieldScrut st))
    I.ECastR (I.EPack source w e) gamma -> case valueFiniteIn sig cr g wg e of
        Just v -> case schema of
            I.TExists _ k2 b2 -> case source of
                I.TExists f k1 b1 ->
                    sameKindTagDec (I.forgetK k1) (I.forgetK k2) >>=? \tags ->
                        case pushedParts f (I.forgetK k1) (I.forgetTy b1) (I.forgetK k2) (I.forgetTy b2) (I.forgetTy w) (I.forgetE e) (I.forgetRCo gamma) of
                            Is2 _ e2 -> Just (Stepped e2 (SObservedFieldCast v tags))
                _ -> Nothing
            _ -> Nothing
        Nothing -> stepFiniteIn sig cr g wg cur >>=? \(Stepped q st) -> Just (Stepped (EObservedField (I.forgetTy schema) q (I.forgetE end)) (SObservedFieldScrut st))
    _ -> stepFiniteIn sig cr g wg cur >>=? \(Stepped q st) -> Just (Stepped (EObservedField (I.forgetTy schema) q (I.forgetE end)) (SObservedFieldScrut st))
stepFiniteIn sig cr g wg (I.EUnpackNested schema p r arms) = case p of
    I.EPack _ w e -> case valueFiniteIn sig cr g wg e of
        Just v -> case schema of
            I.TExists _ _ inner -> Just (Stepped (EUnpackCase (instTy (I.forgetTy inner) (I.forgetTy w)) (I.forgetE e) (I.forgetTy r) (substEs (Succ Zero) (shiftRepl Zero (typeRepl (I.forgetTy w))) (I.forgetEs arms))) (SNestedPack v))
            _ -> Nothing
        Nothing -> stepFiniteIn sig cr g wg p >>=? \(Stepped p' st) -> Just (Stepped (EUnpackNested (I.forgetTy schema) p' (I.forgetTy r) (I.forgetEs arms)) (SNestedScrut st))
    I.ECastR (I.EPack source w e) co -> case valueFiniteIn sig cr g wg e of
        Just v -> case schema of
            I.TExists _ k2 b2 -> case source of
                I.TExists f k1 b1 ->
                    sameKindTagDec (I.forgetK k1) (I.forgetK k2) >>=? \tags ->
                        case pushedParts f (I.forgetK k1) (I.forgetTy b1) (I.forgetK k2) (I.forgetTy b2) (I.forgetTy w) (I.forgetE e) (I.forgetRCo co) of
                            Is2 w2 e2 -> Just (Stepped (EUnpackCase (instTy (I.forgetTy b2) w2) e2 (I.forgetTy r) (substEs (Succ Zero) (shiftRepl Zero (typeRepl w2)) (I.forgetEs arms))) (SNestedCast v tags))
                _ -> Nothing
            _ -> Nothing
        Nothing -> stepFiniteIn sig cr g wg p >>=? \(Stepped p' st) -> Just (Stepped (EUnpackNested (I.forgetTy schema) p' (I.forgetTy r) (I.forgetEs arms)) (SNestedScrut st))
    _ -> stepFiniteIn sig cr g wg p >>=? \(Stepped p' st) -> Just (Stepped (EUnpackNested (I.forgetTy schema) p' (I.forgetTy r) (I.forgetEs arms)) (SNestedScrut st))
stepFiniteIn sig cr g wg (I.EUnpackCase schema p r arms) = case p of
    I.EPack _ w e -> case valueFiniteIn sig cr g wg e of
        Just v -> Just (Stepped (ECase TMultMany (I.forgetE e) (I.forgetTy r) (substEs Zero (typeRepl (I.forgetTy w)) (I.forgetEs arms))) (SOpenCasePack v))
        Nothing -> stepFiniteIn sig cr g wg p >>=? \(Stepped p' st) -> Just (Stepped (EUnpackCase (I.forgetTy schema) p' (I.forgetTy r) (I.forgetEs arms)) (SOpenCaseScrut st))
    I.ECastR (I.EPack source w e) co -> case valueFiniteIn sig cr g wg e of
        Just v -> case schema of
            I.TExists _ k2 b2 -> case source of
                I.TExists f k1 b1 ->
                    sameKindTagDec (I.forgetK k1) (I.forgetK k2) >>=? \tags ->
                        case pushedParts f (I.forgetK k1) (I.forgetTy b1) (I.forgetK k2) (I.forgetTy b2) (I.forgetTy w) (I.forgetE e) (I.forgetRCo co) of
                            Is2 w2 e2 -> Just (Stepped (ECase TMultMany e2 (I.forgetTy r) (substEs Zero (typeRepl w2) (I.forgetEs arms))) (SOpenCaseCast v tags))
                _ -> Nothing
            _ -> Nothing
        Nothing -> stepFiniteIn sig cr g wg p >>=? \(Stepped p' st) -> Just (Stepped (EUnpackCase (I.forgetTy schema) p' (I.forgetTy r) (I.forgetEs arms)) (SOpenCaseScrut st))
    _ -> stepFiniteIn sig cr g wg p >>=? \(Stepped p' st) -> Just (Stepped (EUnpackCase (I.forgetTy schema) p' (I.forgetTy r) (I.forgetEs arms)) (SOpenCaseScrut st))
stepFiniteIn _ _ _ _ (I.EUnpackPack _ _ w payload body) = Just (Stepped (openPackBody (I.forgetTy w) (I.forgetE payload) (I.forgetE body)) SUnpackPack)
stepFiniteIn _ _ _ _ (I.ELet _ _ e b) = Just (Stepped (substE Zero (termRepl (I.forgetE e)) (I.forgetE b)) SLet)
stepFiniteIn _ _ _ _ (I.EFix a e) = Just (Stepped (substE Zero (termRepl (EFix (I.forgetTy a) (I.forgetE e))) (I.forgetE e)) SFix)
stepFiniteIn _ _ _ _ (I.EVar _) = Nothing
stepFiniteIn _ _ _ _ (I.ELam _ _ _ _) = Nothing
stepFiniteIn _ _ _ _ (I.ELamR _ _ _ _ _) = Nothing
stepFiniteIn _ _ _ _ (I.ETLam _ _ _) = Nothing
stepFiniteIn _ _ _ _ (I.ECoLam _ _ _) = Nothing
stepFiniteIn _ _ _ _ (I.ECoLamR _ _ _) = Nothing
stepFiniteIn sig cr g wg (I.ECon d i ts ord xs kos es) =
    scanFiniteFieldsIn sig cr g wg ord es >>=? \case
        AllReady _ -> Nothing
        NextField (Is fs) st -> Just (Stepped (ECon d i (I.forgetTys ts) ord (I.forgetTys xs) (I.forgetRArgs kos) fs) (SConField st))
stepFiniteIn _ _ _ _ (I.ETy _) = Nothing
stepFiniteIn _ _ _ _ (I.EAbsurd _ _) = Nothing
stepFiniteIn _ _ _ _ (I.ESizeOrdLam _ _) = Nothing
stepFiniteIn _ _ _ _ (I.ESizeSubLam _ _ _) = Nothing
stepFiniteIn _ _ _ _ (I.ESizeOrdApp (I.ESizeOrdLam _ b) ev) = Just (Stepped (substE Zero (sizeOrdRepl (I.forgetSizeOrd ev)) (I.forgetE b)) SSizeOrdBeta)
stepFiniteIn sig cr g wg (I.ESizeOrdApp (I.ECastR (I.ESizeOrdLam (I.TSizeLt s i1 j1) b) rco) ev) =
    rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth u1 u2 dr) -> case u1 of
        TSizeArr (TSizeLt s1 i1' j1') _ -> case u2 of
            TSizeArr (TSizeLt s2 _ _) _ ->
                eqSizeSort s s1 >>=? \Refl ->
                    eqSizeSort s s2 >>=? \Refl ->
                        eqTy (I.forgetTy i1) i1' >>=? \Refl ->
                            eqTy (I.forgetTy j1) j1' >>=? \Refl ->
                                Just (Stepped (ECastR (ESizeOrdApp (ESizeOrdLam (TSizeLt s (I.forgetTy i1) (I.forgetTy j1)) (I.forgetE b)) (SOrdCast (I.forgetSizeOrd ev) (CoSizeOrdL (CoSym (CoSizeArrDom (I.forgetRCo rco)))) (CoSizeOrdR (CoSym (CoSizeArrDom (I.forgetRCo rco)))))) (RCoSizeArrCod (I.forgetRCo rco))) (SPushRSizeOrdAppLt dr))
            _ -> Nothing
        _ -> Nothing
stepFiniteIn sig cr g wg (I.ESizeOrdApp (I.ECastR (I.ESizeOrdLam (I.TSizeLe s i1 j1) b) rco) ev) =
    rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth u1 u2 dr) -> case u1 of
        TSizeArr (TSizeLe s1 i1' j1') _ -> case u2 of
            TSizeArr (TSizeLe s2 _ _) _ ->
                eqSizeSort s s1 >>=? \Refl ->
                    eqSizeSort s s2 >>=? \Refl ->
                        eqTy (I.forgetTy i1) i1' >>=? \Refl ->
                            eqTy (I.forgetTy j1) j1' >>=? \Refl ->
                                Just (Stepped (ECastR (ESizeOrdApp (ESizeOrdLam (TSizeLe s (I.forgetTy i1) (I.forgetTy j1)) (I.forgetE b)) (SOrdCast (I.forgetSizeOrd ev) (CoSizeOrdL (CoSym (CoSizeArrDom (I.forgetRCo rco)))) (CoSizeOrdR (CoSym (CoSizeArrDom (I.forgetRCo rco)))))) (RCoSizeArrCod (I.forgetRCo rco))) (SPushRSizeOrdAppLe dr))
            _ -> Nothing
        _ -> Nothing
stepFiniteIn sig cr g wg (I.ESizeOrdApp f ev) =
    stepFiniteIn sig cr g wg f >>=? \(Stepped f' st) -> Just (Stepped (ESizeOrdApp f' (I.forgetSizeOrd ev)) (SSizeOrdAppL st))
stepFiniteIn _ _ _ _ (I.ESizeSubApp (I.ESizeSubLam _ _ b) sc) = Just (Stepped (substE Zero (sizeSubRepl (I.forgetSizeSub sc)) (I.forgetE b)) SSizeSubBeta)
stepFiniteIn sig cr g wg (I.ESizeSubApp (I.ECastR (I.ESizeSubLam a1 b1 e) rco) sc) =
    rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth u1 u2 dr) -> case u1 of
        TSizeArr (TSizeSub a1' b1') _ -> case u2 of
            TSizeArr (TSizeSub _ _) _ ->
                eqTy (I.forgetTy a1) a1' >>=? \Refl ->
                    eqTy (I.forgetTy b1) b1' >>=? \Refl ->
                        Just (Stepped (ECastR (ESizeSubApp (ESizeSubLam (I.forgetTy a1) (I.forgetTy b1) (I.forgetE e)) (SubCast (I.forgetSizeSub sc) (CoSym (CoSizeArrDom (I.forgetRCo rco))))) (RCoSizeArrCod (I.forgetRCo rco))) (SPushRSizeSubApp dr))
            _ -> Nothing
        _ -> Nothing
stepFiniteIn sig cr g wg (I.ESizeSubApp f sc) =
    stepFiniteIn sig cr g wg f >>=? \(Stepped f' st) -> Just (Stepped (ESizeSubApp f' (I.forgetSizeSub sc)) (SSizeSubAppL st))
stepFiniteIn _ _ _ _ (I.EDelay _ _ _ _) = Nothing
stepFiniteIn _ _ _ _ (I.EForce j ev (I.EDelay _ _ _ body)) = Just (Stepped (ESizeOrdApp (ETApp (I.forgetE body) (I.forgetTy j)) (I.forgetSizeOrd ev)) SForceBeta)
stepFiniteIn sig cr g wg (I.EForce j ev d@(I.ECoerceSize v (I.SubDelay s _ _ _ _ le pw))) = case valueFiniteIn sig cr g wg v of
    Just vv -> Just (Stepped (ECoerceSize (EForce (I.forgetTy j) (SOrdTransLtLe s (I.forgetSizeOrd ev) (I.forgetSizeOrd le)) (I.forgetE v)) (instSizeSubDelay (I.forgetSizeSub pw) (I.forgetTy j) (I.forgetSizeOrd ev))) (SForceSubDelay vv))
    Nothing -> stepFiniteIn sig cr g wg d >>=? \(Stepped d' st) -> Just (Stepped (EForce (I.forgetTy j) (I.forgetSizeOrd ev) d') (SForceCong st))
stepFiniteIn sig cr g wg (I.EForce j ev d@(I.ECastR v rco)) = case delayValueFiniteIn sig cr g wg v of
    Just dv ->
        rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth u1 u2 dr) -> case u1 of
            TDelayed s1 _ _ -> case u2 of
                TDelayed s2 _ _ ->
                    eqSizeSort s1 s2 >>=? \Refl ->
                        Just (Stepped (ECastR (EForce (I.forgetTy j) (SOrdCast (I.forgetSizeOrd ev) (CoRefl (I.forgetTy j)) (CoSym (CoDelayedSize (I.forgetRCo rco)))) (I.forgetE v)) (RCoApp (RCoSub (CoDelayedFn (I.forgetRCo rco))) (CoRefl (I.forgetTy j)))) (SPushRForce dv dr))
                _ -> Nothing
            _ -> Nothing
    Nothing -> stepFiniteIn sig cr g wg d >>=? \(Stepped d' st) -> Just (Stepped (EForce (I.forgetTy j) (I.forgetSizeOrd ev) d') (SForceCong st))
stepFiniteIn sig cr g wg (I.EForce j ev d) =
    stepFiniteIn sig cr g wg d >>=? \(Stepped d' st) -> Just (Stepped (EForce (I.forgetTy j) (I.forgetSizeOrd ev) d') (SForceCong st))
stepFiniteIn sig cr g wg (I.ECoerceSize e sc) = case sc of
    I.SubRefl _ -> Just (Stepped (I.forgetE e) SCoerceSizeRefl)
    I.SubTrans s1 s2 -> Just (Stepped (ECoerceSize (ECoerceSize (I.forgetE e) (I.forgetSizeSub s1)) (I.forgetSizeSub s2)) SCoerceSizeTrans)
    I.SubCast sc0 co -> Just (Stepped (ECast (ECoerceSize (ECast (I.forgetE e) (CoSym (CoSizeSubL (I.forgetCo co)))) (I.forgetSizeSub sc0)) (CoSizeSubR (I.forgetCo co))) SCoerceSizeCast)
    I.SubFun _ _ _ _ _ -> stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ECoerceSize e' (I.forgetSizeSub sc)) (SCoerceSizeCong Refl st))
    I.SubDelay _ _ _ _ _ _ _ -> stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ECoerceSize e' (I.forgetSizeSub sc)) (SCoerceSizeCong Refl st))
    I.SSubVar _ -> Nothing

-- | Recognize a 'DelayValue' in a validated context @g@.
delayValueFiniteIn ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (v :: I.Expr (LocalScope g)) ->
    Maybe (DelayValue sig g (I.forgetE v))
delayValueFiniteIn _ _ _ _ (I.EDelay _ _ _ _) = Just DVDelay
delayValueFiniteIn sig cr g wg (I.ECoerceSize v (I.SubDelay _ _ _ _ _ _ _)) = DVCoerceDelay <$> valueFiniteIn sig cr g wg v
delayValueFiniteIn _ _ _ _ _ = Nothing

-- | A coercion with its two types.
data CoSynth (sig :: Sig) (g :: List Entry) (co :: Co) where
    CoSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> CoHas sig g co t1 t2 -> CoSynth sig g co

-- | Synthesize the two types of a coercion.
coSynth :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (co :: Co) -> Maybe (CoSynth sig g co)
coSynth sig roles g co = let cr = prepareRoles sig roles in validatedContext sig cr g >>=? \wg -> coSynthWithContext sig cr g wg co

coSynthWithContext :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (co :: Co) -> Maybe (CoSynth sig g co)
coSynthWithContext sig cr g wg co =
    I.elaborateCo (lenCtx g) (lenCtx g) co >>=? \(I.ImageCo (Is scoped) Refl) ->
        coSynthFinite sig cr g wg scoped

-- | Check scope-indexed nominal coercion syntax.
coSynthFinite :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (co :: I.Co (LocalScope g)) -> Maybe (CoSynth sig g (I.forgetCo co))
coSynthFinite sig cr g wg (I.CoRefl t) = synthFiniteKind sig cr g wg t >>=? \(SynthKind _ h) -> Just (CoSynth (I.forgetTy t) (I.forgetTy t) (CRefl h))
coSynthFinite sig cr g wg (I.CoSym co) = coSynthFinite sig cr g wg co >>=? \(CoSynth t1 t2 k) -> Just (CoSynth t2 t1 (CSym k))
coSynthFinite sig cr g wg (I.CoTrans co1 co2) =
    bindMaybeDep2
        (coSynthFinite sig cr g wg co1)
        (coSynthFinite sig cr g wg co2)
        (\(CoSynth t1 t2 k1) (CoSynth u1 u2 k2) -> eqTy t2 u1 >>=? \Refl -> Just (CoSynth t1 u2 (CTrans k1 k2)))
coSynthFinite _ _ g wg (I.CoVar x) =
    case lookupFinite g x of
        FoundEntry en l ->
            case en of
                ECoer t1 t2 -> Just (CoSynth t1 t2 (CVar l))
                ECoerR _ _ -> Nothing
                EType _ -> Nothing
                ETerm _ -> Nothing
                ERet _ -> Nothing
                ETypeR _ -> Nothing
                ESizeOrd _ -> Nothing
                ESizeSub _ _ -> Nothing
coSynthFinite sig cr g wg (I.CoFamily f i ts actual) =
    lookupDecl sig cr f >>=? \(Found decl l) -> case decl of
        MkFamilyDecl _ _ rules ->
            lookupAt rules i >>=? \(Found rule li) -> case rule of
                MkFamilyRule binds ps rhs ->
                    checkFiniteKArgs (checksForTypes sig cr g wg ts) binds [] >>=? \ka ->
                        case IP.reverseArguments ts of
                            I.ImageTys (Is env) Refl -> case IP.instantiateTys Zero IP.Root env (patternArgs Zero ps) of
                                I.ImageTys (Is lhs) Refl ->
                                    selectAt rules i (eraseTys (I.forgetTys lhs)) (eraseTys (I.forgetTys env)) li >>=? \chosen ->
                                        eqTys (I.forgetTys actual) (I.forgetTys lhs) >>=? \Refl ->
                                            case IP.instantiateTy Zero IP.Root env rhs of
                                                I.ImageTy (Is t) Refl -> Just (CoSynth (TFam f (I.forgetTys lhs)) (I.forgetTy t) (CFamily l li ka chosen))
        MkDecl _ _ -> Nothing
        MkCoDecl _ _ -> Nothing
        MkNewDecl _ _ -> Nothing
coSynthFinite sig cr g wg (I.CoFamilyCong f cs) =
    lookupDecl sig cr f >>=? \(Found decl l) -> case decl of
        MkFamilyDecl ks _ _ ->
            coArgsSynth sig cr g wg cs >>=? \(CoArgsSynth as bs es) ->
                kindCoArgs sig cr g wg cs as bs ks [] [] es >>=? \(KindedArgs ka kb) ->
                    Just (CoSynth (TFam f as) (TFam f bs) (CFamilyCong l es ka kb))
        MkDecl _ _ -> Nothing
        MkCoDecl _ _ -> Nothing
        MkNewDecl _ _ -> Nothing
coSynthFinite sig cr g wg (I.CoCon d kos) =
    coArgsSynth sig cr g wg kos >>=? \(CoArgsSynth ts1 ts2 ks) ->
        constructorKind sig cr d >>=? \kf ->
            constructorArguments sig cr g wg kos ks (TCon d) kf LeftEnd >>=? \(SynthKind _ h1) ->
                constructorArguments sig cr g wg kos ks (TCon d) kf RightEnd >>=? \(SynthKind _ h2) ->
                    Just (CoSynth (tConApp d ts1) (tConApp d ts2) (CCon ks h1 h2))
coSynthFinite sig cr g wg (I.CoApp c1 c2) =
    bindMaybeDep2 (coSynthFinite sig cr g wg c1) (coSynthFinite sig cr g wg c2) $ \(CoSynth f1 f2 d1) (CoSynth a1 a2 d2) ->
        bindMaybeDep2 (applicationKind a1 (nominalKind sig cr g wg c1 f1 d1 LeftEnd) (\dom -> nominalAt sig cr g wg c2 a1 dom d2 LeftEnd)) (applicationKind a2 (nominalKind sig cr g wg c1 f2 d1 RightEnd) (\dom -> nominalAt sig cr g wg c2 a2 dom d2 RightEnd)) $ \(SynthKind _ hk1) (SynthKind _ hk2) ->
            Just (CoSynth (TApp f1 a1) (TApp f2 a2) (CApp d1 d2 hk1 hk2))
coSynthFinite sig cr g wg (I.CoCApp c0 c1 c2) =
    coSynthFinite sig cr g wg c0 >>=? \(CoSynth f1 f2 d0) ->
        bindMaybeDep2
            (coApplicationKind sig cr g wg c1 (nominalKind sig cr g wg c0 f1 d0 LeftEnd))
            (coApplicationKind sig cr g wg c2 (nominalKind sig cr g wg c0 f2 d0 RightEnd))
            $ \(SynthKind _ hk1) (SynthKind _ hk2) ->
                Just (CoSynth (TCApp f1 (I.forgetCo c1)) (TCApp f2 (I.forgetCo c2)) (CCApp d0 hk1 hk2))
coSynthFinite sig cr g wg (I.CoAppL co) = coSynthFinite sig cr g wg co >>=? \(CoSynth t1 t2 d) -> coAppLSynth sig cr g wg co t1 t2 d
coSynthFinite sig cr g wg (I.CoAppR co) = coSynthFinite sig cr g wg co >>=? \(CoSynth t1 t2 d) -> coAppRSynth sig cr g wg co t1 t2 d
coSynthFinite sig cr g wg (I.CoPro d i ts kos) =
    coArgsSynth sig cr g wg kos >>=? \(CoArgsSynth fs1 fs2 ks) ->
        promotedEnd sig cr g wg d i ts kos ks LeftEnd >>=? \(SynthKind _ h1) ->
            promotedEnd sig cr g wg d i ts kos ks RightEnd >>=? \(SynthKind _ h2) ->
                Just (CoSynth (TPro d i (I.forgetTys ts) fs1) (TPro d i (I.forgetTys ts) fs2) (CPro ks h1 h2))
coSynthFinite sig cr g wg (I.CoStep e e') =
    case relCtxLength g of
        Refl ->
            stepFiniteIn sig cr (relCtx g) (relWfCtx g wg) e >>=? \(Stepped e'' st) ->
                eqE e'' (I.forgetE e') >>=? \Refl ->
                    synthFinite sig cr (relCtx g) (relWfCtx g wg) e' >>=? \(Synth t' de') ->
                        synthFinite sig cr (relCtx g) (relWfCtx g wg) e >>=? \(Synth t de) ->
                            eqTy t t' >>=? \Refl ->
                                Just (CoSynth (TTm (I.forgetE e)) (reflect (I.forgetE e')) (CStep st de' de))
coSynthFinite sig cr g wg (I.CoNth k co) = coSynthFinite sig cr g wg co >>=? \(CoSynth t1 t2 dco) -> nthSynth k t1 t2 dco
coSynthFinite sig cr g wg (I.CoCaseR q i k1 k2 r s ks) =
    coSynthFinite sig cr g wg i >>=? \(CoSynth i1 i2 di) ->
        coSynthFinite sig cr g wg r >>=? \(CoSynth r1 r2 dr) ->
            coSynthFinite sig cr g wg s >>=? \(CoSynth s1 s2 ds) ->
                coArgsSynth sig cr g wg ks >>=? \(CoArgsSynth as bs dks) ->
                    synthEndArms sig cr g wg ks as bs dks >>=? \(ArmsPair left right) ->
                        retainedEnd sig cr g wg q i i1 di LeftEnd k1 r r1 dr LeftEnd s s1 ds LeftEnd as left >>=? \dl ->
                            retainedEnd sig cr g wg q i i2 di RightEnd k2 r r2 dr RightEnd s s2 ds RightEnd bs right >>=? \du ->
                                Just (CoSynth (TTm (retainedCaseTerm (I.forgetTy q) i1 (I.forgetCo k1) r1 s1 as)) (TTm (retainedCaseTerm (I.forgetTy q) i2 (I.forgetCo k2) r2 s2 bs)) (CCaseR di dr ds dks dl du))
coSynthFinite sig cr g wg (I.CoCase q r s ks) =
    coSynthFinite sig cr g wg r >>=? \(CoSynth r1 r2 dr) ->
        coSynthFinite sig cr g wg s >>=? \(CoSynth s1 s2 ds) ->
            coArgsSynth sig cr g wg ks >>=? \(CoArgsSynth as bs dks) ->
                synthEndArms sig cr g wg ks as bs dks >>=? \(ArmsPair left right) ->
                    ordinaryEnd sig cr g wg q r r1 dr LeftEnd s s1 ds LeftEnd as left >>=? \dl ->
                        ordinaryEnd sig cr g wg q r r2 dr RightEnd s s2 ds RightEnd bs right >>=? \du ->
                            Just (CoSynth (TTm (caseTerm (I.forgetTy q) r1 s1 as)) (TTm (caseTerm (I.forgetTy q) r2 s2 bs)) (CCase dr ds dks dl du))
coSynthFinite sig cr g wg (I.CoCall f kos) =
    coArgsSynth sig cr g wg kos >>=? \(CoArgsSynth ts1 ts2 ks) ->
        synthRelevant sig cr g wg f >>=? \hf ->
            callArguments sig cr g wg kos ks (I.forgetE f) hf LeftEnd >>=? \(Synth _ d1) ->
                callArguments sig cr g wg kos ks (I.forgetE f) hf RightEnd >>=? \(Synth _ d2) ->
                    Just (CoSynth (reflect (applyArgs (I.forgetE f) (unreflects ts1))) (reflect (applyArgs (I.forgetE f) (unreflects ts2))) (CCall ks d1 d2))
coSynthFinite _ _ _ _ (I.CoFunExt _ _ _ _) = Nothing
coSynthFinite sig cr g wg (I.CoMultMul c1 c2) =
    bindMaybeDep2
        (coSynthFinite sig cr g wg c1)
        (coSynthFinite sig cr g wg c2)
        (\(CoSynth p1 p2 d1) (CoSynth q1 q2 d2) -> Just (CoSynth (TMultMul p1 q1) (TMultMul p2 q2) (CMultMul d1 d2)))
coSynthFinite sig cr g wg (I.CoSelMult co) = coSynthFinite sig cr g wg co >>=? \(CoSynth t1 t2 d) -> coSelMultSynth t1 t2 d
coSynthFinite sig cr g wg (I.CoSelMultR rco) = rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth t1 t2 d) -> coSelMultRSynth t1 t2 d
coSynthFinite sig cr g wg (I.CoArr tm mf cpi c1 c2) =
    checkFiniteKind sig cr g wg mf (KTy TMatchability) >>=? \km ->
        coSynthFinite sig cr g wg cpi >>=? \(CoSynth mp1 mp2 dp) ->
            bindMaybeDep2
                (coSynthFinite sig cr g wg c1)
                (coSynthFinite sig cr g wg c2)
                (\(CoSynth a1 a2 d1) (CoSynth b1 b2 d2) -> Just (CoSynth (TArr tm (I.forgetTy mf) mp1 a1 b1) (TArr tm (I.forgetTy mf) mp2 a2 b2) (CArr km dp d1 d2)))
coSynthFinite sig cr g wg (I.CoAllD tm cm kco cb) =
    coSynthFinite sig cr g wg cm >>=? \(CoSynth mf1 mf2 dm) ->
        nominalAt sig cr g wg cm mf1 (KTy TMatchability) dm LeftEnd >>=? \km1 ->
            nominalAt sig cr g wg cm mf2 (KTy TMatchability) dm RightEnd >>=? \km2 ->
                kcoSynthFinite sig cr g wg kco >>=? \(KCoSynth k1 k2 dk) ->
                    sameKindTagDec k1 k2 >>=? \skt ->
                        kcoWfKind sig cr g wg kco k1 dk LeftEnd >>=? \wk1 ->
                            kcoWfKind sig cr g wg kco k2 dk RightEnd >>=? \wk2 ->
                                let g' = EType k1 : g
                                    wg' = ExtendCtx (TypeEntry wk1) wg
                                 in coSynthFinite sig cr g' wg' cb >>=? \(CoSynth b1 b2 db) ->
                                        nominalAt sig cr g' wg' cb b1 KType db LeftEnd >>=? \kb1 ->
                                            nominalAt sig cr g' wg' cb b2 KType db RightEnd >>=? \kb2 ->
                                                Just (CoSynth (TAll tm mf1 k1 b1) (TAll tm mf2 k2 (adjustAllBody k1 (I.forgetKCo kco) b2)) (CAllD skt dm km1 km2 dk wk1 wk2 kb1 kb2 db))
coSynthFinite sig cr g wg (I.CoAll tm mf k co) =
    checkFiniteKind sig cr g wg mf (KTy TMatchability) >>=? \km ->
        wfFiniteKind sig cr g wg k >>=? \wk ->
            coSynthFinite sig cr (EType (I.forgetK k) : g) (ExtendCtx (TypeEntry wk) wg) co >>=? \(CoSynth b1 b2 d) -> Just (CoSynth (TAll tm (I.forgetTy mf) (I.forgetK k) b1) (TAll tm (I.forgetTy mf) (I.forgetK k) b2) (CAll km wk d))
coSynthFinite sig cr g wg (I.CoExists flag scoped) =
    coSynthFinite sig cr g wg scoped >>=? \(CoSynth t1 t2 d) -> coExistsSynth sig cr g wg flag scoped t1 t2 d
coSynthFinite sig cr g wg (I.CoPi tm vl vr mp a co) =
    sameRetVis vl vr >>=? \compat ->
        checkFiniteKind sig cr g wg mp (KTy TMultiplicity) >>=? \kmp ->
            checkFiniteKind sig cr g wg a KType >>=? \ka ->
                coSynthFinite sig cr (ERet (I.forgetTy a) : g) (ExtendCtx (RetEntry (LiftedResult ka)) wg) co >>=? \(CoSynth b1 b2 d) ->
                    nominalAt sig cr (ERet (I.forgetTy a) : g) (ExtendCtx (RetEntry (LiftedResult ka)) wg) co b1 KType d LeftEnd >>=? \kb1 ->
                        nominalAt sig cr (ERet (I.forgetTy a) : g) (ExtendCtx (RetEntry (LiftedResult ka)) wg) co b2 KType d RightEnd >>=? \kb2 ->
                            Just (CoSynth (mkRetFun tm vl (I.forgetTy mp) (I.forgetTy a) b1) (mkRetFun tm vr (I.forgetTy mp) (I.forgetTy a) b2) (CPi compat kmp ka kb1 kb2 d))
coSynthFinite sig cr g wg (I.CoPiD tm vl vr cpi c1 c2) =
    sameRetVis vl vr >>=? \compat ->
        coSynthFinite sig cr g wg cpi >>=? \(CoSynth mp1 mp2 dp) ->
            nominalAt sig cr g wg cpi mp1 (KTy TMultiplicity) dp LeftEnd >>=? \kmp1 ->
                nominalAt sig cr g wg cpi mp2 (KTy TMultiplicity) dp RightEnd >>=? \kmp2 ->
                    coSynthFinite sig cr g wg c1 >>=? \(CoSynth a1 a2 d1) ->
                        nominalAt sig cr g wg c1 a1 KType d1 LeftEnd >>=? \ka1 ->
                            nominalAt sig cr g wg c1 a2 KType d1 RightEnd >>=? \ka2 ->
                                coSynthFinite sig cr (ERet a1 : g) (ExtendCtx (RetEntry (LiftedResult ka1)) wg) c2 >>=? \(CoSynth b1 b2 d2) ->
                                    nominalAt sig cr (ERet a1 : g) (ExtendCtx (RetEntry (LiftedResult ka1)) wg) c2 b1 KType d2 LeftEnd >>=? \kb1 ->
                                        nominalAt sig cr (ERet a1 : g) (ExtendCtx (RetEntry (LiftedResult ka1)) wg) c2 b2 KType d2 RightEnd >>=? \kb2 ->
                                            Just (CoSynth (mkRetFun tm vl mp1 a1 b1) (mkRetFun tm vr mp2 a2 (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero (I.forgetCo c1)))))) (CPiD compat dp kmp1 kmp2 d1 ka1 ka2 kb1 kb2 d2))
coSynthFinite sig cr g wg (I.CoCoArr e1 e2 b) =
    coSynthFinite sig cr g wg e1 >>=? \(CoSynth t1 t2 d1) ->
        coSynthFinite sig cr g wg e2 >>=? \(CoSynth s1 s2 d2) ->
            nominalKind sig cr g wg e1 t1 d1 LeftEnd >>=? \(SynthKind _ kt1) ->
                nominalKind sig cr g wg e2 s1 d2 LeftEnd >>=? \(SynthKind _ ks1) ->
                    nominalKind sig cr g wg e1 t2 d1 RightEnd >>=? \(SynthKind _ kt2) ->
                        nominalKind sig cr g wg e2 s2 d2 RightEnd >>=? \(SynthKind _ ks2) ->
                            let g' = ECoer t1 s1 : g
                                wg' = ExtendCtx (NomEntry kt1 ks1) wg
                             in coSynthFinite sig cr g' wg' b >>=? \(CoSynth b1 b2 db) ->
                                    nominalAt sig cr g' wg' b b1 KType db LeftEnd >>=? \kb1 ->
                                        nominalAt sig cr g' wg' b b2 KType db RightEnd >>=? \kb2 ->
                                            devoidDec (True : []) (I.forgetCo b) >>=? \ad ->
                                                let eta = CoTrans (CoTrans (shiftCo Zero (I.forgetCo e1)) (CoVar Zero)) (CoSym (shiftCo Zero (I.forgetCo e2)))
                                                 in Just (CoSynth (TCoArr t1 s1 b1) (TCoArr t2 s2 (instCo (shiftTy (Succ Zero) b2) eta)) (CCoArr kt1 ks1 kt2 ks2 kb1 kb2 d1 d2 db ad))
coSynthFinite sig cr g wg (I.CoPiDom co) = coSynthFinite sig cr g wg co >>=? \(CoSynth t1 t2 d) -> coPiDomSynth t1 t2 d
coSynthFinite sig cr g wg (I.CoDom co) = coSynthFinite sig cr g wg co >>=? \(CoSynth t1 t2 d) -> coDomSynth t1 t2 d
coSynthFinite sig cr g wg (I.CoCod co) = coSynthFinite sig cr g wg co >>=? \(CoSynth t1 t2 d) -> coCodSynth t1 t2 d
coSynthFinite sig cr g wg (I.CoInst co arg) =
    coSynthFinite sig cr g wg co >>=? \(CoSynth t1 t2 d) ->
        coSynthFinite sig cr g wg arg >>=? \(CoSynth a1 a2 darg) ->
            coInstSynth sig cr g wg arg t1 t2 a1 a2 d darg
coSynthFinite sig cr g wg (I.CoInstR co arg) =
    coSynthFinite sig cr g wg co >>=? \(CoSynth t1 t2 d) ->
        coSynthFinite sig cr g wg arg >>=? \(CoSynth a1 a2 darg) ->
            coInstRSynth sig cr g wg arg t1 t2 a1 a2 d darg
coSynthFinite sig cr g wg (I.CoCoInst co c1 c2) =
    coSynthFinite sig cr g wg co >>=? \(CoSynth t1 t2 d) ->
        coSynthFinite sig cr g wg c1 >>=? \(CoSynth u1 v1 d1) ->
            coSynthFinite sig cr g wg c2 >>=? \(CoSynth u2 v2 d2) ->
                coCoInstSynth (I.forgetCo c1) (I.forgetCo c2) t1 t2 u1 v1 u2 v2 d d1 d2
coSynthFinite sig cr g wg (I.CoGReflFun h kco) =
    kcoSynthFinite sig cr g wg kco >>=? \(KCoSynth k1 k2 d) ->
        tcastKindSynth sig cr g wg h k1 k2 d >>=? \(SynthKind _ kt) -> case kt of
            KCast{} -> Just (CoSynth (I.forgetTy h) (TCast (I.forgetTy h) (I.forgetKCo kco)) (CGReflFun kt))
coSynthFinite sig cr g wg (I.CoGRefl t co) = synthFiniteKind sig cr g wg t >>=? \(SynthKind k kt) -> coGReflSynth sig cr g wg t co k kt (coSynthFinite sig cr g wg co)
coSynthFinite sig cr g wg (I.CoFieldR j k xs kos es rco) =
    rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth t1 t2 drco) -> fieldRSynth sig cr j k (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es) (I.forgetRCo rco) t1 t2 drco (\ss env -> checkFiniteSlots sig cr g wg ss xs kos es env)
coSynthFinite sig cr g wg (I.CoCoArrL rco) = rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth t1 t2 drco) -> coArrLSynth t1 t2 drco
coSynthFinite sig cr g wg (I.CoCoArrR rco) = rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth t1 t2 drco) -> coArrRSynth t1 t2 drco
coSynthFinite sig cr g wg (I.CoKindDom kco) = kcoSynthFinite sig cr g wg kco >>=? \(KCoSynth k1 k2 dk) -> coKindDomSynth k1 k2 dk
coSynthFinite sig cr g wg (I.CoLam tm mp ca cb) =
    checkFiniteKind sig cr g wg mp (KTy TMultiplicity) >>=? \kmp ->
        coSynthFinite sig cr g wg ca >>=? \(CoSynth a1 a2 da) ->
            nominalAt sig cr g wg ca a1 KType da LeftEnd >>=? \ka1 ->
                nominalAt sig cr g wg ca a2 KType da RightEnd >>=? \ka2 ->
                    let g1 = ETerm a1 : g
                        wg1 = ExtendCtx (TermEntry (LiftedResult ka1)) wg
                     in coSynthFinite sig cr g1 wg1 cb >>=? \(CoSynth u1 u2 db) ->
                            endTerm sig cr g1 wg1 cb u1 db LeftEnd >>=? \(Synth r1 du1) ->
                                freshDecTy Zero r1 >>=? \fr1 ->
                                    endTerm sig cr g1 wg1 cb u2 db RightEnd >>=? \(Synth r2 du2) ->
                                        freshDecTy Zero r2 >>=? \fr2 ->
                                            Just (CoSynth (TTm (ELam tm (I.forgetTy mp) a1 (unreflect u1))) (TTm (ELam tm (I.forgetTy mp) a2 (adjustLamBody (I.forgetCo ca) (unreflect u2)))) (CLam kmp da ka1 ka2 db du1 fr1 du2 fr2))
coSynthFinite sig cr g wg (I.CoLamR tm vl vr mp ca cb) =
    sameRetVis vl vr >>=? \compat ->
        checkFiniteKind sig cr g wg mp (KTy TMultiplicity) >>=? \kmp ->
            coSynthFinite sig cr g wg ca >>=? \(CoSynth a1 a2 da) ->
                nominalAt sig cr g wg ca a1 KType da LeftEnd >>=? \ka1 ->
                    nominalAt sig cr g wg ca a2 KType da RightEnd >>=? \ka2 ->
                        let g1 = ERet a1 : g
                            wg1 = ExtendCtx (RetEntry (LiftedResult ka1)) wg
                            g1Rel = ERet a1 : relCtx g
                            wg1Rel = relWfCtx g1 wg1
                         in coSynthFinite sig cr g1 wg1 cb >>=? \(CoSynth u1 u2 db) ->
                                endTerm sig cr g1 wg1 cb u1 db LeftEnd >>=? \(Synth r1 du1) ->
                                    liftedEndKind sig g1Rel (unreflect u1) r1 wg1Rel du1 >>=? \kr1 ->
                                        endTerm sig cr g1 wg1 cb u2 db RightEnd >>=? \(Synth r2 du2) ->
                                            liftedEndKind sig g1Rel (unreflect u2) r2 wg1Rel du2 >>=? \kr2 ->
                                                Just (CoSynth (TTm (ELamR tm vl (I.forgetTy mp) a1 (unreflect u1))) (TTm (ELamR tm vr (I.forgetTy mp) a2 (adjustLamBody (I.forgetCo ca) (unreflect u2)))) (CLamR compat kmp da ka1 ka2 db kr1 du1 kr2 du2))
coSynthFinite sig cr g wg (I.CoTLam tm kco cb) =
    kcoSynthFinite sig cr g wg kco >>=? \(KCoSynth k1 k2 dk) ->
        sameKindTagDec k1 k2 >>=? \skt ->
            kcoWfKind sig cr g wg kco k1 dk LeftEnd >>=? \wk1 ->
                kcoWfKind sig cr g wg kco k2 dk RightEnd >>=? \wk2 ->
                    let g1 = EType k1 : g
                        wg1 = ExtendCtx (TypeEntry wk1) wg
                        g1Rel = EType k1 : relCtx g
                        wg1Rel = ExtendCtx (TypeEntry (relWkWfKind g wk1)) (relWfCtx g wg)
                     in coSynthFinite sig cr g1 wg1 cb >>=? \(CoSynth u1 u2 db) ->
                            case relCtxLength g of
                                Refl ->
                                    let dbRel = rxCo (RSame (relaxAll g)) db
                                     in nominalKind sig cr g1Rel wg1Rel cb u1 dbRel LeftEnd >>=? \case
                                            SynthKind (KTy r1) ku1 ->
                                                endTermIn sig cr g1Rel wg1Rel cb u1 r1 dbRel ku1 LeftEnd >>=? \du1 ->
                                                    liftedEndKind sig g1Rel (unreflect u1) r1 wg1Rel du1 >>=? \kr1 ->
                                                        nominalKind sig cr g1Rel wg1Rel cb u2 dbRel RightEnd >>=? \case
                                                            SynthKind (KTy r2) ku2 ->
                                                                endTermIn sig cr g1Rel wg1Rel cb u2 r2 dbRel ku2 RightEnd >>=? \du2 ->
                                                                    liftedEndKind sig g1Rel (unreflect u2) r2 wg1Rel du2 >>=? \kr2 ->
                                                                        Just (CoSynth (TTm (ETLam tm k1 (unreflect u1))) (TTm (ETLam tm k2 (adjustTLamBody k1 (I.forgetKCo kco) (unreflect u2)))) (CTLam skt dk wk1 wk2 db kr1 du1 kr2 du2))
                                                            _ -> Nothing
                                            _ -> Nothing
coSynthFinite sig cr g wg (I.CoCoLam e1 e2 cb) =
    coSynthFinite sig cr g wg e1 >>=? \(CoSynth t1 t2 d1) ->
        coSynthFinite sig cr g wg e2 >>=? \(CoSynth s1 s2 d2) ->
            nominalKind sig cr g wg e1 t1 d1 LeftEnd >>=? \(SynthKind _ kt1) ->
                nominalKind sig cr g wg e2 s1 d2 LeftEnd >>=? \(SynthKind _ ks1) ->
                    nominalKind sig cr g wg e1 t2 d1 RightEnd >>=? \(SynthKind _ kt2) ->
                        nominalKind sig cr g wg e2 s2 d2 RightEnd >>=? \(SynthKind _ ks2) ->
                            let g1 = ECoer t1 s1 : g
                                wg1 = ExtendCtx (NomEntry kt1 ks1) wg
                                g1Rel = ECoer t1 s1 : relCtx g
                                wg1Rel = relWfCtx g1 wg1
                             in coSynthFinite sig cr g1 wg1 cb >>=? \(CoSynth u1 u2 db) ->
                                    devoidDec (True : []) (I.forgetCo cb) >>=? \ad ->
                                        endTerm sig cr g1 wg1 cb u1 db LeftEnd >>=? \(Synth r1 du1) ->
                                            liftedEndKind sig g1Rel (unreflect u1) r1 wg1Rel du1 >>=? \kr1 ->
                                                endTerm sig cr g1 wg1 cb u2 db RightEnd >>=? \(Synth r2 du2) ->
                                                    liftedEndKind sig g1Rel (unreflect u2) r2 wg1Rel du2 >>=? \kr2 ->
                                                        Just (CoSynth (TTm (ECoLam t1 s1 (unreflect u1))) (TTm (ECoLam t2 s2 (adjustCoLamBody (I.forgetCo e1) (I.forgetCo e2) (unreflect u2)))) (CCoLam kt1 ks1 kt2 ks2 d1 d2 db ad kr1 du1 kr2 du2))
coSynthFinite sig cr g wg (I.CoFix ca cb) =
    coSynthFinite sig cr g wg ca >>=? \(CoSynth a1 a2 da) ->
        nominalAt sig cr g wg ca a1 KType da LeftEnd >>=? \ka1 ->
            nominalAt sig cr g wg ca a2 KType da RightEnd >>=? \ka2 ->
                let g1 = ETerm a1 : g
                    wg1 = ExtendCtx (TermEntry (LiftedResult ka1)) wg
                 in coSynthFinite sig cr g1 wg1 cb >>=? \(CoSynth u1 u2 db) ->
                        endTerm sig cr g1 wg1 cb u1 db LeftEnd >>=? \(Synth r1 du1) ->
                            eqTy r1 (shiftTy Zero a1) >>=? \Refl ->
                                endTerm sig cr g1 wg1 cb u2 db RightEnd >>=? \(Synth r2 du2) ->
                                    eqTy r2 (shiftTy Zero a1) >>=? \Refl ->
                                        Just (CoSynth (TTm (EFix a1 (unreflect u1))) (TTm (EFix a2 (adjustFixBody (I.forgetCo ca) (unreflect u2)))) (CFix da ka1 ka2 db du1 du2))
coSynthFinite sig cr g wg (I.CoLet mp ca ce cb) =
    checkFiniteKind sig cr g wg mp (KTy TMultiplicity) >>=? \kmp ->
        coSynthFinite sig cr g wg ca >>=? \(CoSynth a1 a2 da) ->
            nominalAt sig cr g wg ca a1 KType da LeftEnd >>=? \ka1 ->
                nominalAt sig cr g wg ca a2 KType da RightEnd >>=? \ka2 ->
                    coSynthFinite sig cr g wg ce >>=? \(CoSynth v1 v2 de) ->
                        endTerm sig cr g wg ce v1 de LeftEnd >>=? \(Synth tv1 dv1) ->
                            eqTy tv1 a1 >>=? \Refl ->
                                endTerm sig cr g wg ce v2 de RightEnd >>=? \(Synth tv2 dv2) ->
                                    eqTy tv2 a2 >>=? \Refl ->
                                        let g1 = ETerm a1 : g
                                            wg1 = ExtendCtx (TermEntry (LiftedResult ka1)) wg
                                         in coSynthFinite sig cr g1 wg1 cb >>=? \(CoSynth u1 u2 db) ->
                                                endTerm sig cr g1 wg1 cb u1 db LeftEnd >>=? \(Synth r1 du1) ->
                                                    freshDecTy Zero r1 >>=? \fr1 ->
                                                        letIndexDec (I.forgetTy mp) (unreflect u1) >>=? \li1 ->
                                                            endTerm sig cr g1 wg1 cb u2 db RightEnd >>=? \(Synth r2 du2) ->
                                                                freshDecTy Zero r2 >>=? \fr2 ->
                                                                    letIndexDec (I.forgetTy mp) (unreflect u2) >>=? \li2 ->
                                                                        Just (CoSynth (TTm (ELet (I.forgetTy mp) a1 (unreflect v1) (unreflect u1))) (TTm (ELet (I.forgetTy mp) a2 (unreflect v2) (adjustLamBody (I.forgetCo ca) (unreflect u2)))) (CLet kmp da ka1 ka2 de dv1 dv2 db du1 fr1 li1 du2 fr2 li2))
coSynthFinite sig cr g wg (I.CoAbsurd dr c1 c2) =
    coSynthFinite sig cr g wg dr >>=? \(CoSynth r1 r2 ddr) ->
        nominalAt sig cr g wg dr r1 KType ddr LeftEnd >>=? \kr1 ->
            nominalAt sig cr g wg dr r2 KType ddr RightEnd >>=? \kr2 ->
                case relCtxLength g of
                    Refl ->
                        coSynthFinite sig cr (relCtx g) (relWfCtx g wg) c1 >>=? \(CoSynth t1 s1 dc1) ->
                            apartDec t1 s1 >>=? \ap1 ->
                                coSynthFinite sig cr (relCtx g) (relWfCtx g wg) c2 >>=? \(CoSynth t2 s2 dc2) ->
                                    apartDec t2 s2 >>=? \ap2 ->
                                        Just (CoSynth (TTm (EAbsurd r1 (I.forgetCo c1))) (TTm (EAbsurd r2 (I.forgetCo c2))) (CAbsurd ddr kr1 kr2 dc1 ap1 dc2 ap2))
coSynthFinite sig cr g wg (I.CoSizeUp c) =
    coSynthFinite sig cr g wg c >>=? \(CoSynth i1 i2 d) -> Just (CoSynth (TSizeUp i1) (TSizeUp i2) (CSizeUp d))
coSynthFinite sig cr g wg (I.CoSizeUpDom c) =
    coSynthFinite sig cr g wg c >>=? \case
        CoSynth (TSizeUp i1) (TSizeUp i2) d -> Just (CoSynth i1 i2 (CSizeUpDom d))
        _ -> Nothing
coSynthFinite sig cr g wg (I.CoSizeMax c1 c2) =
    bindMaybeDep2 (coSynthFinite sig cr g wg c1) (coSynthFinite sig cr g wg c2) $ \(CoSynth i1 i2 d1) (CoSynth j1 j2 d2) ->
        Just (CoSynth (TSizeMax i1 j1) (TSizeMax i2 j2) (CSizeMax d1 d2))
coSynthFinite sig cr g wg (I.CoSizeFin c) =
    coSynthFinite sig cr g wg c >>=? \(CoSynth i1 i2 d) -> Just (CoSynth (TSizeFin i1) (TSizeFin i2) (CSizeFin d))
coSynthFinite sig cr g wg (I.CoSizeFinDom c) =
    coSynthFinite sig cr g wg c >>=? \case
        CoSynth (TSizeFin i1) (TSizeFin i2) d -> Just (CoSynth i1 i2 (CSizeFinDom d))
        _ -> Nothing
coSynthFinite sig cr g wg (I.CoSizeLt s c1 c2) =
    bindMaybeDep2 (coSynthFinite sig cr g wg c1) (coSynthFinite sig cr g wg c2) $ \(CoSynth i1 i2 d1) (CoSynth j1 j2 d2) ->
        Just (CoSynth (TSizeLt s i1 j1) (TSizeLt s i2 j2) (CSizeLt d1 d2))
coSynthFinite sig cr g wg (I.CoSizeLe s c1 c2) =
    bindMaybeDep2 (coSynthFinite sig cr g wg c1) (coSynthFinite sig cr g wg c2) $ \(CoSynth i1 i2 d1) (CoSynth j1 j2 d2) ->
        Just (CoSynth (TSizeLe s i1 j1) (TSizeLe s i2 j2) (CSizeLe d1 d2))
coSynthFinite sig cr g wg (I.CoSizeOrdL c) =
    coSynthFinite sig cr g wg c >>=? \case
        CoSynth (TSizeLt _ i1 _) (TSizeLt _ i2 _) d -> Just (CoSynth i1 i2 (CSizeOrdLtL d))
        CoSynth (TSizeLe _ i1 _) (TSizeLe _ i2 _) d -> Just (CoSynth i1 i2 (CSizeOrdLeL d))
        _ -> Nothing
coSynthFinite sig cr g wg (I.CoSizeOrdR c) =
    coSynthFinite sig cr g wg c >>=? \case
        CoSynth (TSizeLt _ _ j1) (TSizeLt _ _ j2) d -> Just (CoSynth j1 j2 (CSizeOrdLtR d))
        CoSynth (TSizeLe _ _ j1) (TSizeLe _ _ j2) d -> Just (CoSynth j1 j2 (CSizeOrdLeR d))
        _ -> Nothing
coSynthFinite sig cr g wg (I.CoSizeSub c1 c2) =
    bindMaybeDep2 (coSynthFinite sig cr g wg c1) (coSynthFinite sig cr g wg c2) $ \(CoSynth a1 a2 d1) (CoSynth b1 b2 d2) ->
        Just (CoSynth (TSizeSub a1 b1) (TSizeSub a2 b2) (CSizeSub d1 d2))
coSynthFinite sig cr g wg (I.CoSizeSubL c) =
    coSynthFinite sig cr g wg c >>=? \case
        CoSynth (TSizeSub a1 _) (TSizeSub a2 _) d -> Just (CoSynth a1 a2 (CSizeSubL d))
        _ -> Nothing
coSynthFinite sig cr g wg (I.CoSizeSubR c) =
    coSynthFinite sig cr g wg c >>=? \case
        CoSynth (TSizeSub _ b1) (TSizeSub _ b2) d -> Just (CoSynth b1 b2 (CSizeSubR d))
        _ -> Nothing
coSynthFinite sig cr g wg (I.CoDelayed s c1 c2) =
    bindMaybeDep2 (coSynthFinite sig cr g wg c1) (coSynthFinite sig cr g wg c2) $ \(CoSynth i1 i2 d1) (CoSynth f1 f2 d2) ->
        Just (CoSynth (TDelayed s i1 f1) (TDelayed s i2 f2) (CDelayed d1 d2))
coSynthFinite sig cr g wg (I.CoDelayedSize r) =
    rcoSynthFinite sig cr g wg r >>=? \case
        RCoSynth (TDelayed _ i1 _) (TDelayed _ i2 _) d -> Just (CoSynth i1 i2 (CDelayedSize d))
        _ -> Nothing
coSynthFinite sig cr g wg (I.CoDelayedFn r) =
    rcoSynthFinite sig cr g wg r >>=? \case
        RCoSynth (TDelayed _ _ f1) (TDelayed _ _ f2) d -> Just (CoSynth f1 f2 (CDelayedFn d))
        _ -> Nothing
coSynthFinite sig cr g wg (I.CoSizeArr c1 c2) =
    bindMaybeDep2 (coSynthFinite sig cr g wg c1) (coSynthFinite sig cr g wg c2) $ \(CoSynth p1 p2 d1) (CoSynth b1 b2 d2) ->
        Just (CoSynth (TSizeArr p1 b1) (TSizeArr p2 b2) (CSizeArr d1 d2))
coSynthFinite sig cr g wg (I.CoSizeArrDom r) =
    rcoSynthFinite sig cr g wg r >>=? \case
        RCoSynth (TSizeArr p1 _) (TSizeArr p2 _) d -> Just (CoSynth p1 p2 (CSizeArrDom d))
        _ -> Nothing
coSynthFinite sig cr g wg (I.CoSizeArrCod c) =
    coSynthFinite sig cr g wg c >>=? \case
        CoSynth (TSizeArr _ b1) (TSizeArr _ b2) d -> Just (CoSynth b1 b2 (CSizeArrCod d))
        _ -> Nothing

-- | Recover the lifted result kind of an expression endpoint without re-entering 'Check'.
liftedEndKind :: foreach (sig :: Sig) (g :: List Entry) (e :: Expr) (r :: Ty) -> WfCtx sig g -> HasType sig g e r -> Maybe (HasKind sig g r KType)
liftedEndKind sig g e _ wg de =
    isTrue (sourceResultForm e) Refl >>=? \Refl -> case sourceRuntime sig g e wg Refl de of
        LiftedResult kr -> Just kr
        SoloResult _ -> Nothing
        PrimitiveResult -> Nothing

-- | The two kinds of a kind coercion, with its derivation.
data KCoSynth (sig :: Sig) (g :: List Entry) (kco :: KCo) where
    KCoSynth :: foreach (k1 :: Kind) (k2 :: Kind) -> KCoHas sig g kco k1 k2 -> KCoSynth sig g kco

-- | Synthesize the endpoints of a kind coercion.
kcoSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (kco :: KCo) ->
    Maybe (KCoSynth sig g kco)
kcoSynth sig roles g kco = let cr = prepareRoles sig roles in validatedContext sig cr g >>=? \wg -> kcoSynthWithContext sig cr g wg kco

kcoSynthWithContext ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (kco :: KCo) ->
    Maybe (KCoSynth sig g kco)
kcoSynthWithContext sig cr g wg kco =
    I.elaborateKCo (lenCtx g) (lenCtx g) kco >>=? \(I.ImageKCo (Is scoped) Refl) ->
        kcoSynthFinite sig cr g wg scoped

-- | Check scope-indexed kind coercion syntax.
kcoSynthFinite :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (kco :: I.KCo (LocalScope g)) -> Maybe (KCoSynth sig g (I.forgetKCo kco))
kcoSynthFinite sig cr g wg (I.KCoRefl k) = wfFiniteKind sig cr g wg k >>=? \wk -> Just (KCoSynth (I.forgetK k) (I.forgetK k) (KCRefl wk))
kcoSynthFinite sig cr g wg (I.KCoSym kc) = kcoSynthFinite sig cr g wg kc >>=? \(KCoSynth k1 k2 d) -> Just (KCoSynth k2 k1 (KCSym d))
kcoSynthFinite sig cr g wg (I.KCoTrans kc1 kc2) =
    bindMaybeDep2
        (kcoSynthFinite sig cr g wg kc1)
        (kcoSynthFinite sig cr g wg kc2)
        (\(KCoSynth k1 k2 d1) (KCoSynth u1 u2 d2) -> eqKind k2 u1 >>=? \Refl -> Just (KCoSynth k1 u2 (KCTrans d1 d2)))
kcoSynthFinite sig cr g wg (I.KCoTy co) =
    coSynthFinite sig cr g wg co >>=? \(CoSynth a1 a2 d) ->
        indexDomain sig cr g wg co a1 d LeftEnd >>=? \wk1 ->
            indexDomain sig cr g wg co a2 d RightEnd >>=? \wk2 ->
                Just (KCoSynth (KTy a1) (KTy a2) (KCTy wk1 wk2 d))
kcoSynthFinite sig cr g wg (I.KCoFunK cm kc1 kc2) =
    coSynthFinite sig cr g wg cm >>=? \(CoSynth m1 m2 dm) ->
        nominalAt sig cr g wg cm m1 (KTy TMatchability) dm LeftEnd >>=? \km1 ->
            nominalAt sig cr g wg cm m2 (KTy TMatchability) dm RightEnd >>=? \km2 ->
                kcoSynthFinite sig cr g wg kc1 >>=? \(KCoSynth k1a k2a d1) ->
                    sameKindTagDec k1a k2a >>=? \skt ->
                        kcoWfKind sig cr g wg kc1 k1a d1 LeftEnd >>=? \wk1 ->
                            kcoWfKind sig cr g wg kc1 k2a d1 RightEnd >>=? \wk2 ->
                                let g' = EType k1a : g
                                    wg' = ExtendCtx (TypeEntry wk1) wg
                                 in kcoSynthFinite sig cr g' wg' kc2 >>=? \(KCoSynth k1b k2b d2) ->
                                        kcoWfKind sig cr g' wg' kc2 k1b d2 LeftEnd >>=? \wkb1 ->
                                            kcoWfKind sig cr g' wg' kc2 k2b d2 RightEnd >>=? \wkb2 ->
                                                typeRetKindDec k1b >>=? \trk1 ->
                                                    typeRetKindDec k2b >>=? \trk2 ->
                                                        Just (KCoSynth (KFun m1 k1a k1b) (KFun m2 k2a (adjustFunBody k1a (I.forgetKCo kc1) k2b)) (KCFun skt dm km1 km2 d1 wk1 wk2 wkb1 wkb2 trk1 trk2 d2))
kcoSynthFinite sig cr g wg (I.KCoCoFun e1 e2 kc) =
    coSynthFinite sig cr g wg e1 >>=? \(CoSynth t1 t2 d1) ->
        coSynthFinite sig cr g wg e2 >>=? \(CoSynth s1 s2 d2) ->
            nominalKind sig cr g wg e1 t1 d1 LeftEnd >>=? \(SynthKind _ kt1) ->
                nominalKind sig cr g wg e2 s1 d2 LeftEnd >>=? \(SynthKind _ ks1) ->
                    nominalKind sig cr g wg e1 t2 d1 RightEnd >>=? \(SynthKind _ kt2) ->
                        nominalKind sig cr g wg e2 s2 d2 RightEnd >>=? \(SynthKind _ ks2) ->
                            let g' = ECoer t1 s1 : g
                                wg' = ExtendCtx (NomEntry kt1 ks1) wg
                             in kcoSynthFinite sig cr g' wg' kc >>=? \(KCoSynth kb1 kb2 dk) ->
                                    kcoWfKind sig cr g' wg' kc kb1 dk LeftEnd >>=? \wkb1 ->
                                        kcoWfKind sig cr g' wg' kc kb2 dk RightEnd >>=? \wkb2 ->
                                            typeRetKindDec kb1 >>=? \trk1 ->
                                                typeRetKindDec kb2 >>=? \trk2 ->
                                                    devoidKDec (True : []) (I.forgetKCo kc) >>=? \ad ->
                                                        let eta = CoTrans (CoTrans (shiftCo Zero (I.forgetCo e1)) (CoVar Zero)) (CoSym (shiftCo Zero (I.forgetCo e2)))
                                                         in Just (KCoSynth (KCoFun t1 s1 kb1) (KCoFun t2 s2 (instKindCo (shiftKind (Succ Zero) kb2) eta)) (KCCoFun kt1 ks1 kt2 ks2 wkb1 wkb2 trk1 trk2 d1 d2 dk ad))
kcoSynthFinite sig cr g wg (I.KCoAllDom rco) =
    rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth u1 u2 dr) ->
        kcoAllDomSynth u1 u2 dr

-- | Check whether nominal application equality can be projected at this head.
matchHead :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (f :: Ty) -> Maybe (MatchHead sig g f)
matchHead sig roles g f = let cr = prepareRoles sig roles in validatedContext sig cr g >>=? \wg -> matchHeadWith sig cr g wg f Nothing

-- | A rigid head supports projection even when its application has no kind derivation.
matchHeadWith ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (f :: Ty) ->
    Maybe (SynthKind sig g f) -> Maybe (MatchHead sig g f)
matchHeadWith sig cr g wg f known = case rigidHead f of
    Just h -> Just (MHRigid h)
    Nothing -> case known of
        Just (SynthKind k hk) -> typed k hk
        Nothing -> synthKind sig cr g wg f >>=? \(SynthKind k hk) -> typed k hk
  where
    typed :: foreach (k :: Kind) -> HasKind sig g f k -> Maybe (MatchHead sig g f)
    typed (KFun (TTm (EMatch Matchable)) _ _) hk = Just (MHTyped hk)
    typed _ _ = Nothing

-- | A projection decides a rigid head before inspecting its argument.
projectedHead ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (co :: I.Co (LocalScope g)) (f :: Ty) (x :: Ty) -> CoHas sig g (I.forgetCo co) a b -> End a b (TApp f x) -> Maybe (MatchHead sig g f)
projectedHead sig cr g wg c f x dc side = case rigidHead f of
    Just h -> Just (MHRigid h)
    Nothing ->
        projectedFunction sig cr g wg c f x dc side >>=? \(SynthKind k hk) -> case k of
            KFun (TTm (EMatch Matchable)) _ _ -> Just (MHTyped hk)
            _ -> Nothing

-- | Reflexivity exposes the function operand without a demand for its argument.
projectedFunction ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (co :: I.Co (LocalScope g)) (f :: Ty) (x :: Ty) -> CoHas sig g (I.forgetCo co) a b -> End a b (TApp f x) -> Maybe (SynthKind sig g f)
projectedFunction sig cr g wg (I.CoRefl raw) f _ (CRefl _) side = case sameEndpoint side of
    Refl -> case raw of
        I.TApp h _ -> eqTy f (I.forgetTy h) >>=? \Refl -> synthFiniteKind sig cr g wg h
        _ -> Nothing
projectedFunction sig cr g wg (I.CoSym c) f x (CSym d) LeftEnd = projectedFunction sig cr g wg c f x d RightEnd
projectedFunction sig cr g wg (I.CoSym c) f x (CSym d) RightEnd = projectedFunction sig cr g wg c f x d LeftEnd
projectedFunction sig cr g wg (I.CoTrans c _) f x (CTrans d _) LeftEnd = projectedFunction sig cr g wg c f x d LeftEnd
projectedFunction sig cr g wg (I.CoTrans _ c) f x (CTrans _ d) RightEnd = projectedFunction sig cr g wg c f x d RightEnd
projectedFunction sig cr g wg c f x d side = functionKind sig g f <$> nominalKind sig cr g wg c (TApp f x) d side

-- | Left function decomposition of an application coercion.
coAppLSynth :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (c :: I.Co (LocalScope g)) (t1 :: Ty) (t2 :: Ty) -> CoHas sig g (I.forgetCo c) t1 t2 -> Maybe (CoSynth sig g (CoAppL (I.forgetCo c)))
coAppLSynth sig cr g wg c (TApp f1 a1) (TApp f2 a2) d =
    bindMaybeDep2 (projectedHead sig cr g wg c f1 a1 d LeftEnd) (projectedHead sig cr g wg c f2 a2 d RightEnd) $ \h1 h2 -> Just (CoSynth f1 f2 (CAppL h1 h2 d))
coAppLSynth _ _ _ _ _ _ _ _ = Nothing

-- | Right argument decomposition of an application coercion.
coAppRSynth :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (c :: I.Co (LocalScope g)) (t1 :: Ty) (t2 :: Ty) -> CoHas sig g (I.forgetCo c) t1 t2 -> Maybe (CoSynth sig g (CoAppR (I.forgetCo c)))
coAppRSynth sig cr g wg c (TApp f1 a1) (TApp f2 a2) d =
    bindMaybeDep2 (projectedHead sig cr g wg c f1 a1 d LeftEnd) (projectedHead sig cr g wg c f2 a2 d RightEnd) $ \h1 h2 -> Just (CoSynth a1 a2 (CAppR h1 h2 d))
coAppRSynth _ _ _ _ _ _ _ _ = Nothing

-- | Multiplicity decomposition of a nominal function coercion.
coSelMultSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> CoHas sig g co t1 t2 -> Maybe (CoSynth sig g (CoSelMult co))
coSelMultSynth t1 t2 d =
    someFun t1 >>=? \(SomeFun _ mp1 _ _ v1) ->
        someFun t2 >>=? \(SomeFun _ mp2 _ _ v2) -> Just (CoSynth mp1 mp2 (CSelMult v1 v2 d))

-- | Multiplicity decomposition of a representational function coercion.
coSelMultRSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> RCoHas sig g rco t1 t2 -> Maybe (CoSynth sig g (CoSelMultR rco))
coSelMultRSynth t1 t2 d =
    someFun t1 >>=? \(SomeFun _ mp1 _ _ v1) ->
        someFun t2 >>=? \(SomeFun _ mp2 _ _ v2) -> Just (CoSynth mp1 mp2 (CSelMultR v1 v2 d))

-- | Domain decomposition of a nominal dependent function coercion.
coPiDomSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> CoHas sig g co t1 t2 -> Maybe (CoSynth sig g (CoPiDom co))
coPiDomSynth (TPi _ _ _ a1 _) (TPi _ _ _ a2 _) d = Just (CoSynth a1 a2 (CPiDom d))
coPiDomSynth _ _ _ = Nothing

-- | Domain decomposition of a nominal arrow coercion.
coDomSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> CoHas sig g co t1 t2 -> Maybe (CoSynth sig g (CoDom co))
coDomSynth t1 t2 d =
    someFun t1 >>=? \(SomeFun _ _ a1 _ v1) ->
        someFun t2 >>=? \(SomeFun _ _ a2 _ v2) -> Just (CoSynth a1 a2 (CDom v1 v2 d))

-- | Codomain decomposition of a nominal arrow coercion.
coCodSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> CoHas sig g co t1 t2 -> Maybe (CoSynth sig g (CoCod co))
coCodSynth (TArr _ _ _ _ b1) (TArr _ _ _ _ b2) d = Just (CoSynth b1 b2 (CCod d))
coCodSynth _ _ _ = Nothing

-- | Lift a nominal equality between well-kinded universal types.
coExistsSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (flag :: ExistsFlag) (scoped :: I.Co (LocalScope g)) (t1 :: Ty) (t2 :: Ty) ->
    CoHas sig g (I.forgetCo scoped) t1 t2 ->
    Maybe (CoSynth sig g (CoExists flag (I.forgetCo scoped)))
coExistsSynth sig cr g wg flag scoped (TAll ModeP (TTm (EMatch Unmatchable)) k1 b1) (TAll ModeP (TTm (EMatch Unmatchable)) k2 b2) d =
    bindMaybeDep2
        (nominalAt sig cr g wg scoped (TAll ModeP (TTm (EMatch Unmatchable)) k1 b1) KType d LeftEnd)
        (nominalAt sig cr g wg scoped (TAll ModeP (TTm (EMatch Unmatchable)) k2 b2) KType d RightEnd)
        (\h1 h2 -> Just (CoSynth (TExists flag k1 b1) (TExists flag k2 b2) (CExists d h1 h2)))
coExistsSynth _ _ _ _ _ _ _ _ _ = Nothing

-- | Instantiation of a nominal universal coercion at a nominal argument coercion.
coInstSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (arg :: I.Co (LocalScope g)) (t1 :: Ty) (t2 :: Ty) (a1 :: Ty) (a2 :: Ty) ->
    CoHas sig g co t1 t2 ->
    CoHas sig g (I.forgetCo arg) a1 a2 ->
    Maybe (CoSynth sig g (CoInst co (I.forgetCo arg)))
coInstSynth sig cr g wg arg (TAll _ _ k1 b1) (TAll _ _ k2 b2) a1 a2 d darg = case arg of
    I.CoRefl raw -> case darg of
        CRefl _ -> case eqKind k1 k2 of
            Just Refl ->
                checkFiniteKind sig cr g wg raw k1 >>=? \kt ->
                    Just (CoSynth (instTy b1 a1) (instTy b2 a2) (CInst d darg kt kt))
            Nothing ->
                bindMaybeDep2
                    (checkFiniteKind sig cr g wg raw k1)
                    (checkFiniteKind sig cr g wg raw k2)
                    (\kt1 kt2 -> Just (CoSynth (instTy b1 a1) (instTy b2 a2) (CInst d darg kt1 kt2)))
    _ ->
        bindMaybeDep2
            (nominalAt sig cr g wg arg a1 k1 darg LeftEnd)
            (nominalAt sig cr g wg arg a2 k2 darg RightEnd)
            (\kt1 kt2 -> Just (CoSynth (instTy b1 a1) (instTy b2 a2) (CInst d darg kt1 kt2)))
coInstSynth _ _ _ _ _ _ _ _ _ _ _ = Nothing

-- | Instantiation of a nominal retained function coercion at a nominal argument coercion.
coInstRSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (arg :: I.Co (LocalScope g)) (t1 :: Ty) (t2 :: Ty) (a1 :: Ty) (a2 :: Ty) ->
    CoHas sig g co t1 t2 ->
    CoHas sig g (I.forgetCo arg) a1 a2 ->
    Maybe (CoSynth sig g (CoInstR co (I.forgetCo arg)))
coInstRSynth sig cr g wg arg (TPi _ _ _ d1 b1) (TPi _ _ _ d2 b2) a1 a2 d darg = case arg of
    I.CoRefl raw -> case darg of
        CRefl _ -> case eqTy d1 d2 of
            Just Refl ->
                checkFiniteKind sig cr g wg raw (KTy d1) >>=? \kt ->
                    Just (CoSynth (instTy b1 a1) (instTy b2 a2) (CInstR d darg kt kt))
            Nothing ->
                bindMaybeDep2
                    (checkFiniteKind sig cr g wg raw (KTy d1))
                    (checkFiniteKind sig cr g wg raw (KTy d2))
                    (\kt1 kt2 -> Just (CoSynth (instTy b1 a1) (instTy b2 a2) (CInstR d darg kt1 kt2)))
    _ ->
        bindMaybeDep2
            (nominalAt sig cr g wg arg a1 (KTy d1) darg LeftEnd)
            (nominalAt sig cr g wg arg a2 (KTy d2) darg RightEnd)
            (\kt1 kt2 -> Just (CoSynth (instTy b1 a1) (instTy b2 a2) (CInstR d darg kt1 kt2)))
coInstRSynth _ _ _ _ _ _ _ _ _ _ _ = Nothing

-- | Instantiation of a nominal coercion-arrow coercion at two evidence coercions.
coCoInstSynth ::
    foreach (c1 :: Co) (c2 :: Co) (t1 :: Ty) (t2 :: Ty) (u1 :: Ty) (v1 :: Ty) (u2 :: Ty) (v2 :: Ty) ->
    CoHas sig g co t1 t2 ->
    CoHas sig g c1 u1 v1 ->
    CoHas sig g c2 u2 v2 ->
    Maybe (CoSynth sig g (CoCoInst co c1 c2))
coCoInstSynth c1 c2 (TCoArr l1 r1 b1) (TCoArr l2 r2 b2) u1 v1 u2 v2 d d1 d2 =
    eqTy u1 l1 >>=? \Refl ->
        eqTy v1 r1 >>=? \Refl ->
            eqTy u2 l2 >>=? \Refl ->
                eqTy v2 r2 >>=? \Refl ->
                    Just (CoSynth (instCo b1 c1) (instCo b2 c2) (CCoInst d d1 d2))
coCoInstSynth _ _ _ _ _ _ _ _ _ _ _ = Nothing

-- | Heterogeneous nominal coherence coercion on a value-kinded type.
coGReflSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (t :: I.Ty (LocalScope g)) (co :: I.Co (LocalScope g)) (k :: Kind) ->
    HasKind sig g (I.forgetTy t) k ->
    Maybe (CoSynth sig g (I.forgetCo co)) ->
    Maybe (CoSynth sig g (CoGRefl (I.forgetTy t) (I.forgetCo co)))
coGReflSynth sig cr g wg t co (KTy a1) kt child =
    child >>=? \(CoSynth u1 u2 dco) ->
        eqTy a1 u1 >>=? \Refl ->
            coherentTerm sig cr g wg t co kt dco >>=? \(Synth a2 de) ->
                eqTy a2 u2 >>=? \Refl ->
                    Just (CoSynth (I.forgetTy t) (TTm (ECast (unreflect (I.forgetTy t)) (I.forgetCo co))) (CGRefl kt dco (KTm de Refl)))
coGReflSynth _ _ _ _ _ _ _ _ _ = Nothing

-- | The types of a decomposition: the arguments at a position.
nthSynth :: foreach (k :: Nat) (t1 :: Ty) (t2 :: Ty) -> CoHas sig g co t1 t2 -> Maybe (CoSynth sig g (CoNth k co))
nthSynth k (TPro _ _ _ fs1) (TPro _ _ _ fs2) dco =
    bindMaybeDep2
        (lookupAt fs1 k)
        (lookupAt fs2 k)
        (\(Found u1 l1) (Found u2 l2) -> Just (CoSynth u1 u2 (CNthPro dco l1 l2)))
nthSynth k t1 t2 dco = nthConSynth k dco (tConSpine t1) Refl (tConSpine t2) Refl

-- | See 'nthSynth'.
nthConSynth ::
    foreach (k :: Nat) ->
    CoHas sig g co t1 t2 ->
    foreach (sp1 :: ConSpine) ->
    sp1 :~: tConSpine t1 ->
    foreach (sp2 :: ConSpine) ->
    sp2 :~: tConSpine t2 ->
    Maybe (CoSynth sig g (CoNth k co))
nthConSynth k dco (IsConSpine _ ts1) Refl (IsConSpine _ ts2) Refl =
    bindMaybeDep2
        (lookupAt ts1 k)
        (lookupAt ts2 k)
        (\(Found u1 l1) (Found u2 l2) -> Just (CoSynth u1 u2 (CNthCon dco Refl Refl l1 l2)))
nthConSynth _ _ _ _ _ _ = Nothing

-- | A looked-up slot type at position @k@, with its 'SlotAt' witness.
data FoundSlot (slots :: List Slot) (k :: Nat) where
    FoundSlot :: foreach (f :: Ty) (r :: Role) -> SlotAt slots k f r -> FoundSlot slots k

-- | Locate slot type @k@ in a constructor telescope.
findSlot :: foreach (slots :: List Slot) (k :: Nat) -> Maybe (FoundSlot slots k)
findSlot [] _ = Nothing
findSlot (SEx KType : slots) k = findSlot slots k >>=? \(FoundSlot f r sa) -> Just (FoundSlot f r (SAExTThere sa))
findSlot (SEx (KUnboxed _) : slots) k = findSlot slots k >>=? \(FoundSlot f r sa) -> Just (FoundSlot f r (SAExUThere sa))
findSlot (SEx (KTy f) : _) Zero = Just (FoundSlot f RNom SAExKHere)
findSlot (SEx (KTy _) : slots) (Succ k) = findSlot slots k >>=? \(FoundSlot f r sa) -> Just (FoundSlot f r (SAExKThere sa))
findSlot (SEx (KFun m k1 k2) : _) Zero =
    Just (FoundSlot (TAll ModeP (TTm (EMatch Unmatchable)) (KFun m k1 k2) (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) RNom (SAExArrHere HKFun))
findSlot (SEx (KFun _ _ _) : slots) (Succ k) = findSlot slots k >>=? \(FoundSlot f r sa) -> Just (FoundSlot f r (SAExArrThere HKFun sa))
findSlot (SEx (KCoFun t1 t2 k2) : _) Zero =
    Just (FoundSlot (TAll ModeP (TTm (EMatch Unmatchable)) (KCoFun t1 t2 k2) (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) RNom (SAExArrHere HKCoFun))
findSlot (SEx (KCoFun _ _ _) : slots) (Succ k) = findSlot slots k >>=? \(FoundSlot f r sa) -> Just (FoundSlot f r (SAExArrThere HKCoFun sa))
findSlot (SEq (MkEqn l _) : _) Zero = Just (FoundSlot l RNom SAEqL)
findSlot (SEqR (MkEqn l _) : _) Zero = Just (FoundSlot l RRep SAEqLRep)
findSlot (SEq (MkEqn _ rt) : _) (Succ Zero) = Just (FoundSlot rt RNom SAEqR)
findSlot (SEqR (MkEqn _ rt) : _) (Succ Zero) = Just (FoundSlot rt RRep SAEqRRep)
findSlot (SEq (MkEqn _ _) : slots) (Succ (Succ k)) = findSlot slots k >>=? \(FoundSlot f r sa) -> Just (FoundSlot f r (SAEqThere sa))
findSlot (SEqR (MkEqn _ _) : slots) (Succ (Succ k)) = findSlot slots k >>=? \(FoundSlot f r sa) -> Just (FoundSlot f r (SAEqThereRep sa))
findSlot (SPrimField _ : _) Zero = Nothing
findSlot (SField _ f : _) Zero = Just (FoundSlot f RRep SAFieldHere)
findSlot (SField _ _ : slots) (Succ k) = findSlot slots k >>=? \(FoundSlot f r sa) -> Just (FoundSlot f r (SAFieldThere sa))
findSlot (SPrimField _ : slots) (Succ k) = findSlot slots k >>=? \(FoundSlot f r sa) -> Just (FoundSlot f r (SAPrimThere sa))
findSlot (SSizeOrd _ _ l _ : _) Zero = Just (FoundSlot l RNom SASizeOrdL)
findSlot (SSizeOrd _ _ _ rt : _) (Succ Zero) = Just (FoundSlot rt RNom SASizeOrdR)
findSlot (SSizeOrd _ _ _ _ : slots) (Succ (Succ k)) = findSlot slots k >>=? \(FoundSlot f r sa) -> Just (FoundSlot f r (SASizeOrdThere sa))

-- | Match a retained @Maybe Ty@ against @Just@, retaining the equality.
data IsJust (m :: Maybe Ty) where
    IsJust :: foreach (t :: Ty) -> m :~: Just t -> IsJust m

-- | See 'IsJust'.
isJust :: foreach (m :: Maybe Ty) -> Maybe (IsJust m)
isJust Nothing = Nothing
isJust (Just t) = Just (IsJust t Refl)

-- | The field declaration shared by the two datatype endpoints.
data FieldSlot sig j k a b where
    FieldSlot ::
        Is as ->
        Is bs ->
        Is ks ->
        Is slots ->
        Is r ->
        tConSpine a :~: IsConSpine d as ->
        tConSpine b :~: IsConSpine d bs ->
        LookupAlg sig d ks cs ->
        Lookup cs j (MkCon slots) ->
        SlotAt slots k f r ->
        FieldSlot sig j k a b

-- | Look up one slot after checking both endpoints have the same datatype head.
fieldSlot :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (j :: Nat) (k :: Nat) (a :: Ty) (b :: Ty) -> Maybe (FieldSlot sig j k a b)
fieldSlot sig cr j k a b = case Is (tConSpine a) of
    Is (IsConSpine d as) -> case Is (tConSpine b) of
        Is (IsConSpine e bs) -> bindDecMaybe (decEqNat d e) $ \Refl ->
            lookupAlgEntry sig cr d >>=? \(FoundAlg _ ks cs ld alg ctbl) ->
                lookupConTable cs alg ctbl j >>=? \(Found (MkCon slots) lc) ->
                    findSlot slots k >>=? \(FoundSlot _ r sa) ->
                        Just (FieldSlot (Is as) (Is bs) (Is ks) (Is slots) (Is r) Refl Refl (LookupAlg ld alg) lc sa)
        _ -> Nothing
    _ -> Nothing

-- | The types of a nominal slot coercion extracted from a representational coercion.
fieldRSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (j :: Nat) (k :: Nat) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (rco :: RCo) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    (foreach (ss :: List Slot) (env :: List Arg) -> Maybe (SlotsOk sig g ss xs kos es env)) ->
    Maybe (CoSynth sig g (CoFieldR j k xs kos es rco))
fieldRSynth sig cr j k xs kos es rco t1 t2 dc arguments =
    fieldSlot sig cr j k t1 t2 >>=? \(FieldSlot (Is as) (Is bs) (Is ks) (Is slots) (Is role) le re ld lc sa) -> case role of
        RNom ->
            checkSameLenKinds ks as >>=? \sl ->
                arguments slots (tyArgs (revTys as)) >>=? \ok ->
                    isJust (instSlotAt slots k (tyArgs (revTys as)) xs kos es) >>=? \(IsJust a left) ->
                        let pushedTypes = pushXsOrdR (slotOrder slots) j rco xs Zero xs kos es
                            pushedCos = pushKosOrdR (slotOrder slots) j rco xs Zero kos es kos es
                            pushedTerms = pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es
                         in isJust (instSlotAt slots k (tyArgs (revTys bs)) pushedTypes pushedCos pushedTerms) >>=? \(IsJust b right) ->
                                Just (CoSynth a b (CFieldR dc le re ld lc sl sa ok left right))
        _ -> Nothing

-- | Left nominal endpoint decomposition of a coercion-arrow representational coercion.
coArrLSynth ::
    foreach (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (CoSynth sig g (CoCoArrL rco))
coArrLSynth (TCoArr a1 _ _) (TCoArr b1 _ _) drco = Just (CoSynth a1 b1 (CCoArrL drco))
coArrLSynth _ _ _ = Nothing

rcoArrLSynth ::
    foreach (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (RCoSynth sig g (RCoRCoArrL rco))
rcoArrLSynth (TCoArrR a1 _ _) (TCoArrR b1 _ _) drco = Just (RCoSynth a1 b1 (RCCoArrLR drco))
rcoArrLSynth _ _ _ = Nothing

-- | Right nominal endpoint decomposition of a coercion-arrow representational coercion.
coArrRSynth ::
    foreach (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (CoSynth sig g (CoCoArrR rco))
coArrRSynth (TCoArr _ a2 _) (TCoArr _ b2 _) drco = Just (CoSynth a2 b2 (CCoArrR drco))
coArrRSynth _ _ _ = Nothing

rcoArrRSynth ::
    foreach (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (RCoSynth sig g (RCoRCoArrR rco))
rcoArrRSynth (TCoArrR _ a2 _) (TCoArrR _ b2 _) drco = Just (RCoSynth a2 b2 (RCCoArrRR drco))
rcoArrRSynth _ _ _ = Nothing

-- | Term-kinded domain extraction from a kind coercion.
coKindDomSynth ::
    foreach (k1 :: Kind) (k2 :: Kind) ->
    KCoHas sig g kco k1 k2 ->
    Maybe (CoSynth sig g (CoKindDom kco))
coKindDomSynth (KTy a1) (KTy a2) dk = Just (CoSynth a1 a2 (CKindDom dk))
coKindDomSynth _ _ _ = Nothing

-- | Binder-kind extraction from a universal representational coercion.
kcoAllDomSynth ::
    foreach (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (KCoSynth sig g (KCoAllDom rco))
kcoAllDomSynth (TAll _ _ k1 _) (TAll _ _ k2 _) drco = Just (KCoSynth k1 k2 (KCAllDom drco))
kcoAllDomSynth _ _ _ = Nothing

-- | A list of coercions with their types.
data CoArgsSynth (sig :: Sig) (g :: List Entry) (kos :: List Co) where
    CoArgsSynth :: foreach (ts1 :: List Ty) (ts2 :: List Ty) -> CoArgs sig g kos ts1 ts2 -> CoArgsSynth sig g kos

-- | 'coSynth' on each coercion of a list.
coArgsSynth :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (kos :: List (I.Co (LocalScope g))) -> Maybe (CoArgsSynth sig g (I.forgetCos kos))
coArgsSynth _ _ _ _ [] = Just (CoArgsSynth [] [] CoArgsNil)
coArgsSynth sig cr g wg (co : kos) =
    bindMaybeDep2
        (coSynthFinite sig cr g wg co)
        (coArgsSynth sig cr g wg kos)
        (\(CoSynth t1 t2 k) (CoArgsSynth ts1 ts2 ks) -> Just (CoArgsSynth (t1 : ts1) (t2 : ts2) (CoArgsCons k ks)))

-- | A type with a derivation.
data Synth (sig :: Sig) (g :: List Entry) (e :: Expr) where
    Synth :: foreach (a :: Ty) -> HasType sig g e a -> Synth sig g e

-- | Check raw scope before synthesizing the type of an expression.
synth :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (e :: Expr) -> Maybe (Synth sig g e)
synth sig roles g e = let cr = prepareRoles sig roles in validatedContext sig cr g >>=? \wg -> synthWithContext sig cr g wg e

synthWithContext :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (e :: Expr) -> Maybe (Synth sig g e)
synthWithContext sig cr g wg e =
    I.elaborateE (lenCtx g) (lenCtx g) e >>=? \(I.ImageE (Is scoped) Refl) ->
        synthFinite sig cr g wg scoped

-- | Relevance preserves the length of the context.
relCtxLength :: foreach (g :: List Entry) -> lenCtx (relCtx g) :~: lenCtx g
relCtxLength [] = Refl
relCtxLength (_ : g) = case relCtxLength g of Refl -> Refl

-- | Check an index expression with all term variables available.
synthRelevant :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (e :: I.Expr (LocalScope g)) -> Maybe (Synth sig (relCtx g) (I.forgetE e))
synthRelevant sig cr g wg e = case relCtxLength g of
    Refl -> synthFinite sig cr (relCtx g) (relWfCtx g wg) e

-- | A term and the runtime sort of its synthesized type.
data TypedSynth sig g e where
    TypedSynth :: foreach (a :: Ty) -> HasType sig g e a -> RuntimeType sig g a -> TypedSynth sig g e

-- | Establish local declaration regularity in telescope order.
validatedContext :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> Maybe (WfCtx sig g)
validatedContext _ _ [] = Just EmptyCtx
validatedContext sig cr (en : g) =
    validatedContext sig cr g >>=? \wg -> case en of
        EType k -> wfKindWithContext sig cr g wg k >>=? \wk -> Just (ExtendCtx (TypeEntry wk) wg)
        ETerm a -> rawRuntime sig cr g wg a >>=? \ka -> Just (ExtendCtx (TermEntry ka) wg)
        ERet a -> rawRuntime sig cr g wg a >>=? \ka -> Just (ExtendCtx (RetEntry ka) wg)
        ETypeR a -> rawRuntime sig cr g wg a >>=? \ka -> Just (ExtendCtx (RelevantEntry ka) wg)
        ECoer a b -> synthKind sig cr g wg a >>=? \(SynthKind _ ka) -> synthKind sig cr g wg b >>=? \(SynthKind _ kb) -> Just (ExtendCtx (NomEntry ka kb) wg)
        ECoerR (TPrim p) (TPrim q) -> eqUnliftedRep (primRep p) (primRep q) >>=? \eq -> Just (ExtendCtx (RepPrimEntry eq) wg)
        ECoerR a b -> bindMaybeDep2 (checkKindWithContext sig cr g wg a KType) (checkKindWithContext sig cr g wg b KType) (\ka kb -> Just (ExtendCtx (RepEntry ka kb) wg))
        ESizeOrd p -> isSizeOrdPredDec p >>=? \isp -> checkKindWithContext sig cr g wg p (KUnboxed ZeroBitRep) >>=? \kp -> Just (ExtendCtx (SizeOrdEntry isp kp) wg)
        ESizeSub a b -> bindMaybeDep2 (checkKindWithContext sig cr g wg a KType) (checkKindWithContext sig cr g wg b KType) (\ka kb -> Just (ExtendCtx (SizeSubEntry ka kb) wg))

rawRuntime :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (a :: Ty) -> Maybe (RuntimeType sig g a)
rawRuntime sig cr g wg (TSolo a) = SoloResult <$> checkKindWithContext sig cr g wg a KType
rawRuntime _ _ _ _ (TPrim _) = Just PrimitiveResult
rawRuntime sig cr g wg a = checkKindWithContext sig cr g wg a KType >>=? \ka -> Just (LiftedResult ka)

-- | Project the checked body of an existential schema under its witness binder.
schemaBodyKind :: HasKind sig g (TExists f k b) KType -> HasKind sig (EType k : g) b KType
schemaBodyKind (KExists _ body) = body

-- | Extend the context with the witness and field of a known existential schema.
packageContext :: WfCtx sig g -> HasKind sig g (TExists f k b) KType -> WfCtx sig (ETerm b : EType k : g)
packageContext wg (KExists wk kb) = ExtendCtx (TermEntry (LiftedResult kb)) (ExtendCtx (TypeEntry wk) wg)

-- | Enter the witness scope of an existential schema.
witnessContext :: WfCtx sig g -> HasKind sig g (TExists f k b) KType -> WfCtx sig (EType k : g)
witnessContext wg (KExists wk _) = ExtendCtx (TypeEntry wk) wg

-- | Enter both witness scopes of a nested opening.
nestedContext :: WfCtx sig g -> HasKind sig g (TExists f k1 (TExists h k2 b)) KType -> WfCtx sig (EType k2 : EType k1 : g)
nestedContext wg (KExists wk1 (KExists wk2 _)) = ExtendCtx (TypeEntry wk2) (ExtendCtx (TypeEntry wk1) wg)

-- | Form a package only after checking its schema, witness, and payload in order.
formPack ::
    Maybe (HasKind sig g (TExists f k b) KType) ->
    Maybe (HasKind sig g w k) ->
    Maybe (HasType sig g e (instTy b w)) ->
    (HasKind sig g (TExists f k b) KType -> HasKind sig g w k -> HasType sig g (EPack (TExists f k b) w e) (TExists f k b) -> Maybe a) ->
    Maybe a
formPack schema witness payload use = schema >>=? \ks -> witness >>=? \kw -> payload >>=? \de -> use ks kw (TyPack ks kw de)

-- | A datatype scrutinee and the kind proof for its actual arguments.
data ConScrutinee sig g e where
    ConScrutinee :: foreach (d :: Nat) (ts :: List Ty) -> HasType sig g e (tConApp d ts) -> HasKind sig g (tConApp d ts) KType -> ConScrutinee sig g e

conScrutinee :: foreach (t :: Ty) -> HasType sig g e t -> RuntimeType sig g t -> Maybe (ConScrutinee sig g e)
conScrutinee _ _ (SoloResult _) = Nothing
conScrutinee _ _ PrimitiveResult = Nothing
conScrutinee t de (LiftedResult kt) = case Is (tConSpine t) of
    Is (IsConSpine d ts) -> case tConSpineSound t Refl of Refl -> Just (ConScrutinee d ts de kt)
    _ -> Nothing

-- | Check raw context entries before starting inference.
synthFinite :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (e :: I.Expr (LocalScope g)) -> Maybe (Synth sig g (I.forgetE e))
synthFinite sig cr g wg e = synthScoped sig cr g wg e >>=? \(TypedSynth t d _) -> Just (Synth t d)

-- | Infer a term type and its runtime sort in a checked telescope.
synthScoped :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (e :: I.Expr (LocalScope g)) -> Maybe (TypedSynth sig g (I.forgetE e))
synthScoped _ _ _ wg (I.EMatch _) = Just (TypedSynth TMatchability TyMatch (LiftedResult KMatchability))
synthScoped _ _ _ wg I.EMultOne = Just (TypedSynth TMultiplicity TyMultOne (LiftedResult KMultiplicity))
synthScoped _ _ _ wg I.EMultMany = Just (TypedSynth TMultiplicity TyMultMany (LiftedResult KMultiplicity))
synthScoped sig cr g wg (I.EMultMul p q) =
    bindMaybeDep2 (checkFinite sig cr g wg p TMultiplicity) (checkFinite sig cr g wg q TMultiplicity) $ \dp dq ->
        Just (TypedSynth TMultiplicity (TyMultMul dp dq) (LiftedResult KMultiplicity))
synthScoped _ _ _ _ I.ESize0 = Just (TypedSynth TSize TySize0 (LiftedResult KSize))
synthScoped sig cr g wg (I.ESizeUp i) =
    checkFinite sig cr g wg i TSize >>=? \di -> Just (TypedSynth TSize (TySizeUp di) (LiftedResult KSize))
synthScoped sig cr g wg (I.ESizeMax i j) =
    bindMaybeDep2 (checkFinite sig cr g wg i TSize) (checkFinite sig cr g wg j TSize) $ \di dj ->
        Just (TypedSynth TSize (TySizeMax di dj) (LiftedResult KSize))
synthScoped sig cr g wg (I.ESizeFin i) =
    checkFinite sig cr g wg i TSize >>=? \di -> Just (TypedSynth TExtSize (TySizeFin di) (LiftedResult KExtSize))
synthScoped _ _ _ _ I.ESizeInfty = Just (TypedSynth TExtSize TySizeInfty (LiftedResult KExtSize))
synthScoped sig _ g wg (I.EVar x) =
    case lookupFinite g x of
        FoundEntry en l ->
            case en of
                ETerm a -> Just (TypedSynth a (TyVar l) (lookupTermRuntime sig g wg l))
                ERet a -> Just (TypedSynth a (TyVarR l) (lookupRetRuntime sig g wg l))
                ETypeR a -> Just (TypedSynth a (TyVarTR l) (lookupRelRuntime sig g wg l))
                EType _ -> Nothing
                ECoer _ _ -> Nothing
                ECoerR _ _ -> Nothing
                ESizeOrd _ -> Nothing
                ESizeSub _ _ -> Nothing
synthScoped _ _ _ wg (I.ELit l) = Just (TypedSynth (TPrim (litType l)) TyLit PrimitiveResult)
synthScoped sig cr g wg (I.ELam tm mp a body) =
    checkFiniteKind sig cr g wg mp (KTy TMultiplicity) >>=? \kmp ->
        checkFiniteKind sig cr g wg a KType >>=? \ka ->
            synthScoped sig cr (ETerm (I.forgetTy a) : g) (ExtendCtx (TermEntry (LiftedResult ka)) wg) body >>=? \(TypedSynth b db kb) ->
                freshDecTy Zero b >>=? \fr ->
                    Just
                        ( TypedSynth
                            (TArr tm (TTm (EMatch Unmatchable)) (I.forgetTy mp) (I.forgetTy a) (lowerTy b))
                            (TyLam kmp ka db fr)
                            (LiftedResult (lambdaResult sig g tm (I.forgetTy mp) (I.forgetTy a) b kmp ka fr kb))
                        )
synthScoped sig cr g wg (I.ELamR tm vis mp a body) =
    checkFiniteKind sig cr g wg mp (KTy TMultiplicity) >>=? \kmp ->
        checkFiniteKind sig cr g wg a KType >>=? \ka ->
            synthScoped sig cr (ERet (I.forgetTy a) : g) (ExtendCtx (RetEntry (LiftedResult ka)) wg) body >>=? \(TypedSynth b db sort) -> case sort of
                LiftedResult kb -> Just (TypedSynth (mkRetFun tm vis (I.forgetTy mp) (I.forgetTy a) b) (TyLamR kmp ka kb db) (LiftedResult (retainedResult sig g tm vis (I.forgetTy mp) (I.forgetTy a) b kmp ka kb)))
                SoloResult _ -> Nothing
                PrimitiveResult -> Nothing
synthScoped sig cr g wg (I.EApp f e) =
    synthScoped sig cr g wg f >>=? \(TypedSynth tf df kf) -> case tf of
        TArr _ _ _ a b -> checkFinite sig cr g wg e a >>=? \de -> Just (TypedSynth b (TyApp df de) (appResult kf))
        TPi _ _ _ a b -> checkFinite sig cr g wg e a >>=? \de -> Just (TypedSynth (instTm b (I.forgetE e)) (TyAppR df de) (LiftedResult (appRetResult sig g a b (I.forgetE e) de kf)))
        _ -> Nothing
synthScoped sig cr g wg (I.ETLam tm k body) =
    wfFiniteKind sig cr g wg k >>=? \wk ->
        synthScoped sig cr (EType (I.forgetK k) : g) (ExtendCtx (TypeEntry wk) wg) body >>=? \(TypedSynth b db sort) -> case sort of
            LiftedResult kb -> Just (TypedSynth (TAll tm (TTm (EMatch Unmatchable)) (I.forgetK k) b) (TyTLam wk kb db) (LiftedResult (KAll (KTm TyMatch Refl) wk kb)))
            SoloResult _ -> Nothing
            PrimitiveResult -> Nothing
synthScoped sig cr g wg (I.ETApp e t) =
    synthScoped sig cr g wg e >>=? \(TypedSynth te de ke) ->
        case te of
            TAll _ _ k b -> checkFiniteKind sig cr g wg t k >>=? \kt -> Just (TypedSynth (instTy b (I.forgetTy t)) (TyTApp de kt) (LiftedResult (appTypeResult sig g k b (I.forgetTy t) kt ke)))
            _ -> Nothing
synthScoped sig cr g wg (I.EPack declared w payload) = case declared of
    I.TExists flag k schema ->
        formPack
            (checkFiniteKind sig cr g wg declared KType)
            (checkFiniteKind sig cr g wg w (I.forgetK k))
            (checkFinite sig cr g wg payload (instTy (I.forgetTy schema) (I.forgetTy w)))
            $ \ks _ dp ->
                Just (TypedSynth (TExists flag (I.forgetK k) (I.forgetTy schema)) dp (LiftedResult ks))
    _ -> Nothing
synthScoped _ _ _ wg (I.EPrivateField _ _ _) = Nothing
synthScoped sig cr g wg (I.EUnpack mp schema p r body) = case schema of
    I.TExists _ k b ->
        checkFiniteKind sig cr g wg mp (KTy TMultiplicity) >>=? \kmp ->
            typeRetKindDec (I.forgetK k) >>=? \trk ->
                checkFiniteKind sig cr g wg schema KType >>=? \ks ->
                    checkFinite sig cr g wg p (I.forgetTy schema) >>=? \dp ->
                        let bg = ETerm (I.forgetTy b) : EType (I.forgetK k) : g
                            wb = packageContext wg ks
                         in checkFinite sig cr bg wb body (shiftTy Zero (shiftTy Zero (I.forgetTy r))) >>=? \db ->
                                checkRuntimeType sig cr g wg r >>=? \kr ->
                                    Just (TypedSynth (I.forgetTy r) (TyUnpack kmp trk ks dp db) kr)
    _ -> Nothing
synthScoped sig cr g wg (I.EUnpackNested schema pkg r arms) = case schema of
    I.TExists _ k1 (I.TExists _ k2 body) -> case Is (tConSpine (I.forgetTy body)) of
        Is (IsConSpine d ts) -> case tConSpineSound (I.forgetTy body) Refl of
            Refl ->
                lookupAlgEntry sig cr d >>=? \(FoundAlg _ kinds cs l alg _) ->
                    checkFiniteKind sig cr g wg schema KType >>=? \ks ->
                        checkFinite sig cr g wg pkg (I.forgetTy schema) >>=? \dp ->
                            let lAlg = LookupAlg l alg
                                ka = algKindToKArgs (tConApp d ts) kinds lAlg (schemaBodyKind (schemaBodyKind ks)) (tConSpineConApp d ts)
                             in checkRuntimeType sig cr g wg r >>=? \kr ->
                                    checkAltsFinite sig cr (EType (I.forgetK k2) : EType (I.forgetK k1) : g) (nestedContext wg ks) TMultMany arms cs ts (shiftTy Zero (shiftTy Zero (I.forgetTy r))) >>=? \da ->
                                        Just (TypedSynth (I.forgetTy r) (TyUnpackNested (Is d) (Is ts) ks dp lAlg ka kr da) kr)
        _ -> Nothing
    _ -> Nothing
synthScoped _ _ _ wg (I.EObservedField _ _ _) = Nothing
synthScoped sig cr g wg (I.EObservedCase schema orig pkg r arms) =
    eqE (I.forgetE orig) (I.forgetE pkg) >>=? \Refl -> case schema of
        I.TExists _ ki body -> case Is (tConSpine (I.forgetTy body)) of
            Is (IsConSpine d ts) -> case tConSpineSound (I.forgetTy body) Refl of
                Refl ->
                    lookupAlgEntry sig cr d >>=? \(FoundAlg _ kinds cs l alg _) ->
                        checkFiniteKind sig cr g wg schema KType >>=? \ks ->
                            checkFinite sig cr g wg pkg (I.forgetTy schema) >>=? \dp ->
                                let lAlg = LookupAlg l alg
                                    ka = algKindToKArgs (tConApp d ts) kinds lAlg (schemaBodyKind ks) (tConSpineConApp d ts)
                                 in checkRuntimeType sig cr g wg r >>=? \kr ->
                                        checkAltsFinite sig cr (ETerm (I.forgetTy body) : EType (I.forgetK ki) : g) (packageContext wg ks) TMultMany arms cs (shiftTys Zero ts) (shiftTy Zero (shiftTy Zero (I.forgetTy r))) >>=? \da ->
                                            Just (TypedSynth (I.forgetTy r) (TyObservedCase (Is d) (Is ts) ks dp dp StarRefl lAlg ka kr da) kr)
            _ -> Nothing
        _ -> Nothing
synthScoped sig cr g wg (I.EUnpackCase schema pkg r arms) = case schema of
    I.TExists _ ki body -> case Is (tConSpine (I.forgetTy body)) of
        Is (IsConSpine d ts) -> case tConSpineSound (I.forgetTy body) Refl of
            Refl ->
                lookupAlgEntry sig cr d >>=? \(FoundAlg _ kinds cs l alg _) ->
                    checkFiniteKind sig cr g wg schema KType >>=? \ks ->
                        checkFinite sig cr g wg pkg (I.forgetTy schema) >>=? \dp ->
                            let lAlg = LookupAlg l alg
                                ka = algKindToKArgs (tConApp d ts) kinds lAlg (schemaBodyKind ks) (tConSpineConApp d ts)
                             in checkRuntimeType sig cr g wg r >>=? \kr ->
                                    checkAltsFinite sig cr (EType (I.forgetK ki) : g) (witnessContext wg ks) TMultMany arms cs ts (shiftTy Zero (I.forgetTy r)) >>=? \da ->
                                        Just (TypedSynth (I.forgetTy r) (TyUnpackCase (Is d) (Is ts) ks dp lAlg ka kr da) kr)
        _ -> Nothing
    _ -> Nothing
synthScoped sig cr g wg (I.EUnpackPack mp declared w payload body) = case declared of
    I.TExists flag k schema ->
        checkFiniteKind sig cr g wg mp (KTy TMultiplicity) >>=? \kmp ->
            formPack
                (checkFiniteKind sig cr g wg declared KType)
                (checkFiniteKind sig cr g wg w (I.forgetK k))
                (checkFinite sig cr g wg payload (instTy (I.forgetTy schema) (I.forgetTy w)))
                $ \ks kw dp ->
                    synthScoped sig cr (ETerm (I.forgetTy schema) : EType (I.forgetK k) : g) (packageContext wg ks) body >>=? \(TypedSynth rb db bodySort) ->
                        let r = lowerTy (lowerTy rb)
                         in eqTy rb (shiftTy Zero (shiftTy Zero r)) >>=? \Refl ->
                                Just (TypedSynth r (TyUnpackPack kmp (Is r) dp db) (openResult sig g (I.forgetK k) (I.forgetTy schema) (I.forgetTy w) r (schemaBodyKind ks) kw bodySort))
    _ -> Nothing
synthScoped sig cr g wg (I.ECoLam t1 t2 body) =
    synthFiniteKind sig cr g wg t1 >>=? \(SynthKind _ k1) ->
        synthFiniteKind sig cr g wg t2 >>=? \(SynthKind _ k2) ->
            synthScoped sig cr (ECoer (I.forgetTy t1) (I.forgetTy t2) : g) (ExtendCtx (NomEntry k1 k2) wg) body >>=? \(TypedSynth b db sort) -> case sort of
                LiftedResult kb -> Just (TypedSynth (TCoArr (I.forgetTy t1) (I.forgetTy t2) b) (TyCoLam k1 k2 kb db) (LiftedResult (KCoArr k1 k2 kb)))
                SoloResult _ -> Nothing
                PrimitiveResult -> Nothing
synthScoped sig cr g wg (I.ECoLamR t1 t2 body) =
    checkFiniteKind sig cr g wg t1 KType >>=? \k1 ->
        checkFiniteKind sig cr g wg t2 KType >>=? \k2 ->
            synthScoped sig cr (ECoerR (I.forgetTy t1) (I.forgetTy t2) : g) (ExtendCtx (RepEntry k1 k2) wg) body >>=? \(TypedSynth b db sort) -> case sort of
                LiftedResult kb -> Just (TypedSynth (TCoArrR (I.forgetTy t1) (I.forgetTy t2) b) (TyCoLamR k1 k2 kb db) (LiftedResult (KCoArrR k1 k2 kb)))
                SoloResult _ -> Nothing
                PrimitiveResult -> Nothing
synthScoped sig cr g wg (I.ECoApp f co) =
    synthScoped sig cr g wg f >>=? \(TypedSynth tf df kf) ->
        case tf of
            TCoArr t1 t2 b ->
                coSynthFinite sig cr g wg co >>=? \(CoSynth u1 u2 dco) ->
                    eqTy t1 u1 >>=? \Refl ->
                        eqTy t2 u2 >>=? \Refl ->
                            Just (TypedSynth (instCo b (I.forgetCo co)) (TyCoApp df dco) (LiftedResult (appCoResult sig g t1 t2 b (I.forgetCo co) dco kf)))
            _ -> Nothing
synthScoped sig cr g wg (I.ECoAppR f co) =
    synthScoped sig cr g wg f >>=? \(TypedSynth tf df kf) ->
        case tf of
            TCoArrR t1 t2 b ->
                rcoSynthFinite sig cr g wg co >>=? \(RCoSynth u1 u2 dco) ->
                    eqTy t1 u1 >>=? \Refl ->
                        eqTy t2 u2 >>=? \Refl ->
                            Just (TypedSynth (instRCo b (I.forgetRCo co)) (TyCoAppR df dco) (LiftedResult (appRCoResult sig g t1 t2 b (I.forgetRCo co) dco kf)))
            _ -> Nothing
synthScoped sig cr g wg (I.ECast e co) =
    bindMaybeDep2 (synthScoped sig cr g wg e) (coSynthFinite sig cr g wg co) $ \(TypedSynth t1 de sourceSort) (CoSynth u1 u2 dco) ->
        eqTy t1 u1 >>=? \Refl ->
            castIn t1 u2 sourceSort de dco (\k -> nominalAt sig cr g wg co u2 k dco RightEnd) >>=? \d -> Just (TypedSynth u2 d (sourceRuntime sig g (ECast (I.forgetE e) (I.forgetCo co)) wg Refl d))
synthScoped sig cr g wg (I.ECastR e rco) =
    bindMaybeDep2 (synthScoped sig cr g wg e) (rcoSynthFinite sig cr g wg rco) $ \(TypedSynth t1 de sourceSort) (RCoSynth u1 u2 drco) ->
        eqTy t1 u1 >>=? \Refl ->
            castRIn t1 u2 sourceSort de drco (\k -> representationalAt sig cr g wg rco u2 k drco RightEnd) >>=? \d -> Just (TypedSynth u2 d (sourceRuntime sig g (ECastR (I.forgetE e) (I.forgetRCo rco)) wg Refl d))
synthScoped sig cr g wg (I.ESubMult e sc) =
    bindMaybeDep2 (synthScoped sig cr g wg e) (subMultSynthFinite sig cr g wg sc) $ \(TypedSynth t1 de sourceSort) (SubMultSynth u1 u2 dsc) ->
        eqTy t1 u1 >>=? \Refl ->
            Just (TypedSynth u2 (TySubMult de dsc) (subMultRuntime sig g (I.forgetSubMultCo sc) sourceSort dsc))
synthScoped sig cr g wg (I.ECon d i ts ord xs kos es) =
    lookupAlgEntry sig cr d >>=? \(FoundAlg _ ks cs l alg ctbl) ->
        lookupConTable cs alg ctbl i >>=? \(Found con lc) ->
            case con of
                MkCon slots ->
                    bindMaybeDep2 (checkFiniteKArgs (checksForTypes sig cr g wg ts) ks []) (checkFiniteSlots sig cr g wg slots xs kos es (tyArgs (revTys (I.forgetTys ts)))) $ \ka slotsOk ->
                        eqTags ord (slotOrder slots) >>=? \Refl ->
                            let lAlg = LookupAlg l alg
                             in Just (TypedSynth (tConApp d (I.forgetTys ts)) (TyCon lAlg lc ka slotsOk) (LiftedResult (algKArgsToKind d (I.forgetTys ts) ks lAlg ka)))
synthScoped sig cr g wg (I.ECaseMatch e r m u) =
    bindMaybeDep2 (checkFinite sig cr g wg e TMatchability) (checkRuntimeType sig cr g wg r) $ \de kr ->
        bindMaybeDep2 (checkFinite sig cr g wg m (I.forgetTy r)) (checkFinite sig cr g wg u (I.forgetTy r)) $ \dm du ->
            Just (TypedSynth (I.forgetTy r) (TyCaseMatch de kr dm du) kr)
synthScoped sig cr g wg (I.ESolo e) =
    synthScoped sig cr g wg e >>=? \case
        TypedSynth a de (LiftedResult ka) -> Just (TypedSynth (TSolo a) (TySolo ka de) (SoloResult ka))
        _ -> Nothing
synthScoped sig cr g wg (I.ECaseSolo e arm) =
    bindMaybeDep2 (synthScoped sig cr g wg e) (synthScoped sig cr g wg arm) $ \scrutinee branch ->
        case (scrutinee, branch) of
            (TypedSynth (TSolo field) de _, TypedSynth (TArr ModeP (TTm (EMatch Unmatchable)) q a r) darm (LiftedResult (KArr _ _ _ kr))) ->
                eqTy field a >>=? \Refl ->
                    checkSoloArmMult q >>=? \mult -> Just (TypedSynth r (TyCaseSolo mult de darm kr) (LiftedResult kr))
            _ -> Nothing
synthScoped sig cr g wg (I.EIntAdd _ a b) =
    bindMaybeDep2 (checkFinite sig cr g wg a (TPrim PInt)) (checkFinite sig cr g wg b (TPrim PInt)) $ \da db ->
        Just (TypedSynth (TPrim PInt) (TyIntAdd da db) PrimitiveResult)
synthScoped sig cr g wg (I.ECaseLit e r ks arms def) =
    synthScoped sig cr g wg e >>=? \(TypedSynth t de _) -> case t of
        TPrim p ->
            isTrue (validKeys p ks) Refl >>=? \valid ->
                checkRuntimeType sig cr g wg r >>=? \result ->
                    bindMaybeDep2 (checkLitBranches ks (checksForTerms sig cr (ETerm (TPrim p) : g) (ExtendCtx (TermEntry PrimitiveResult) wg) arms) (shiftTy Zero (I.forgetTy r))) (checkFinite sig cr (ETerm (TPrim p) : g) (ExtendCtx (TermEntry PrimitiveResult) wg) def (shiftTy Zero (I.forgetTy r))) $ \ds df ->
                        Just (TypedSynth (I.forgetTy r) (TyCaseLit de result valid ds df) result)
        _ -> Nothing
synthScoped sig cr g wg (I.ECase q e r alts) =
    checkFiniteKind sig cr g wg q (KTy TMultiplicity) >>=? \kq ->
        synthScoped sig cr g wg e >>=? \(TypedSynth te de0 kt) ->
            conScrutinee te de0 kt >>=? \(ConScrutinee d ts de kd) ->
                lookupAlgEntry sig cr d >>=? \(FoundAlg _ ks cs l alg _) ->
                    let lAlg = LookupAlg l alg
                        ka = algKindToKArgs (tConApp d ts) ks lAlg kd (tConSpineConApp d ts)
                     in checkRuntimeType sig cr g wg r >>=? \kr ->
                            checkAltsFinite sig cr g wg (I.forgetTy q) alts cs ts (I.forgetTy r) >>=? \ok ->
                                Just (TypedSynth (I.forgetTy r) (TyCase kq de lAlg ka kr ok) kr)
synthScoped sig cr g wg (I.ECaseR q i e co r alts) =
    checkFiniteKind sig cr g wg q (KTy TMultiplicity) >>=? \kq ->
        synthScoped sig cr g wg e >>=? \(TypedSynth te de0 kt) ->
            conScrutinee te de0 kt >>=? \(ConScrutinee d ts de kd) ->
                lookupAlgEntry sig cr d >>=? \(FoundAlg _ ks cs l alg _) ->
                    let lAlg = LookupAlg l alg
                        ka = algKindToKArgs (tConApp d ts) ks lAlg kd (tConSpineConApp d ts)
                     in checkFiniteKind sig cr g wg i (KTy (tConApp d ts)) >>=? \ki ->
                            coSynthFinite sig cr g wg co >>=? \(CoSynth u1 u2 dco) ->
                                eqTy u1 (I.forgetTy i) >>=? \Refl ->
                                    eqTy u2 (reflect (I.forgetE e)) >>=? \Refl ->
                                        bindMaybeDep2
                                            (checkFiniteKind sig cr g wg r KType)
                                            (checkAltsRFinite sig cr g wg (I.forgetTy q) alts cs ts (I.forgetTy i) d Zero (I.forgetTy r))
                                            (\kr ok -> Just (TypedSynth (I.forgetTy r) (TyCaseR kq de ki dco lAlg ka kr ok) (LiftedResult kr)))
synthScoped sig cr g wg (I.ELet mp a e b) =
    checkFiniteKind sig cr g wg mp (KTy TMultiplicity) >>=? \kmp ->
        bindMaybeDep2 (checkFiniteKind sig cr g wg a KType) (checkFinite sig cr g wg e (I.forgetTy a)) $ \ka de ->
            synthScoped sig cr (ETerm (I.forgetTy a) : g) (ExtendCtx (TermEntry (LiftedResult ka)) wg) b >>=? \(TypedSynth r db kr) ->
                freshDecTy Zero r >>=? \fr ->
                    letIndexDec (I.forgetTy mp) (I.forgetE b) >>=? \li ->
                        Just (TypedSynth (lowerTy r) (TyLet kmp ka de db fr li) (lowerFreshTerm sig g (I.forgetTy a) r ka fr kr))
synthScoped sig cr g wg (I.EFix a e) =
    checkFiniteKind sig cr g wg a KType >>=? \ka ->
        checkFinite sig cr (ETerm (I.forgetTy a) : g) (ExtendCtx (TermEntry (LiftedResult ka)) wg) e (shiftTy Zero (I.forgetTy a)) >>=? \de ->
            Just (TypedSynth (I.forgetTy a) (TyFix ka de) (LiftedResult ka))
synthScoped sig cr g wg (I.EAbsurd r co) =
    coSynthFinite sig cr g wg co >>=? \(CoSynth t1 t2 dco) ->
        bindMaybeDep2
            (apartDec t1 t2)
            (checkFiniteKind sig cr g wg r KType)
            (\ap kr -> Just (TypedSynth (I.forgetTy r) (TyAbsurd dco ap kr) (LiftedResult kr)))
synthScoped _ _ _ wg (I.ETy _) = Nothing
synthScoped sig cr g wg (I.ESizeOrdLam p body) =
    isSizeOrdPredDec (I.forgetTy p) >>=? \isp ->
        checkFiniteKind sig cr g wg p (KUnboxed ZeroBitRep) >>=? \kp ->
            synthScoped sig cr (ESizeOrd (I.forgetTy p) : g) (ExtendCtx (SizeOrdEntry isp kp) wg) body >>=? \(TypedSynth rb db sort) -> case sort of
                LiftedResult krb ->
                    let r = lowerTy rb
                     in eqTy rb (shiftTy Zero r) >>=? \Refl ->
                            let kr = kindStrengthenShiftEq sig Zero g r KType InsZ krb
                             in Just (TypedSynth (TSizeArr (I.forgetTy p) r) (TySizeOrdLam isp kp (Is r) kr db) (LiftedResult (KSizeArr kp kr)))
                SoloResult _ -> Nothing
                PrimitiveResult -> Nothing
synthScoped sig cr g wg (I.ESizeSubLam a b body) =
    checkFiniteKind sig cr g wg a KType >>=? \ka ->
        checkFiniteKind sig cr g wg b KType >>=? \kb ->
            synthScoped sig cr (ESizeSub (I.forgetTy a) (I.forgetTy b) : g) (ExtendCtx (SizeSubEntry ka kb) wg) body >>=? \(TypedSynth rb db sort) -> case sort of
                LiftedResult krb ->
                    let r = lowerTy rb
                     in eqTy rb (shiftTy Zero r) >>=? \Refl ->
                            let kr = kindStrengthenShiftEq sig Zero g r KType InsZ krb
                             in Just (TypedSynth (TSizeArr (TSizeSub (I.forgetTy a) (I.forgetTy b)) r) (TySizeSubLam ka kb (Is r) kr db) (LiftedResult (KSizeArr (KSizeSub ka kb) kr)))
                SoloResult _ -> Nothing
                PrimitiveResult -> Nothing
synthScoped sig cr g wg (I.ESizeOrdApp f ev) =
    synthScoped sig cr g wg f >>=? \(TypedSynth tf df kf) -> case tf of
        TSizeArr p r ->
            sizeOrdSynthFinite sig cr g wg ev >>=? \(SizeOrdSynth p' dev) ->
                eqTy p p' >>=? \Refl -> case kf of
                    LiftedResult (KSizeArr _ kr) -> Just (TypedSynth r (TySizeOrdApp df dev) (LiftedResult kr))
        _ -> Nothing
synthScoped sig cr g wg (I.ESizeSubApp f sc) =
    synthScoped sig cr g wg f >>=? \(TypedSynth tf df kf) -> case tf of
        TSizeArr (TSizeSub a b) r ->
            sizeSubSynthFinite sig cr g wg sc >>=? \(SizeSubSynth a' b' dsc) ->
                eqTy a a' >>=? \Refl ->
                    eqTy b b' >>=? \Refl -> case kf of
                        LiftedResult (KSizeArr _ kr) -> Just (TypedSynth r (TySizeSubApp df dsc) (LiftedResult kr))
        _ -> Nothing
synthScoped sig cr g wg (I.EDelay s i f body) =
    checkFiniteKind sig cr g wg i (sizeSortKind s) >>=? \ki ->
        synthFiniteKind sig cr g wg f >>=? \case
            SynthKind (KFun _ (KTy TSize) KType) kf ->
                synthScoped sig cr g wg body >>=? \case
                    TypedSynth (TAll _ _ (KTy TSize) (TSizeArr (TSizeLt s' (TVar Zero) i') (TApp f' (TVar Zero)))) dbody _ ->
                        eqSizeSort s s' >>=? \Refl ->
                            eqTy i' (shiftTy Zero (I.forgetTy i)) >>=? \Refl ->
                                eqTy f' (shiftTy Zero (I.forgetTy f)) >>=? \Refl ->
                                    Just (TypedSynth (TDelayed s (I.forgetTy i) (I.forgetTy f)) (TyDelay ki kf dbody) (LiftedResult (KDelayed ki kf)))
                    _ -> Nothing
            _ -> Nothing
synthScoped sig cr g wg (I.EForce j ev d) =
    synthScoped sig cr g wg d >>=? \case
        TypedSynth (TDelayed s i f) dd (LiftedResult (KDelayed _ kf)) ->
            checkFiniteKind sig cr g wg j (KTy TSize) >>=? \kj ->
                sizeOrdSynthFinite sig cr g wg ev >>=? \(SizeOrdSynth p dev) ->
                    eqTy p (TSizeLt s (I.forgetTy j) i) >>=? \Refl ->
                        Just (TypedSynth (TApp f (I.forgetTy j)) (TyForce dd kj dev) (LiftedResult (KApp kf kj TRKType)))
        _ -> Nothing
synthScoped sig cr g wg (I.ECoerceSize e sc) =
    bindMaybeDep2 (synthScoped sig cr g wg e) (sizeSubSynthFinite sig cr g wg sc) $ \(TypedSynth t1 de _) (SizeSubSynth u1 u2 dsc) ->
        eqTy t1 u1 >>=? \Refl ->
            sizeSubEndKind sig g wg (I.forgetSizeSub sc) dsc RightEnd >>=? \ku2 ->
                Just (TypedSynth u2 (TyCoerceSize de dsc) (LiftedResult ku2))

-- | Accept the two multiplicities supported by the singleton branch rule.
checkSoloArmMult :: foreach (q :: Ty) -> Maybe (SoloArmMult q)
checkSoloArmMult TMultOne = Just SoloOne
checkSoloArmMult TMultMany = Just SoloMany
checkSoloArmMult _ = Nothing

-- | A primitive cast requires the same runtime representation on both sides.
primitiveSource :: foreach (t :: Ty) (q :: PrimTy) -> RuntimeType sig g t -> Maybe Unit
primitiveSource (TPrim p) q PrimitiveResult =
    eqKind (KUnboxed (primRep p)) (KUnboxed (primRep q)) >>=? \Refl -> Just ()
primitiveSource _ _ _ = Nothing

-- | Build a nominal cast from its source sort and the demanded target kind.
castIn ::
    foreach (t :: Ty) (u :: Ty) ->
    RuntimeType sig g t ->
    HasType sig g e t ->
    CoHas sig g c t u ->
    (foreach (k :: Kind) -> Maybe (HasKind sig g u k)) ->
    Maybe (HasType sig g (ECast e c) u)
castIn t u source de dc target = case u of
    TPrim p -> primitiveSource t p source >>=? \() -> Just (TyCastPrim de dc)
    TSolo _ -> case source of
        SoloResult _ -> target (KUnboxed LiftedSoloRep) >>=? \(KSolo kf) -> Just (TyCastSolo de dc kf)
        _ -> Nothing
    _ -> case source of
        SoloResult _ -> Nothing
        PrimitiveResult -> Nothing
        LiftedResult kt -> case dc of
            CRefl _ -> Just (TyCast de dc kt)
            _ -> target KType >>=? \ku -> Just (TyCast de dc ku)

-- | Build a representational cast from its source sort and the demanded target kind.
castRIn ::
    foreach (t :: Ty) (u :: Ty) ->
    RuntimeType sig g t ->
    HasType sig g e t ->
    RCoHas sig g c t u ->
    (foreach (k :: Kind) -> Maybe (HasKind sig g u k)) ->
    Maybe (HasType sig g (ECastR e c) u)
castRIn t u source de dc target = case u of
    TPrim p -> primitiveSource t p source >>=? \() -> Just (TyCastRPrim de dc)
    TSolo _ -> case source of
        SoloResult _ -> target (KUnboxed LiftedSoloRep) >>=? \(KSolo kf) -> Just (TyCastRSolo de dc kf)
        _ -> Nothing
    _ -> case source of
        SoloResult _ -> Nothing
        PrimitiveResult -> Nothing
        LiftedResult kt -> case dc of
            RCRefl _ -> Just (TyCastR de dc kt)
            _ -> target KType >>=? \ku -> Just (TyCastR de dc ku)

-- | Keep evidence that a computed condition holds.
isTrue :: foreach (b :: Bool) -> b :~: ok -> Maybe (ok :~: True)
isTrue True Refl = Just Refl
isTrue False _ = Nothing

-- | Check a lifted type or a concrete primitive result.
checkRuntimeType :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (r :: I.Ty (LocalScope g)) -> Maybe (RuntimeType sig g (I.forgetTy r))
checkRuntimeType sig cr g wg r = case r of
    I.TSolo field -> SoloResult <$> checkFiniteKind sig cr g wg field KType
    I.TPrim _ -> Just PrimitiveResult
    _ -> case checkFiniteKind sig cr g wg r KType of
        Just k -> Just (LiftedResult @sig @g @(I.forgetTy r) k)
        Nothing -> Nothing

-- | Check each literal alternative at the same result type.
checkLitBranches :: foreach (ks :: List PrimLit) -> TermChecks sig g es -> foreach (t :: Ty) -> Maybe (LitBranches sig g ks es t)
checkLitBranches [] NoTermChecks _ = Just LBNil
checkLitBranches (_ : ks) (CheckTerm _ atType es) t =
    bindMaybeDep2 (atType t) (checkLitBranches ks es t) (\de ds -> Just (LBCons de ds))
checkLitBranches _ _ _ = Nothing

-- | Decide whether @r@ is a valid multiplicity product of @p@ and @q@.
decMultProd :: foreach (p :: Ty) (q :: Ty) (r :: Ty) -> Maybe (MultProd p q r)
decMultProd p q r =
    (eqTy p TMultOne >>=? \Refl -> eqTy q r >>=? \Refl -> Just MPOneL)
        <|> (eqTy q TMultOne >>=? \Refl -> eqTy p r >>=? \Refl -> Just MPOneR)
        <|> (eqTy p TMultMany >>=? \Refl -> eqTy r TMultMany >>=? \Refl -> Just MPManyL)
        <|> (eqTy q TMultMany >>=? \Refl -> eqTy r TMultMany >>=? \Refl -> Just MPManyR)
        <|> (eqTy (TMultMul p q) r >>=? \Refl -> Just MPMul)

-- | Canonical telescope-scoped multiplicities for an ordinary match alternative.
data SlotMultsCanon (q :: Ty) (slots :: List Slot) (env :: List Arg) where
    SlotMultsCanon :: foreach (pis :: List Ty) -> SlotMultsOk q slots env pis -> SlotMultsCanon q slots env

slotMultsCanonical :: foreach (q :: Ty) (slots :: List Slot) (env :: List Arg) -> SlotMultsCanon q slots env
slotMultsCanonical _ [] _ = SlotMultsCanon [] SlotMultsNil
slotMultsCanonical q (SEx _ : slots) env = case slotMultsCanonical (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero env) of
    SlotMultsCanon pis rest -> SlotMultsCanon pis (SlotMultsEx rest)
slotMultsCanonical q (SEq (MkEqn _ _) : slots) env = case slotMultsCanonical (shiftTy Zero q) slots (ArgCo (CoVar Zero) : shiftArgs Zero env) of
    SlotMultsCanon pis rest -> SlotMultsCanon pis (SlotMultsEq rest)
slotMultsCanonical q (SEqR (MkEqn _ _) : slots) env = case slotMultsCanonical (shiftTy Zero q) slots (shiftArgs Zero env) of
    SlotMultsCanon pis rest -> SlotMultsCanon pis (SlotMultsEqR rest)
slotMultsCanonical q (SPrimField _ : slots) env = case slotMultsCanonical q slots env of
    SlotMultsCanon pis rest -> SlotMultsCanon pis (SlotMultsPrim rest)
slotMultsCanonical q (SSizeOrd _ _ _ _ : slots) env = case slotMultsCanonical q slots env of
    SlotMultsCanon pis rest -> SlotMultsCanon pis (SlotMultsSizeOrd rest)
slotMultsCanonical q (SField fieldPi _ : slots) env =
    let mp = caseFieldMultOk q (substParamsD Zero env fieldPi)
     in case slotMultsCanonical (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero env) of
            SlotMultsCanon pis rest -> SlotMultsCanon (caseFieldMult q (substParamsD Zero env fieldPi) : pis) (SlotMultsField mp rest)

-- | Canonical telescope-scoped multiplicities for a retained match alternative.
data FieldMultsCanon (q :: Ty) (mpis :: List Ty) (env :: List Arg) where
    FieldMultsCanon :: foreach (pis :: List Ty) -> FieldMultsOk q mpis env pis -> FieldMultsCanon q mpis env

fieldMultsCanonical :: foreach (q :: Ty) (mpis :: List Ty) (env :: List Arg) -> FieldMultsCanon q mpis env
fieldMultsCanonical _ [] _ = FieldMultsCanon [] FieldMultsNil
fieldMultsCanonical q (fieldPi : mpis) env =
    let mp = caseFieldMultOk q (substParamsD Zero env fieldPi)
     in case fieldMultsCanonical (shiftTy Zero q) mpis (ArgTy (TVar Zero) : shiftArgs Zero env) of
            FieldMultsCanon pis rest -> FieldMultsCanon (caseFieldMult q (substParamsD Zero env fieldPi) : pis) (FieldMultsCons mp rest)

-- | Extract telescope-scoped field multiplicities from an ordinary alternative's type.
extractSlotPis :: List Slot -> Ty -> Maybe (List Ty)
extractSlotPis [] _ = Just []
extractSlotPis (SEx _ : slots) (TAll _ _ _ body) = extractSlotPis slots body
extractSlotPis (SEq _ : slots) (TCoArr _ _ body) = extractSlotPis slots body
extractSlotPis (SEqR _ : slots) (TCoArrR _ _ body) = extractSlotPis slots body
extractSlotPis (SPrimField _ : slots) (TArr _ _ _ _ body) = extractSlotPis slots body
extractSlotPis (SSizeOrd _ _ _ _ : slots) (TSizeArr _ body) = extractSlotPis slots body
extractSlotPis (SField _ _ : slots) (TPi _ _ altPi _ body) = (altPi :) <$> extractSlotPis slots body
extractSlotPis (SField _ _ : slots) (TArr _ _ altPi _ body) = (\rest -> altPi : shiftSlotPis Zero slots rest) <$> extractSlotPis slots body
extractSlotPis _ _ = Nothing

-- | Extract telescope-scoped field multiplicities from a retained alternative's type.
extractFieldPis :: List Ty -> Ty -> Maybe (List Ty)
extractFieldPis [] _ = Just []
extractFieldPis (_ : mpis) (TPi _ _ altPi _ body) = (altPi :) <$> extractFieldPis mpis body
extractFieldPis _ _ = Nothing

-- | Check that candidate alternative multiplicities satisfy 'SlotMultsOk'.
decSlotMults :: foreach (q :: Ty) (slots :: List Slot) (env :: List Arg) (pis :: List Ty) -> Maybe (SlotMultsOk q slots env pis)
decSlotMults _ [] _ [] = Just SlotMultsNil
decSlotMults q (SEx _ : slots) env pis = SlotMultsEx <$> decSlotMults (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero env) pis
decSlotMults q (SEq (MkEqn _ _) : slots) env pis = SlotMultsEq <$> decSlotMults (shiftTy Zero q) slots (ArgCo (CoVar Zero) : shiftArgs Zero env) pis
decSlotMults q (SEqR (MkEqn _ _) : slots) env pis = SlotMultsEqR <$> decSlotMults (shiftTy Zero q) slots (shiftArgs Zero env) pis
decSlotMults q (SPrimField _ : slots) env pis = SlotMultsPrim <$> decSlotMults q slots env pis
decSlotMults q (SSizeOrd _ _ _ _ : slots) env pis = SlotMultsSizeOrd <$> decSlotMults q slots env pis
decSlotMults q (SField fieldPi _ : slots) env (altPi : pis) =
    decMultProd q (substParamsD Zero env fieldPi) altPi >>=? \mp ->
        decSlotMults (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero env) pis >>=? \rest ->
            Just (SlotMultsField mp rest)
decSlotMults _ _ _ _ = Nothing

-- | Check that candidate retained alternative multiplicities satisfy 'FieldMultsOk'.
decFieldMults :: foreach (q :: Ty) (mpis :: List Ty) (env :: List Arg) (pis :: List Ty) -> Maybe (FieldMultsOk q mpis env pis)
decFieldMults _ [] _ [] = Just FieldMultsNil
decFieldMults q (fieldPi : mpis) env (altPi : pis) =
    decMultProd q (substParamsD Zero env fieldPi) altPi >>=? \mp ->
        decFieldMults (shiftTy Zero q) mpis (ArgTy (TVar Zero) : shiftArgs Zero env) pis >>=? \rest ->
            Just (FieldMultsCons mp rest)
decFieldMults _ _ _ _ = Nothing

-- | Check each ordinary alternative at its canonical or inferred product multiplicities.
checkAltsFinite ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (q :: Ty) (alts :: List (I.Expr (LocalScope g))) (cs :: List Con) (ts :: List Ty) (r :: Ty) ->
    Maybe (AltsOk sig g q (I.forgetEs alts) cs ts r)
checkAltsFinite _ _ _ _ _ [] [] _ _ = Just AltsNil
checkAltsFinite sig cr g wg q (alt : alts) (MkCon slots : cs) ts r =
    let env = tyArgs (revTys ts)
     in checkAltsFinite sig cr g wg q alts cs ts r >>=? \rest ->
            case slotMultsCanonical q slots env of
                SlotMultsCanon canonPis smCanon ->
                    case checkFinite sig cr g wg alt (galtTy slots canonPis env r) of
                        Just d -> Just (AltsCons smCanon d rest)
                        Nothing ->
                            synthFinite sig cr g wg alt >>=? \(Synth altT d) ->
                                case Is (extractSlotPis slots altT) of
                                    Is (Just pis) ->
                                        decSlotMults q slots env pis >>=? \sm ->
                                            eqTy altT (galtTy slots pis env r) >>=? \Refl ->
                                                Just (AltsCons sm d rest)
                                    Is Nothing -> Nothing
checkAltsFinite _ _ _ _ _ _ _ _ _ = Nothing

-- | Check each retained alternative with the constructor number and scrutinee index.
checkAltsRFinite ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (q :: Ty) (alts :: List (I.Expr (LocalScope g))) (cs :: List Con) (ts :: List Ty) (i :: Ty) (d :: Nat) (j :: Nat) (r :: Ty) ->
    Maybe (AltsROk sig g q (I.forgetEs alts) cs ts i d j r)
checkAltsRFinite _ _ _ _ _ [] [] _ _ _ _ _ = Just AltsRNil
checkAltsRFinite sig cr g wg q (alt : alts) (MkCon slots : cs) ts i d j r =
    let env = tyArgs (revTys ts)
     in fieldsOfCheck slots >>=? \(ConFields mpis fs fo) ->
            checkAltsRFinite sig cr g wg q alts cs ts i d (Succ j) r >>=? \rest ->
                case fieldMultsCanonical q mpis env of
                    FieldMultsCanon canonPis fmCanon ->
                        case checkFinite sig cr g wg alt (altTy canonPis fs env i d j ts r []) of
                            Just da -> Just (AltsRCons fo fmCanon da rest)
                            Nothing ->
                                synthFinite sig cr g wg alt >>=? \(Synth altT da) ->
                                    case Is (extractFieldPis mpis altT) of
                                        Is (Just pis) ->
                                            decFieldMults q mpis env pis >>=? \fm ->
                                                eqTy altT (altTy pis fs env i d j ts r []) >>=? \Refl ->
                                                    Just (AltsRCons fo fm da rest)
                                        Is Nothing -> Nothing
checkAltsRFinite _ _ _ _ _ _ _ _ _ _ _ _ = Nothing

-- | Capture each expression in the context of its field or alternative.
checksForTerms ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (es :: List (I.Expr (LocalScope g))) -> TermChecks sig g (I.forgetEs es)
checksForTerms _ _ _ _ [] = NoTermChecks
checksForTerms sig cr g wg (e : es) = CheckTerm (Is (I.forgetE e)) (\t -> checkFinite sig cr g wg e t) (checksForTerms sig cr g wg es)

-- | Check a finite expression against the supplied result type.
checkFinite :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (e :: I.Expr (LocalScope g)) (a :: Ty) -> Maybe (HasType sig g (I.forgetE e) a)
checkFinite sig cr g wg e a = case e of
    I.ECast source co ->
        bindMaybeDep2 (synthScoped sig cr g wg source) (coSynthFinite sig cr g wg co) $ \(TypedSynth t de sourceSort) (CoSynth u v dc) ->
            eqTy t u >>=? \Refl -> eqTy a v >>=? \Refl -> castIn t v sourceSort de dc (\k -> nominalAt sig cr g wg co v k dc RightEnd)
    I.ECastR source co ->
        bindMaybeDep2 (synthScoped sig cr g wg source) (rcoSynthFinite sig cr g wg co) $ \(TypedSynth t de sourceSort) (RCoSynth u v dc) ->
            eqTy t u >>=? \Refl -> eqTy a v >>=? \Refl -> castRIn t v sourceSort de dc (\k -> representationalAt sig cr g wg co v k dc RightEnd)
    _ -> synthScoped sig cr g wg e >>=? \(TypedSynth b d _) -> eqTy a b >>=? \Refl -> Just d

{- | Return the derivation at its expected type.
| Check a selected endpoint at the required kind. Reflexivity exposes its input directly.
-}
nominalAt ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (co :: I.Co (LocalScope g)) (t :: Ty) (k :: Kind) ->
    CoHas sig g (I.forgetCo co) a b ->
    End a b t ->
    Maybe (HasKind sig g t k)
nominalAt sig cr g wg (I.CoRefl raw) _ k (CRefl _) side = case sameEndpoint side of
    Refl -> checkFiniteKind sig cr g wg raw k
nominalAt sig cr g wg co t k dc side = atKind k (nominalKind sig cr g wg co t dc side)

-- | Check the selected representational endpoint using its nominal evidence when available.
representationalAt ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (co :: I.RCo (LocalScope g)) (t :: Ty) (k :: Kind) ->
    RCoHas sig g (I.forgetRCo co) a b ->
    End a b t ->
    Maybe (HasKind sig g t k)
representationalAt sig cr g wg (I.RCoRefl raw) _ k (RCRefl _) side = case sameEndpoint side of
    Refl -> checkFiniteKind sig cr g wg raw k
representationalAt sig cr g wg (I.RCoSub co) t k (RCSub dc) side = nominalAt sig cr g wg co t k dc side
representationalAt sig cr g wg co t k dc side = atKind k (representationalKind sig cr g wg co t dc side)

-- | The two argument sequences meet their respective dependent parameter telescopes.
data KindedArgs sig g as bs ks left right where
    KindedArgs :: KArgs sig g as ks left -> KArgs sig g bs ks right -> KindedArgs sig g as bs ks left right

kindCoArgs ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (cs :: List (I.Co (LocalScope g))) (as :: List Ty) (bs :: List Ty) (ks :: List Kind) (left :: List Ty) (right :: List Ty) ->
    CoArgs sig g (I.forgetCos cs) as bs -> Maybe (KindedArgs sig g as bs ks left right)
kindCoArgs _ _ _ _ [] [] [] [] _ _ CoArgsNil = Just (KindedArgs KArgsNil KArgsNil)
kindCoArgs sig cr g wg (c : cs) (a : as) (b : bs) (k : ks) left right (CoArgsCons d ds) =
    nominalAt sig cr g wg c a (substParamsKind left k) d LeftEnd >>=? \ka ->
        nominalAt sig cr g wg c b (substParamsKind right k) d RightEnd >>=? \kb ->
            kindCoArgs sig cr g wg cs as bs ks (a : left) (b : right) ds >>=? \(KindedArgs xs ys) ->
                Just (KindedArgs (KArgsCons ka xs) (KArgsCons kb ys))
kindCoArgs _ _ _ _ _ _ _ _ _ _ _ = Nothing

-- | A primitive type can index a kind directly.
indexDomain ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (co :: I.Co (LocalScope g)) (t :: Ty) ->
    CoHas sig g (I.forgetCo co) a b -> End a b t -> Maybe (WfKind sig g (KTy t))
indexDomain _ _ _ _ _ (TPrim _) _ _ = Just WfKPrimIndex
indexDomain sig cr g wg co t dc side = nominalAt sig cr g wg co t KType dc side >>=? \kt -> Just (WfKTy kt)

sameEndpoint :: End a a t -> a :~: t
sameEndpoint LeftEnd = Refl
sameEndpoint RightEnd = Refl

-- | Type an unreflected index by descending through the original type syntax.
unreflectedTerm ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (t :: I.Ty (LocalScope g)) -> Maybe (Synth sig (relCtx g) (unreflect (I.forgetTy t)))
unreflectedTerm sig _ g _ (I.TVar x) = case (kindFromEntry (lookupFinite g x) :: Maybe (SynthKind sig g (TVar (finToNat x)))) of
    Just (SynthKind (KTy a) k) -> Just (Synth a (unreflectTyping g (TVar (finToNat x)) k))
    _ -> Nothing
unreflectedTerm _ _ _ _ I.TMultOne = Just (Synth TMultiplicity TyMultOne)
unreflectedTerm _ _ _ _ I.TMultMany = Just (Synth TMultiplicity TyMultMany)
unreflectedTerm sig cr g wg (I.TMultMul p q) =
    unreflectedTerm sig cr g wg p >>=? \(Synth tp dp) ->
        eqTy tp TMultiplicity >>=? \Refl ->
            unreflectedTerm sig cr g wg q >>=? \(Synth tq dq) ->
                eqTy tq TMultiplicity >>=? \Refl ->
                    Just (Synth TMultiplicity (TyMultMul dp dq))
unreflectedTerm _ _ _ _ I.TSize0 = Just (Synth TSize TySize0)
unreflectedTerm sig cr g wg (I.TSizeUp i) =
    unreflectedTerm sig cr g wg i >>=? \(Synth ti di) ->
        eqTy ti TSize >>=? \Refl -> Just (Synth TSize (TySizeUp di))
unreflectedTerm sig cr g wg (I.TSizeMax i j) =
    unreflectedTerm sig cr g wg i >>=? \(Synth ti di) ->
        eqTy ti TSize >>=? \Refl ->
            unreflectedTerm sig cr g wg j >>=? \(Synth tj dj) ->
                eqTy tj TSize >>=? \Refl -> Just (Synth TSize (TySizeMax di dj))
unreflectedTerm sig cr g wg (I.TSizeFin i) =
    unreflectedTerm sig cr g wg i >>=? \(Synth ti di) ->
        eqTy ti TSize >>=? \Refl -> Just (Synth TExtSize (TySizeFin di))
unreflectedTerm _ _ _ _ I.TSizeInfty = Just (Synth TExtSize TySizeInfty)
unreflectedTerm sig cr g wg (I.TTm e) = synthRelevant sig cr g wg e
unreflectedTerm sig cr g wg (I.TPro d i ts fs) = case relCtxLength g of
    Refl ->
        lookupAlgEntry sig cr d >>=? \(FoundAlg _ ks cons ld alg ctbl) ->
            lookupConTable cons alg ctbl i >>=? \(Found (MkCon slots) lc) ->
                fieldsOfCheck slots >>=? \(ConFields _ fts fo) ->
                    eqTags (tagsTmTys (I.forgetTys fs)) (slotOrder slots) >>=? \Refl ->
                        checkFiniteKArgs (checksForTypes sig cr (relCtx g) (relWfCtx g wg) ts) ks [] >>=? \ka ->
                            unreflectedFields sig cr g wg fs (tyArgs (revTys (I.forgetTys ts))) fts fo >>=? \ok ->
                                Just (Synth (tConApp d (I.forgetTys ts)) (TyCon (LookupAlg ld alg) lc ka ok))
unreflectedTerm _ _ _ _ _ = Nothing

-- | Only ordinary fields have the tags emitted by unreflection.
unreflectedFields ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (fs :: List (I.Ty (LocalScope g))) (env :: List Arg) (fts :: List Ty) ->
    FieldsOf slots mpis fts ->
    Maybe (SlotsOk sig (relCtx g) slots [] [] (unreflects (I.forgetTys fs)) env)
unreflectedFields _ _ _ _ [] _ [] FieldsOfNil = Just SlotsNil
unreflectedFields sig cr g wg (f : fs) env (a : as) (FieldsOfCons fo) =
    unreflectedTerm sig cr g wg f >>=? \(Synth ty value) ->
        eqTy ty (substParamsD Zero env a) >>=? \Refl ->
            unreflectedFields sig cr g wg fs (ArgTy (reflect (unreflect (I.forgetTy f))) : env) as fo >>=? \rest -> Just (SlotsField value rest)
unreflectedFields _ _ _ _ _ _ _ _ = Nothing

-- | Synthesize an expression endpoint in the relevant context under its original coercion.
endTerm ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (co :: I.Co (LocalScope g)) (t :: Ty) ->
    CoHas sig g (I.forgetCo co) a b ->
    End a b t ->
    Maybe (Synth sig (relCtx g) (unreflect t))
endTerm sig cr g wg (I.CoRefl raw) _ (CRefl _) side = case sameEndpoint side of
    Refl -> unreflectedTerm sig cr g wg raw
endTerm sig cr g wg (I.CoSym c) t (CSym d) LeftEnd = endTerm sig cr g wg c t d RightEnd
endTerm sig cr g wg (I.CoSym c) t (CSym d) RightEnd = endTerm sig cr g wg c t d LeftEnd
endTerm sig cr g wg (I.CoTrans c _) t (CTrans d _) LeftEnd = endTerm sig cr g wg c t d LeftEnd
endTerm sig cr g wg (I.CoTrans _ c) t (CTrans _ d) RightEnd = endTerm sig cr g wg c t d RightEnd
endTerm sig cr g wg (I.CoStep e _) _ (CStep _ _ _) LeftEnd = synthRelevant sig cr g wg e
endTerm sig _ g wg (I.CoStep _ e) _ (CStep _ de _) RightEnd = case typedCanon sig (I.forgetE e) de of
    Refl -> case typeOfD sig (relCtx g) (I.forgetE e) de of
        Is a -> Just (Synth a de)
endTerm sig cr g wg (I.CoCall f cs) _ (CCall ds _ _) LeftEnd = case coEndsArgs sig g (I.forgetCos cs) ds of
    Is2 as _ ->
        synthRelevant sig cr g wg f >>=? \hf ->
            callArguments sig cr g wg cs ds (I.forgetE f) hf LeftEnd >>=? reflectTerm sig (applyArgs (I.forgetE f) (unreflects as))
endTerm sig cr g wg (I.CoCall f cs) _ (CCall ds _ _) RightEnd = case coEndsArgs sig g (I.forgetCos cs) ds of
    Is2 _ as ->
        synthRelevant sig cr g wg f >>=? \hf ->
            callArguments sig cr g wg cs ds (I.forgetE f) hf RightEnd >>=? reflectTerm sig (applyArgs (I.forgetE f) (unreflects as))
endTerm sig _ g _ (I.CoGRefl t _) _ (CGRefl kt _ _) LeftEnd = case kindOfD sig g (I.forgetTy t) kt of
    Is (KTy a) -> Just (Synth a (unreflectTyping g (I.forgetTy t) kt))
endTerm sig cr g wg (I.CoGRefl t c) _ (CGRefl kt dc _) RightEnd = coherentTerm sig cr g wg t c kt dc
endTerm sig cr g wg co t dc side = case nominalKind sig cr g wg co t dc side of
    Just (SynthKind (KTy a) hk) -> Just (Synth a (unreflectTyping g t hk))
    _ -> Nothing

-- | Type an unreflected index in the current context @g@.
unreflectedTermIn ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (t :: I.Ty (LocalScope g)) (a :: Ty) -> Maybe (HasType sig g (unreflect (I.forgetTy t)) a)
unreflectedTermIn _ _ g _ (I.TVar x) a = case lookupFinite g x of
    FoundEntry (ETerm b) l -> eqTy b a >>=? \Refl -> Just (TyVar l)
    FoundEntry (ERet b) l -> eqTy b a >>=? \Refl -> Just (TyVarR l)
    FoundEntry (ETypeR b) l -> eqTy b a >>=? \Refl -> Just (TyVarTR l)
    _ -> Nothing
unreflectedTermIn _ _ _ _ I.TMultOne a = eqTy TMultiplicity a >>=? \Refl -> Just TyMultOne
unreflectedTermIn _ _ _ _ I.TMultMany a = eqTy TMultiplicity a >>=? \Refl -> Just TyMultMany
unreflectedTermIn sig cr g wg (I.TMultMul p q) a =
    eqTy TMultiplicity a >>=? \Refl ->
        unreflectedTermIn sig cr g wg p TMultiplicity >>=? \dp ->
            unreflectedTermIn sig cr g wg q TMultiplicity >>=? \dq ->
                Just (TyMultMul dp dq)
unreflectedTermIn _ _ _ _ I.TSize0 a = eqTy TSize a >>=? \Refl -> Just TySize0
unreflectedTermIn sig cr g wg (I.TSizeUp i) a =
    eqTy TSize a >>=? \Refl -> unreflectedTermIn sig cr g wg i TSize >>=? \di -> Just (TySizeUp di)
unreflectedTermIn sig cr g wg (I.TSizeMax i j) a =
    eqTy TSize a >>=? \Refl ->
        unreflectedTermIn sig cr g wg i TSize >>=? \di ->
            unreflectedTermIn sig cr g wg j TSize >>=? \dj -> Just (TySizeMax di dj)
unreflectedTermIn sig cr g wg (I.TSizeFin i) a =
    eqTy TExtSize a >>=? \Refl -> unreflectedTermIn sig cr g wg i TSize >>=? \di -> Just (TySizeFin di)
unreflectedTermIn _ _ _ _ I.TSizeInfty a = eqTy TExtSize a >>=? \Refl -> Just TySizeInfty
unreflectedTermIn sig cr g wg (I.TTm e) a = checkFinite sig cr g wg e a
unreflectedTermIn sig cr g wg (I.TPro d i ts fs) a =
    lookupAlgEntry sig cr d >>=? \(FoundAlg _ ks cons ld alg ctbl) ->
        eqTy (tConApp d (I.forgetTys ts)) a >>=? \Refl ->
            lookupConTable cons alg ctbl i >>=? \(Found (MkCon slots) lc) ->
                fieldsOfCheck slots >>=? \(ConFields _ fts fo) ->
                    eqTags (tagsTmTys (I.forgetTys fs)) (slotOrder slots) >>=? \Refl ->
                        checkFiniteKArgs (checksForTypes sig cr g wg ts) ks [] >>=? \ka ->
                            unreflectedFieldsIn sig cr g wg fs (tyArgs (revTys (I.forgetTys ts))) fts fo >>=? \ok ->
                                Just (TyCon (LookupAlg ld alg) lc ka ok)
unreflectedTermIn _ _ _ _ _ _ = Nothing

-- | Type the ordinary fields of a promoted constructor in @g@.
unreflectedFieldsIn ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (fs :: List (I.Ty (LocalScope g))) (env :: List Arg) (fts :: List Ty) ->
    FieldsOf slots mpis fts ->
    Maybe (SlotsOk sig g slots [] [] (unreflects (I.forgetTys fs)) env)
unreflectedFieldsIn _ _ _ _ [] _ [] FieldsOfNil = Just SlotsNil
unreflectedFieldsIn sig cr g wg (f : fs) env (a : as) (FieldsOfCons fo) =
    unreflectedTermIn sig cr g wg f (substParamsD Zero env a) >>=? \value ->
        unreflectedFieldsIn sig cr g wg fs (ArgTy (reflect (unreflect (I.forgetTy f))) : env) as fo >>=? \rest -> Just (SlotsField value rest)
unreflectedFieldsIn _ _ _ _ _ _ _ _ = Nothing

-- | Recover a term derivation in @g@ for an endpoint of an argument coercion.
endTermIn ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (co :: I.Co (LocalScope g)) (t :: Ty) (a :: Ty) ->
    CoHas sig g (I.forgetCo co) u v ->
    HasKind sig g t (KTy a) ->
    End u v t ->
    Maybe (HasType sig g (unreflect t) a)
endTermIn sig cr g wg (I.CoRefl raw) _ a (CRefl _) _ side = case sameEndpoint side of
    Refl -> unreflectedTermIn sig cr g wg raw a
endTermIn sig cr g wg (I.CoSym c) t a (CSym d) kt LeftEnd =
    endTermIn sig cr g wg c t a d kt RightEnd
endTermIn sig cr g wg (I.CoSym c) t a (CSym d) kt RightEnd =
    endTermIn sig cr g wg c t a d kt LeftEnd
endTermIn sig cr g wg (I.CoTrans c _) t a (CTrans d _) kt LeftEnd =
    endTermIn sig cr g wg c t a d kt LeftEnd
endTermIn sig cr g wg (I.CoTrans _ c) t a (CTrans _ d) kt RightEnd =
    endTermIn sig cr g wg c t a d kt RightEnd
endTermIn sig cr g wg (I.CoGRefl t _) _ a (CGRefl _ _ _) _ LeftEnd =
    unreflectedTermIn sig cr g wg t a
endTermIn sig cr g wg (I.CoGRefl t c) _ b (CGRefl _ dc _) _ RightEnd = case coEnds sig g (I.forgetCo c) dc of
    Is2 a a2 ->
        eqTy a2 b >>=? \Refl ->
            unreflectedTermIn sig cr g wg t a >>=? \de ->
                isTrue (sourceResultForm (unreflect (I.forgetTy t))) Refl >>=? \Refl ->
                    castIn a b (sourceRuntime sig g (unreflect (I.forgetTy t)) wg Refl de) de dc (\k -> nominalAt sig cr g wg c b k dc RightEnd)
endTermIn sig cr g wg (I.CoStep e _) _ a (CStep _ _ _) _ LeftEnd =
    checkFinite sig cr g wg e a >>=? \de -> case typedCanon sig (I.forgetE e) de of
        Refl -> Just de
endTermIn sig cr g wg (I.CoStep _ e) _ a (CStep _ _ _) _ RightEnd =
    checkFinite sig cr g wg e a >>=? \de -> case typedCanon sig (I.forgetE e) de of
        Refl -> Just de
endTermIn sig _ g _ _ t a _ kt _ = termFromKind sig g t a kt

-- | Check the type at this endpoint in the context in which its case is typed.
endAnnotation ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (co :: I.Co (LocalScope g)) (t :: Ty) (k :: Kind) ->
    CoHas sig g (I.forgetCo co) a b ->
    End a b t ->
    Maybe (HasKind sig (relCtx g) t k)
endAnnotation sig cr g wg (I.CoRefl raw) _ k (CRefl _) side = case sameEndpoint side of
    Refl -> case relCtxLength g of
        Refl -> checkFiniteKind sig cr (relCtx g) (relWfCtx g wg) raw k
endAnnotation sig cr g wg co t k dc side = relWkKind g <$> nominalAt sig cr g wg co t k dc side

-- | The inferred type and proof of each arm in one case endpoint.
data TypedArms sig g ts where
    NoArms :: TypedArms sig g []
    NextArm :: Synth sig g (unreflect t) -> TypedArms sig g ts -> TypedArms sig g (t : ts)

data ArmsPair sig g as bs where
    ArmsPair :: TypedArms sig g as -> TypedArms sig g bs -> ArmsPair sig g as bs

synthEndArms ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (ks :: List (I.Co (LocalScope g))) (as :: List Ty) (bs :: List Ty) ->
    CoArgs sig g (I.forgetCos ks) as bs -> Maybe (ArmsPair sig (relCtx g) as bs)
synthEndArms _ _ _ _ [] [] [] CoArgsNil = Just (ArmsPair NoArms NoArms)
synthEndArms sig cr g wg (co : ks) (a : as) (b : bs) (CoArgsCons dc rest) =
    endTerm sig cr g wg co a dc LeftEnd >>=? \(Synth u left) ->
        endTerm sig cr g wg co b dc RightEnd >>=? \(Synth v right) ->
            synthEndArms sig cr g wg ks as bs rest >>=? \(ArmsPair ls rs) ->
                Just (ArmsPair (NextArm (Synth u left) ls) (NextArm (Synth v right) rs))
synthEndArms _ _ _ _ _ _ _ _ = Nothing

ordinaryArms ::
    foreach (q :: Ty) (arms :: List Ty) (cs :: List Con) (ts :: List Ty) (r :: Ty) ->
    TypedArms sig g arms -> Maybe (AltsOk sig g q (unreflects arms) cs ts r)
ordinaryArms _ [] [] _ _ NoArms = Just AltsNil
ordinaryArms q (_ : arms) (MkCon slots : cs) ts r (NextArm (Synth a h) hs) =
    let env = tyArgs (revTys ts)
     in case Is (extractSlotPis slots a) of
            Is (Just pis) ->
                decSlotMults q slots env pis >>=? \sm ->
                    eqTy a (galtTy slots pis env r) >>=? \Refl ->
                        ordinaryArms q arms cs ts r hs >>=? \rest -> Just (AltsCons sm h rest)
            Is Nothing -> Nothing
ordinaryArms _ _ _ _ _ _ = Nothing

retainedArmsAt ::
    foreach (q :: Ty) (arms :: List Ty) (cs :: List Con) (ts :: List Ty) (i :: Ty) (d :: Nat) (j :: Nat) (r :: Ty) ->
    TypedArms sig g arms -> Maybe (AltsROk sig g q (unreflects arms) cs ts i d j r)
retainedArmsAt _ [] [] _ _ _ _ _ NoArms = Just AltsRNil
retainedArmsAt q (_ : arms) (MkCon slots : cs) ts i d j r (NextArm (Synth a h) hs) =
    let env = tyArgs (revTys ts)
     in fieldsOfCheck slots >>=? \(ConFields mpis fs fo) ->
            case Is (extractFieldPis mpis a) of
                Is (Just pis) ->
                    decFieldMults q mpis env pis >>=? \fm ->
                        eqTy a (altTy pis fs env i d j ts r []) >>=? \Refl ->
                            retainedArmsAt q arms cs ts i d (Succ j) r hs >>=? \rest -> Just (AltsRCons fo fm h rest)
                Is Nothing -> Nothing
retainedArmsAt _ _ _ _ _ _ _ _ _ = Nothing

endRuntime ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (co :: I.Co (LocalScope g)) (t :: Ty) ->
    CoHas sig g (I.forgetCo co) a b ->
    End a b t ->
    Maybe (RuntimeType sig (relCtx g) t)
endRuntime sig cr g wg co t@(TSolo _) dc side =
    endAnnotation sig cr g wg co t (KUnboxed LiftedSoloRep) dc side >>=? \(KSolo kf) -> Just (SoloResult kf)
endRuntime _ _ _ _ _ (TPrim _) _ _ = Just PrimitiveResult
endRuntime sig cr g wg co t dc side = endAnnotation sig cr g wg co t KType dc side >>=? \kh -> Just (LiftedResult kh)

-- | Build the endpoint of ordinary case congruence from its checked pieces.
ordinaryEnd ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach
        (q :: I.Ty (LocalScope g))
        (rc :: I.Co (LocalScope g))
        (r :: Ty) ->
    CoHas sig g (I.forgetCo rc) r1 r2 ->
    End r1 r2 r ->
    foreach (sc :: I.Co (LocalScope g)) (s :: Ty) ->
    CoHas sig g (I.forgetCo sc) s1 s2 ->
    End s1 s2 s ->
    foreach (arms :: List Ty) ->
    TypedArms sig (relCtx g) arms ->
    Maybe (HasType sig (relCtx g) (caseTerm (I.forgetTy q) r s arms) r)
ordinaryEnd sig cr g wg q rc r dr re sc s ds se arms hs =
    case relCtxLength g of
        Refl ->
            checkFiniteKind sig cr (relCtx g) (relWfCtx g wg) q (KTy TMultiplicity) >>=? \kq ->
                endTerm sig cr g wg sc s ds se >>=? \(Synth u h) ->
                    case Is (sourceResultForm (unreflect s)) of
                        Is False -> Nothing
                        Is True ->
                            conScrutinee u h (sourceRuntime sig (relCtx g) (unreflect s) (relWfCtx g wg) Refl h) >>=? \(ConScrutinee d ts scrut kd) ->
                                lookupAlgEntry sig cr d >>=? \(FoundAlg _ ks cs ld alg _) ->
                                    let lAlg = LookupAlg ld alg
                                        ka = algKindToKArgs (tConApp d ts) ks lAlg kd (tConSpineConApp d ts)
                                     in endRuntime sig cr g wg rc r dr re >>=? \kr ->
                                            ordinaryArms (I.forgetTy q) arms cs ts r hs >>=? \branches -> Just (TyCase kq scrut lAlg ka kr branches)

-- | Build the retained case using the index and refinement of this endpoint.
retainedEnd ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach
        (q :: I.Ty (LocalScope g))
        (ic :: I.Co (LocalScope g))
        (i :: Ty) ->
    CoHas sig g (I.forgetCo ic) i1 i2 ->
    End i1 i2 i ->
    foreach (refinement :: I.Co (LocalScope g)) (rc :: I.Co (LocalScope g)) (r :: Ty) ->
    CoHas sig g (I.forgetCo rc) r1 r2 ->
    End r1 r2 r ->
    foreach (sc :: I.Co (LocalScope g)) (s :: Ty) ->
    CoHas sig g (I.forgetCo sc) s1 s2 ->
    End s1 s2 s ->
    foreach (arms :: List Ty) ->
    TypedArms sig (relCtx g) arms ->
    Maybe (HasType sig (relCtx g) (retainedCaseTerm (I.forgetTy q) i (I.forgetCo refinement) r s arms) r)
retainedEnd sig cr g wg q ic i di ie refinement rc r dr re sc s ds se arms hs =
    case relCtxLength g of
        Refl ->
            checkFiniteKind sig cr (relCtx g) (relWfCtx g wg) q (KTy TMultiplicity) >>=? \kq ->
                endTerm sig cr g wg sc s ds se >>=? \(Synth u h) ->
                    case Is (sourceResultForm (unreflect s)) of
                        Is False -> Nothing
                        Is True ->
                            conScrutinee u h (sourceRuntime sig (relCtx g) (unreflect s) (relWfCtx g wg) Refl h) >>=? \(ConScrutinee d ts scrut kd) ->
                                lookupAlgEntry sig cr d >>=? \(FoundAlg _ ks cs ld alg _) ->
                                    let lAlg = LookupAlg ld alg
                                        ka = algKindToKArgs (tConApp d ts) ks lAlg kd (tConSpineConApp d ts)
                                     in endAnnotation sig cr g wg ic i (KTy (tConApp d ts)) di ie >>=? \ki ->
                                            coSynthFinite sig cr (relCtx g) (relWfCtx g wg) refinement >>=? \(CoSynth i' s' dco) ->
                                                eqTy i i' >>=? \Refl ->
                                                    eqTy (reflect (unreflect s)) s' >>=? \Refl ->
                                                        endAnnotation sig cr g wg rc r KType dr re >>=? \kr ->
                                                            retainedArmsAt (I.forgetTy q) arms cs ts i d Zero r hs >>=? \branches ->
                                                                Just (TyCaseR kq scrut ki dco lAlg ka kr branches)

-- | Check an expression against a type.
check :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (e :: Expr) (a :: Ty) -> Maybe (HasType sig g e a)
check sig roles g e a = let cr = prepareRoles sig roles in validatedContext sig cr g >>=? \wg -> checkWithContext sig cr g wg e a

checkWithContext :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (e :: Expr) (a :: Ty) -> Maybe (HasType sig g e a)
checkWithContext sig cr g wg e a =
    I.elaborateE (lenCtx g) (lenCtx g) e >>=? \(I.ImageE (Is scoped) Refl) -> checkFinite sig cr g wg scoped a

-- | Check that the slots of a telescope are well formed.
wfSlots :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (ps :: List Entry) -> WfCtx sig ps -> foreach (slots :: List Slot) -> Maybe (WfSlots sig ps slots)
wfSlots _ _ _ _ [] = Just WfSlotsNil
wfSlots sig cr ps wps (SEx k : slots) =
    bindMaybeDep2 (wfKindWithContext sig cr ps wps k) (I.elaborateK (lenCtx ps) (lenCtx ps) k) $ \wk sc ->
        wfSlots sig cr (EType k : ps) (ExtendCtx (TypeEntry wk) wps) slots >>=? \ws ->
            Just (WfSlotsEx wk sc ws)
wfSlots sig cr ps wps (SEq (MkEqn l rt) : slots) =
    synthKind sig cr ps wps l >>=? \(SynthKind _ kl) ->
        bindMaybeDep2 (synthKind sig cr ps wps rt) (I.elaborateTy (lenCtx ps) (lenCtx ps) l) $ \(SynthKind _ kr) sl ->
            bindMaybeDep2 (I.elaborateTy (lenCtx ps) (lenCtx ps) rt) (wfSlots sig cr (ECoer l rt : ps) (ExtendCtx (NomEntry kl kr) wps) slots) $ \sr ws ->
                Just (WfSlotsEq kl kr sl sr ws)
wfSlots sig cr ps wps (SEqR (MkEqn l rt) : slots) =
    checkKindWithContext sig cr ps wps l KType >>=? \kl ->
        bindMaybeDep2 (checkKindWithContext sig cr ps wps rt KType) (I.elaborateTy (lenCtx ps) (lenCtx ps) l) $ \kr sl ->
            bindMaybeDep2 (I.elaborateTy (lenCtx ps) (lenCtx ps) rt) (wfSlots sig cr ps wps slots) $ \sr ws ->
                Just (WfSlotsEqR kl kr sl sr ws)
wfSlots sig cr ps wps (SPrimField _ : slots) = wfSlots sig cr ps wps slots >>=? \ws -> Just (WfSlotsPrim ws)
wfSlots sig cr ps wps (SSizeOrd rel s l rt : slots) =
    checkKindWithContext sig cr ps wps l (sizeOrdLeftKind rel s) >>=? \kl ->
        bindMaybeDep2 (checkKindWithContext sig cr ps wps rt (sizeSortKind s)) (I.elaborateTy (lenCtx ps) (lenCtx ps) l) $ \kr sl ->
            bindMaybeDep2 (I.elaborateTy (lenCtx ps) (lenCtx ps) rt) (wfSlots sig cr ps wps slots) $ \sr ws ->
                Just (WfSlotsSizeOrd kl kr sl sr ws)
wfSlots sig cr ps wps (SField mp f : slots) =
    bindMaybeDep2 (checkKindWithContext sig cr ps wps mp (KTy TMultiplicity)) (I.elaborateTy (lenCtx ps) (lenCtx ps) mp) $ \kmp scmp ->
        bindMaybeDep2 (checkKindWithContext sig cr ps wps f KType) (I.elaborateTy (lenCtx ps) (lenCtx ps) f) $ \k sc ->
            wfSlots sig cr (ERet f : ps) (ExtendCtx (RetEntry (LiftedResult k)) wps) slots >>=? \ws ->
                Just (WfSlotsField kmp scmp k sc ws)

-- | Check the parameter telescope kinds of a declaration.
wfKinds :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (ps :: List Entry) -> WfCtx sig ps -> foreach (ks :: List Kind) -> Maybe (WfKinds sig ps ks)
wfKinds _ _ _ _ [] = Just WfKindsNil
wfKinds sig cr ps wps (k : ks) =
    bindMaybeDep2 (wfKindWithContext sig cr ps wps k) (I.elaborateK Zero (lenCtx ps) k) $ \wk sc ->
        wfKinds sig cr (EType k : ps) (ExtendCtx (TypeEntry wk) wps) ks >>=? \wks -> Just (WfKindsCons wk sc wks)

-- | Check the arguments of a construction at a telescope.
checkFiniteSlots ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (slots :: List Slot) (xs :: List (I.Ty (LocalScope g))) (kos :: List (I.RArg (LocalScope g))) (es :: List (I.Expr (LocalScope g))) (env :: List Arg) ->
    Maybe (SlotsOk sig g slots (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es) env)
checkFiniteSlots sig cr g wg slots xs kos es env =
    checkSlots slots (checksForTypes sig cr g wg xs) (checksForCoArgs sig cr g wg kos) (checksForTerms sig cr g wg es) env

-- | Capture each equality argument before the slot supplies its endpoints.
checksForCoArgs ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (args :: List (I.RArg (LocalScope g))) -> CoArgChecks sig g (I.forgetRArgs args)
checksForCoArgs _ _ _ _ [] = NoCoArgChecks
checksForCoArgs sig cr g wg (arg : cs) = case arg of
    I.RANom c ->
        CheckNom
            (Is (I.forgetCo c))
            ( \l r ->
                coSynthFinite sig cr g wg c >>=? \(CoSynth a b d) ->
                    eqTy a l >>=? \Refl -> eqTy b r >>=? \Refl -> Just d
            )
            (checksForCoArgs sig cr g wg cs)
    I.RARep c ->
        CheckRep
            ( \l r ->
                rcoSynthFinite sig cr g wg c >>=? \(RCoSynth a b d) ->
                    eqTy a l >>=? \Refl -> eqTy b r >>=? \Refl -> Just d
            )
            (checksForCoArgs sig cr g wg cs)
    I.RASizeOrd ev ->
        CheckSizeOrd
            ( \p ->
                sizeOrdSynthFinite sig cr g wg ev >>=? \(SizeOrdSynth p' d) ->
                    eqTy p p' >>=? \Refl -> Just d
            )
            (checksForCoArgs sig cr g wg cs)
    I.RASizeSub _ -> CheckSizeSub
    I.RAPhant _ _ -> PhantomArg

-- | Outer head tag witness for a type.
data TyHeadOf (t :: Ty) where
    TyHeadOf :: foreach (h :: Nat) -> TyHead t h -> TyHeadOf t

-- | Compute the tag of a rigid outer type form.
tyHeadOf :: foreach (t :: Ty) -> Maybe (TyHeadOf t)
tyHeadOf (TArr _ _ _ _ _) = Just (TyHeadOf 0 THArr)
tyHeadOf (TAll _ _ _ _) = Just (TyHeadOf 1 THAll)
tyHeadOf (TPi _ v _ _ _) = Just (TyHeadOf (retHeadTag v) THPi)
tyHeadOf (TCoArr _ _ _) = Just (TyHeadOf 3 THCoArr)
tyHeadOf (TCoArrR _ _ _) = Just (TyHeadOf 10 THCoArrR)
tyHeadOf (TCon _) = Just (TyHeadOf 4 THCon)
tyHeadOf (TPrim _) = Just (TyHeadOf 8 THPrim)
tyHeadOf (TSolo _) = Nothing
tyHeadOf (TPro _ _ _ _) = Just (TyHeadOf 5 THPro)
tyHeadOf (TApp f _) = rigidHead f >>=? \h -> Just (TyHeadOf 6 (THApp h))
tyHeadOf (TExists _ _ _) = Just (TyHeadOf 7 THExists)
tyHeadOf TMatchability = Just (TyHeadOf 9 THMatchability)
tyHeadOf TMultiplicity = Just (TyHeadOf 11 THMultiplicity)
tyHeadOf TMultOne = Just (TyHeadOf 12 THMultOne)
tyHeadOf TMultMany = Just (TyHeadOf 13 THMultMany)
tyHeadOf (TMultMul _ _) = Just (TyHeadOf 14 THMultMul)
tyHeadOf TSize = Just (TyHeadOf 15 THSize)
tyHeadOf TExtSize = Just (TyHeadOf 16 THExtSize)
tyHeadOf TSize0 = Just (TyHeadOf 17 THSize0)
tyHeadOf (TSizeUp _) = Just (TyHeadOf 18 THSizeUp)
tyHeadOf (TSizeMax _ _) = Nothing
tyHeadOf (TSizeFin _) = Just (TyHeadOf 19 THSizeFin)
tyHeadOf TSizeInfty = Just (TyHeadOf 20 THSizeInfty)
tyHeadOf (TSizeLt SortSize _ _) = Just (TyHeadOf 21 THSizeLtFin)
tyHeadOf (TSizeLt SortExtSize _ _) = Just (TyHeadOf 22 THSizeLtExt)
tyHeadOf (TSizeLe SortSize _ _) = Just (TyHeadOf 23 THSizeLeFin)
tyHeadOf (TSizeLe SortExtSize _ _) = Just (TyHeadOf 24 THSizeLeExt)
tyHeadOf (TSizeSub _ _) = Just (TyHeadOf 25 THSizeSub)
tyHeadOf (TDelayed SortSize _ _) = Just (TyHeadOf 26 THDelayedFin)
tyHeadOf (TDelayed SortExtSize _ _) = Just (TyHeadOf 27 THDelayedExt)
tyHeadOf (TSizeArr _ _) = Just (TyHeadOf 28 THSizeArr)
tyHeadOf (THidden _) = Nothing
tyHeadOf (TFam _ _) = Nothing
tyHeadOf (TVar _) = Nothing
tyHeadOf (TCast _ _) = Nothing
tyHeadOf (TCApp _ _) = Nothing
tyHeadOf (TTm _) = Nothing

-- | Decide that two types have distinct outer heads.
apartDec :: foreach (t1 :: Ty) (t2 :: Ty) -> Maybe (Apart t1 t2)
apartDec (TTm (ELit a)) (TTm (ELit b)) =
    eqPrimTy (litType a) (litType b) >>=? \same ->
        case isTrue (litLT a b) Refl of
            Just lt -> Just (ApartLit same (Left lt))
            Nothing -> isTrue (litLT b a) Refl >>=? \gt -> Just (ApartLit same (Right gt))
apartDec (TTm (EMatch m)) (TTm (EMatch u)) = ApartMatch <$> neqDec (matchFlagTag m) (matchFlagTag u)
apartDec (TArr tm1 (TTm (EMatch m)) _ _ _) (TArr tm2 (TTm (EMatch u)) _ _ _) =
    (ApartArrMode <$> neqDec (termModeTag tm1) (termModeTag tm2))
        <|> (ApartArrMatch <$> neqDec (matchFlagTag m) (matchFlagTag u))
apartDec (TArr tm1 _ _ _ _) (TArr tm2 _ _ _ _) = ApartArrMode <$> neqDec (termModeTag tm1) (termModeTag tm2)
apartDec (TAll tm1 _ _ _) (TAll tm2 _ _ _) = ApartAllMode <$> neqDec (termModeTag tm1) (termModeTag tm2)
apartDec t1@(TPi tm1 _ _ _ _) t2@(TPi tm2 _ _ _ _) =
    (ApartPiMode <$> neqDec (termModeTag tm1) (termModeTag tm2))
        <|> bindMaybeDep2 (tyHeadOf t1) (tyHeadOf t2) (\(TyHeadOf h1 th1) (TyHeadOf h2 th2) -> neqDec h1 h2 >>=? \n -> Just (ApartHead th1 th2 n))
apartDec (TPro _ i _ _) (TPro _ j _ _) = neqDec i j >>=? \n -> Just (ApartPro n)
apartDec (TCon d1) (TCon d2) = neqDec d1 d2 >>=? \n -> Just (ApartCon n)
apartDec t1 t2 =
    bindMaybeDep2 (tyHeadOf t1) (tyHeadOf t2) $ \(TyHeadOf h1 th1) (TyHeadOf h2 th2) ->
        neqDec h1 h2 >>=? \n -> Just (ApartHead th1 th2 n)

-- | Reuse the formation premises for a checked parameter telescope.
parameterContext :: foreach (ps :: List Entry) (ks :: List Kind) -> WfCtx sig ps -> WfKinds sig ps ks -> WfCtx sig (paramCtxAcc ps ks)
parameterContext _ [] wg WfKindsNil = wg
parameterContext ps (k : ks) wg (WfKindsCons wk _ rest) = parameterContext (EType k : ps) ks (ExtendCtx (TypeEntry wk) wg) rest

-- | Check each constructor of a declaration with the parameter kinds @ks@.
wfCons :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (ks :: List Kind) -> WfCtx sig (paramCtx ks) -> foreach (cs :: List Con) -> Maybe (WfCons sig ks cs)
wfCons _ _ _ _ [] = Just WfConsNil
wfCons sig cr ks wps (con : cs) = case con of
    MkCon slots ->
        bindMaybeDep2
            (wfSlots sig cr (paramCtx ks) wps slots)
            (wfCons sig cr ks wps cs)
            (\ws wc -> Just (WfConsCons (WfCon ws) wc))

-- | Check that each declaration of a list is well formed.
wfDecls :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (ds :: List Decl) -> Maybe (WfDecls sig ds)
wfDecls _ _ [] = Just WfDeclsNil
wfDecls sig cr (decl : ds) = case decl of
    MkDecl ks cs ->
        wfKinds sig cr [] EmptyCtx ks >>=? \wks ->
            wfCons sig cr ks (parameterContext [] ks EmptyCtx wks) cs >>=? \wc ->
                wfDecls sig cr ds >>=? \wd -> Just (WfDeclsCons wks wc wd)
    MkCoDecl ks cs ->
        wfKinds sig cr [] EmptyCtx ks >>=? \wks ->
            wfCons sig cr ks (parameterContext [] ks EmptyCtx wks) cs >>=? \wc ->
                wfDecls sig cr ds >>=? \wd -> Just (WfDeclsCoCons wks wc wd)
    MkFamilyDecl ks mode rules ->
        isTrue (consistentRules mode rules) Refl >>=? \disjoint ->
            bindMaybeDep2 (wfKinds sig cr [] EmptyCtx ks) (wfFamilyRules sig cr ks rules) $ \wk wr ->
                wfDecls sig cr ds >>=? \wd -> Just (WfDeclsFamily wk disjoint wr wd)
    MkNewDecl ks rep ->
        genericKind sig cr ks rep >>=? \(Generic wks krep) ->
            bindMaybeDep2 (I.elaborateTy Zero (lenCtx (paramCtx ks)) rep) (wfDecls sig cr ds) $ \sc wd ->
                Just (WfDeclsNew (WfNew wks krep sc) wd)

-- | Check each branch under its own ordinary type telescope.
wfFamilyRules :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (ks :: List Kind) (rules :: List FamilyRule) -> Maybe (WfFamilyRules sig ks rules)
wfFamilyRules _ _ _ [] = Just WfRulesNil
wfFamilyRules sig cr ks (MkFamilyRule binds ps rhs : rs) =
    bindDecMaybe (decEqNat (nextVar Zero ps) (lenCtx (paramCtx binds))) $ \arity ->
        genericKind sig cr binds rhs >>=? \(Generic wb kr) ->
            checkKArgs sig cr (paramCtx binds) (parameterContext [] binds EmptyCtx wb) (patternArgs Zero ps) ks [] >>=? \lhs ->
                I.elaborateTy Zero (lenCtx (paramCtx binds)) rhs >>=? \sc ->
                    wfFamilyRules sig cr ks rs >>=? \rest -> Just (WfRulesCons wb arity lhs kr sc rest)

-- | Reuse the generic kind derivation established before this pass.
genericKind :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (ks :: List Kind) (rhs :: Ty) -> Maybe (Generic sig ks rhs)
genericKind sig cr ks rhs = case cr of
    DuringValidation _ _ facts -> case lookupScheme facts ks rhs of
        Just checked -> Just checked
        Nothing -> infer
    _ -> infer
  where
    infer =
        wfKinds sig cr [] EmptyCtx ks >>=? \wk ->
            checkKindWithContext sig cr (paramCtx ks) (parameterContext [] ks EmptyCtx wk) rhs KType >>=? \hk ->
                Just (Generic wk hk)

-- | Check that a signature is well formed.
wfSig :: foreach (sig :: Sig) -> Maybe (WfSig sig)
wfSig sig = wfSigPlan sig []

-- | Validate an optional list of specialized kinding requests before checking all declarations.
wfSigPlan :: foreach (sig :: Sig) -> List DeclarationRequest -> Maybe (WfSig sig)
wfSigPlan sig requests = case candidates sig of
    pending -> saturate sig (buildSigTable sig) requests pending pending [] >>=? \cr -> wfDecls sig cr sig

-- | A successful round discharges at least one pending generic declaration.
saturate :: foreach (sig :: Sig) -> NatTable (SigEntry sig) -> List DeclarationRequest -> List Candidate -> List Candidate -> List (KnownScheme sig) -> Maybe (CheckRoles sig)
saturate sig tbl requests remaining pending known =
    bootstrap
        sig
        requests
        (\service g wg t k -> checkKindWithContext sig (DuringValidation tbl service known) g wg t k)
        (\service g t -> let context = DuringValidation tbl service known in validatedContext sig context g >>=? \wg -> checkKindWithContext sig context g wg t KType)
        >>=? \service ->
            let cr = DuringValidation tbl service known
             in case pending of
                    [] -> Just cr
                    _ -> case remaining of
                        [] -> Nothing
                        _ : later -> case schemePass sig cr pending known of
                            SchemePass True next facts -> saturate sig tbl requests later next facts
                            SchemePass False _ _ -> Nothing

data SchemePass sig = SchemePass Bool (List Candidate) (List (KnownScheme sig))

schemePass :: foreach (sig :: Sig) -> CheckRoles sig -> List Candidate -> List (KnownScheme sig) -> SchemePass sig
schemePass _ _ [] known = SchemePass False [] known
schemePass sig cr (task@(Candidate ks rhs) : rest) known =
    case genericKind sig cr ks rhs of
        Just (Generic wk hk) -> case schemePass sig cr rest (KnownScheme ks rhs wk hk : known) of
            SchemePass _ next facts -> SchemePass True next facts
        Nothing -> case schemePass sig cr rest known of
            SchemePass progress next facts -> SchemePass progress (task : next) facts

-- | A closed expression with its type, in a well-formed signature.
data Checked (sig :: Sig) (e :: Expr) where
    Checked :: WfSig sig -> foreach (a :: Ty) -> HasType sig [] e a -> Checked sig e

-- | The inferred type and its derivation share the input telescope.
data InferredIn (sig :: Sig) (g :: IC.Context n) (e :: I.Expr (IC.Local n)) where
    InferredIn :: Is (t :: I.Ty (IC.Local n)) -> HasType sig (IC.forgetContext g) (I.forgetE e) (I.forgetTy t) -> InferredIn sig (g :: IC.Context n) e

-- | Synthesize in a finite telescope and retain the result at that scope.
synthIn :: forall {n :: Nat}. foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: IC.Context n) (e :: I.Expr (IC.Local n)) -> Maybe (InferredIn sig g e)
synthIn sig roles g e =
    let cr = prepareRoles sig roles
     in validatedContext sig cr (IC.forgetContext g) >>=? \wg -> synthInContext sig cr g wg e

-- | Check a finite expression using the validated prefix of its binding telescope.
synthInContext :: forall {n :: Nat}. foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: IC.Context n) -> WfCtx sig (IC.forgetContext g) -> foreach (e :: I.Expr (IC.Local n)) -> Maybe (InferredIn sig g e)
synthInContext sig cr g wg e = case IC.contextLength g of
    Refl -> case synthFinite sig cr (IC.forgetContext g) wg e of
        Just (Synth a d) -> case I.elaborateTy (lenCtx (IC.forgetContext g)) (lenCtx (IC.forgetContext g)) a of
            Just (I.ImageTy (Is t) Refl) -> Just (InferredIn (Is t) d)
            Nothing -> Nothing
        Nothing -> Nothing

-- | Validate one runtime declaration type against the checked outer telescope.
checkRuntimeTypeIn :: forall {n :: Nat}. foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: IC.Context n) -> WfCtx sig (IC.forgetContext g) -> foreach (t :: I.Ty (IC.Local n)) -> Maybe (RuntimeType sig (IC.forgetContext g) (I.forgetTy t))
checkRuntimeTypeIn sig cr g wg t = case IC.contextLength g of
    Refl -> checkRuntimeType sig cr (IC.forgetContext g) wg t

-- | Validate one term declaration against the already checked outer telescope.
extendTermContext :: forall {n :: Nat}. foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: IC.Context n) -> WfCtx sig (IC.forgetContext g) -> foreach (t :: I.Ty (IC.Local n)) -> Maybe (WfCtx sig (IC.forgetContext (IC.Extend (IC.TermVar t) g)))
extendTermContext sig cr g wg t = checkRuntimeTypeIn sig cr g wg t >>=? \r -> Just (ExtendCtx (TermEntry r) wg)

-- | Check a finite expression against an expected type in the same telescope.
checkIn :: forall {n :: Nat}. foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: IC.Context n) (e :: I.Expr (IC.Local n)) (a :: I.Ty (IC.Local n)) -> Maybe (HasType sig (IC.forgetContext g) (I.forgetE e) (I.forgetTy a))
checkIn sig roles g e a =
    let cr = prepareRoles sig roles
     in case IC.contextLength g of
            Refl -> case validatedContext sig cr (IC.forgetContext g) >>=? (\scope -> synthFinite sig cr (IC.forgetContext g) scope e) of
                Just (Synth actual d) -> case eqTy actual (I.forgetTy a) of
                    Just Refl -> Just d
                    Nothing -> Nothing
                Nothing -> Nothing

-- | Check a signature and a closed expression.
checkClosed :: foreach (sig :: Sig) (e :: Expr) -> Maybe (Checked sig e)
checkClosed sig e =
    wfSig sig >>=? \ws -> case I.elaborateE Zero Zero e of
        Just (I.ImageE (Is term) Refl) -> case synthIn sig (checkedRolesOf sig ws) IC.Empty term of
            Just (InferredIn (Is a) d) -> Just (Checked ws (I.forgetTy a) d)
            Nothing -> Nothing
        Nothing -> Nothing

-- | A directed sub-multiplicity coercion with its two types.
data SubMultSynth (sig :: Sig) (g :: List Entry) (sc :: SubMultCo) where
    SubMultSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> SubMultHas sig g sc t1 t2 -> SubMultSynth sig g sc

-- | Synthesize the endpoints of a directed sub-multiplicity coercion.
subMultSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (sc :: SubMultCo) ->
    Maybe (SubMultSynth sig g sc)
subMultSynth sig roles g sc = let cr = prepareRoles sig roles in validatedContext sig cr g >>=? \wg -> subMultSynthWithContext sig cr g wg sc

subMultSynthWithContext ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (sc :: SubMultCo) ->
    Maybe (SubMultSynth sig g sc)
subMultSynthWithContext sig cr g wg sc =
    I.elaborateSubMultCo (lenCtx g) (lenCtx g) sc >>=? \(I.ImageSubMultCo (Is scoped) Refl) ->
        subMultSynthFinite sig cr g wg scoped

-- | Recover the runtime sort of one endpoint of a checked sub-multiplicity coercion.
subMultEndRuntime ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (sc :: I.SubMultCo (LocalScope g)) (t :: Ty) ->
    SubMultHas sig g (I.forgetSubMultCo sc) a b ->
    End a b t ->
    Maybe (RuntimeType sig g t)
subMultEndRuntime sig cr g wg (I.SMCoRefl raw) _ SMRefl side = case sameEndpoint side of
    Refl -> checkRuntimeType sig cr g wg raw
subMultEndRuntime _ _ _ _ (I.SMCoOne _ _ _ _ _) _ (SMOne km _ ka (LiftedResult kb)) LeftEnd = Just (LiftedResult (KArr km KMultOne ka kb))
subMultEndRuntime _ _ _ _ (I.SMCoOne _ _ _ _ _) _ (SMOne km _ ka (SoloResult kf)) LeftEnd = Just (LiftedResult (KArrSolo km KMultOne ka kf))
subMultEndRuntime _ _ _ _ (I.SMCoOne _ _ _ _ _) _ (SMOne km _ ka PrimitiveResult) LeftEnd = Just (LiftedResult (KArrPrim km KMultOne ka))
subMultEndRuntime _ _ _ _ (I.SMCoOne _ _ _ _ _) _ (SMOne km kw ka (LiftedResult kb)) RightEnd = Just (LiftedResult (KArr km kw ka kb))
subMultEndRuntime _ _ _ _ (I.SMCoOne _ _ _ _ _) _ (SMOne km kw ka (SoloResult kf)) RightEnd = Just (LiftedResult (KArrSolo km kw ka kf))
subMultEndRuntime _ _ _ _ (I.SMCoOne _ _ _ _ _) _ (SMOne km kw ka PrimitiveResult) RightEnd = Just (LiftedResult (KArrPrim km kw ka))
subMultEndRuntime _ _ _ _ (I.SMCoArr _ _ _ _ _) _ (SMArr km kmp ka1 _ (LiftedResult kb1) _ _ _) LeftEnd = Just (LiftedResult (KArr km kmp ka1 kb1))
subMultEndRuntime _ _ _ _ (I.SMCoArr _ _ _ _ _) _ (SMArr km kmp ka1 _ (SoloResult kf) _ _ _) LeftEnd = Just (LiftedResult (KArrSolo km kmp ka1 kf))
subMultEndRuntime _ _ _ _ (I.SMCoArr _ _ _ _ _) _ (SMArr km kmp ka1 _ PrimitiveResult _ _ _) LeftEnd = Just (LiftedResult (KArrPrim km kmp ka1))
subMultEndRuntime _ _ _ _ (I.SMCoArr _ _ _ _ _) _ (SMArr km kmp _ ka2 _ (LiftedResult kb2) _ _) RightEnd = Just (LiftedResult (KArr km kmp ka2 kb2))
subMultEndRuntime _ _ _ _ (I.SMCoArr _ _ _ _ _) _ (SMArr km kmp _ ka2 _ (SoloResult kf) _ _) RightEnd = Just (LiftedResult (KArrSolo km kmp ka2 kf))
subMultEndRuntime _ _ _ _ (I.SMCoArr _ _ _ _ _) _ (SMArr km kmp _ ka2 _ PrimitiveResult _ _) RightEnd = Just (LiftedResult (KArrPrim km kmp ka2))
subMultEndRuntime _ _ _ _ (I.SMCoAll _ _ _ _) _ (SMAll km wk kb1 _ _) LeftEnd = Just (LiftedResult (KAll km wk kb1))
subMultEndRuntime _ _ _ _ (I.SMCoAll _ _ _ _) _ (SMAll km wk _ kb2 _) RightEnd = Just (LiftedResult (KAll km wk kb2))
subMultEndRuntime _ _ _ _ (I.SMCoPi _ _ _ _ _) _ (SMPi c1 _ kmp ka kb1 _ _) LeftEnd = Just (LiftedResult (KPi c1 kmp ka kb1))
subMultEndRuntime _ _ _ _ (I.SMCoPi _ _ _ _ _) _ (SMPi _ c2 kmp ka _ kb2 _) RightEnd = Just (LiftedResult (KPi c2 kmp ka kb2))
subMultEndRuntime sig cr g wg (I.SMCoTrans c1 _) t (SMTrans d1 _) LeftEnd = subMultEndRuntime sig cr g wg c1 t d1 LeftEnd
subMultEndRuntime sig cr g wg (I.SMCoTrans _ c2) t (SMTrans _ d2) RightEnd = subMultEndRuntime sig cr g wg c2 t d2 RightEnd

-- | Check scope-indexed directed sub-multiplicity coercion syntax.
subMultSynthFinite ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (sc :: I.SubMultCo (LocalScope g)) ->
    Maybe (SubMultSynth sig g (I.forgetSubMultCo sc))
subMultSynthFinite _ _ _ _ (I.SMCoRefl t) = Just (SubMultSynth (I.forgetTy t) (I.forgetTy t) SMRefl)
subMultSynthFinite sig cr g wg (I.SMCoOne tm mf w a b) =
    checkFiniteKind sig cr g wg mf (KTy TMatchability) >>=? \km ->
        checkFiniteKind sig cr g wg w (KTy TMultiplicity) >>=? \kw ->
            checkFiniteKind sig cr g wg a KType >>=? \ka ->
                checkRuntimeType sig cr g wg b >>=? \rb ->
                    Just (SubMultSynth (TArr tm (I.forgetTy mf) TMultOne (I.forgetTy a) (I.forgetTy b)) (TArr tm (I.forgetTy mf) (I.forgetTy w) (I.forgetTy a) (I.forgetTy b)) (SMOne km kw ka rb))
subMultSynthFinite sig cr g wg (I.SMCoArr tm mf mp sc1 sc2) =
    checkFiniteKind sig cr g wg mf (KTy TMatchability) >>=? \km ->
        checkFiniteKind sig cr g wg mp (KTy TMultiplicity) >>=? \kmp ->
            subMultSynthFinite sig cr g wg sc1 >>=? \(SubMultSynth a2 a1 d1) ->
                subMultEndRuntime sig cr g wg sc1 a1 d1 RightEnd >>=? \case
                    LiftedResult ka1 ->
                        subMultEndRuntime sig cr g wg sc1 a2 d1 LeftEnd >>=? \case
                            LiftedResult ka2 ->
                                subMultSynthFinite sig cr g wg sc2 >>=? \(SubMultSynth b1 b2 d2) ->
                                    subMultEndRuntime sig cr g wg sc2 b1 d2 LeftEnd >>=? \rb1 ->
                                        subMultEndRuntime sig cr g wg sc2 b2 d2 RightEnd >>=? \rb2 ->
                                            Just (SubMultSynth (TArr tm (I.forgetTy mf) (I.forgetTy mp) a1 b1) (TArr tm (I.forgetTy mf) (I.forgetTy mp) a2 b2) (SMArr km kmp ka1 ka2 rb1 rb2 d1 d2))
                            SoloResult _ -> Nothing
                            PrimitiveResult -> Nothing
                    SoloResult _ -> Nothing
                    PrimitiveResult -> Nothing
subMultSynthFinite sig cr g wg (I.SMCoAll tm mf k scb) =
    checkFiniteKind sig cr g wg mf (KTy TMatchability) >>=? \km ->
        wfFiniteKind sig cr g wg k >>=? \wk ->
            let g' = EType (I.forgetK k) : g
                wg' = ExtendCtx (TypeEntry wk) wg
             in subMultSynthFinite sig cr g' wg' scb >>=? \(SubMultSynth b1 b2 db) ->
                    subMultEndRuntime sig cr g' wg' scb b1 db LeftEnd >>=? \case
                        LiftedResult kb1 ->
                            subMultEndRuntime sig cr g' wg' scb b2 db RightEnd >>=? \case
                                LiftedResult kb2 ->
                                    Just (SubMultSynth (TAll tm (I.forgetTy mf) (I.forgetK k) b1) (TAll tm (I.forgetTy mf) (I.forgetK k) b2) (SMAll km wk kb1 kb2 db))
                                SoloResult _ -> Nothing
                                PrimitiveResult -> Nothing
                        SoloResult _ -> Nothing
                        PrimitiveResult -> Nothing
subMultSynthFinite sig cr g wg (I.SMCoPi tm vis mp a scb) =
    checkFiniteKind sig cr g wg mp (KTy TMultiplicity) >>=? \kmp ->
        checkFiniteKind sig cr g wg a KType >>=? \ka ->
            let g' = ERet (I.forgetTy a) : g
                wg' = ExtendCtx (RetEntry (LiftedResult ka)) wg
             in subMultSynthFinite sig cr g' wg' scb >>=? \(SubMultSynth b1 b2 db) ->
                    canonicalRetained tm vis (I.forgetTy mp) (I.forgetTy a) b1 >>=? \c1 ->
                        canonicalRetained tm vis (I.forgetTy mp) (I.forgetTy a) b2 >>=? \c2 ->
                            subMultEndRuntime sig cr g' wg' scb b1 db LeftEnd >>=? \case
                                LiftedResult kb1 ->
                                    subMultEndRuntime sig cr g' wg' scb b2 db RightEnd >>=? \case
                                        LiftedResult kb2 ->
                                            Just (SubMultSynth (TPi tm vis (I.forgetTy mp) (I.forgetTy a) b1) (TPi tm vis (I.forgetTy mp) (I.forgetTy a) b2) (SMPi c1 c2 kmp ka kb1 kb2 db))
                                        SoloResult _ -> Nothing
                                        PrimitiveResult -> Nothing
                                SoloResult _ -> Nothing
                                PrimitiveResult -> Nothing
subMultSynthFinite sig cr g wg (I.SMCoTrans sc1 sc2) =
    bindMaybeDep2
        (subMultSynthFinite sig cr g wg sc1)
        (subMultSynthFinite sig cr g wg sc2)
        (\(SubMultSynth t1 t2 d1) (SubMultSynth u1 u2 d2) -> eqTy t2 u1 >>=? \Refl -> Just (SubMultSynth t1 u2 (SMTrans d1 d2)))

-- | A representational coercion with its two types.
data RCoSynth (sig :: Sig) (g :: List Entry) (rco :: RCo) where
    RCoSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> RCoHas sig g rco t1 t2 -> RCoSynth sig g rco

-- | Synthesize the two types of a representational coercion.
rcoSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (rco :: RCo) ->
    Maybe (RCoSynth sig g rco)
rcoSynth sig roles g rco = let cr = prepareRoles sig roles in validatedContext sig cr g >>=? \wg -> rcoSynthWithContext sig cr g wg rco

rcoSynthWithContext ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (rco :: RCo) ->
    Maybe (RCoSynth sig g rco)
rcoSynthWithContext sig cr g wg rco =
    I.elaborateRCo (lenCtx g) (lenCtx g) rco >>=? \(I.ImageRCo (Is scoped) Refl) ->
        rcoSynthFinite sig cr g wg scoped

-- | Check scope-indexed representational coercion syntax.
rcoSynthFinite :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (rco :: I.RCo (LocalScope g)) -> Maybe (RCoSynth sig g (I.forgetRCo rco))
rcoSynthFinite _ _ g wg (I.RCoVar x) =
    case lookupFinite g x of
        FoundEntry (ECoerR t1 t2) l -> Just (RCoSynth t1 t2 (RCVar l))
        _ -> Nothing
rcoSynthFinite _ _ _ _ (I.RCoReplay _ _ _ _) = Nothing
rcoSynthFinite _ _ _ _ (I.RCoPackPush _ _ _ _) = Nothing
rcoSynthFinite sig cr g wg (I.RCoRefl t) = synthFiniteKind sig cr g wg t >>=? \(SynthKind _ h) -> Just (RCoSynth (I.forgetTy t) (I.forgetTy t) (RCRefl h))
rcoSynthFinite sig cr g wg (I.RCoSym rco) = rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth t1 t2 d) -> Just (RCoSynth t2 t1 (RCSym d))
rcoSynthFinite sig cr g wg (I.RCoTrans r1 r2) =
    bindMaybeDep2
        (rcoSynthFinite sig cr g wg r1)
        (rcoSynthFinite sig cr g wg r2)
        (\(RCoSynth t1 t2 d1) (RCoSynth u1 u2 d2) -> eqTy t2 u1 >>=? \Refl -> Just (RCoSynth t1 u2 (RCTrans d1 d2)))
rcoSynthFinite sig cr g wg (I.RCoSub co) = coSynthFinite sig cr g wg co >>=? \(CoSynth t1 t2 d) -> Just (RCoSynth t1 t2 (RCSub d))
rcoSynthFinite sig cr g wg (I.RCoNew d ts) =
    lookupDecl sig cr d >>=? \(Found decl ld) ->
        case decl of
            MkNewDecl ks rep ->
                checkFiniteKArgs (checksForTypes sig cr g wg ts) ks [] >>=? \kargs ->
                    case IP.reverseArguments ts of
                        I.ImageTys (Is env) Refl -> case IP.instantiateTy Zero IP.Root env rep of
                            I.ImageTy (Is t) Refl -> Just (RCoSynth (tConApp d (I.forgetTys ts)) (I.forgetTy t) (RCNew ld kargs))
            MkDecl _ _ -> Nothing
            MkCoDecl _ _ -> Nothing
            MkFamilyDecl _ _ _ -> Nothing
rcoSynthFinite sig cr g wg (I.RCoArr tm mf cpi r1 r2) =
    checkFiniteKind sig cr g wg mf (KTy TMatchability) >>=? \km ->
        coSynthFinite sig cr g wg cpi >>=? \(CoSynth mp1 mp2 dp) ->
            bindMaybeDep2
                (rcoSynthFinite sig cr g wg r1)
                (rcoSynthFinite sig cr g wg r2)
                (\(RCoSynth a1 a2 d1) (RCoSynth b1 b2 d2) -> Just (RCoSynth (TArr tm (I.forgetTy mf) mp1 a1 b1) (TArr tm (I.forgetTy mf) mp2 a2 b2) (RCArr km dp d1 d2)))
rcoSynthFinite sig cr g wg (I.RCoAll tm mf k r) =
    checkFiniteKind sig cr g wg mf (KTy TMatchability) >>=? \km ->
        wfFiniteKind sig cr g wg k >>=? \wk ->
            rcoSynthFinite sig cr (EType (I.forgetK k) : g) (ExtendCtx (TypeEntry wk) wg) r >>=? \(RCoSynth b1 b2 d) -> Just (RCoSynth (TAll tm (I.forgetTy mf) (I.forgetK k) b1) (TAll tm (I.forgetTy mf) (I.forgetK k) b2) (RCAll km wk d))
rcoSynthFinite sig cr g wg (I.RCoAllD tm cm kco rb) =
    coSynthFinite sig cr g wg cm >>=? \(CoSynth mf1 mf2 dm) ->
        nominalAt sig cr g wg cm mf1 (KTy TMatchability) dm LeftEnd >>=? \km1 ->
            nominalAt sig cr g wg cm mf2 (KTy TMatchability) dm RightEnd >>=? \km2 ->
                kcoSynthFinite sig cr g wg kco >>=? \(KCoSynth k1 k2 dk) ->
                    sameKindTagDec k1 k2 >>=? \skt ->
                        kcoWfKind sig cr g wg kco k1 dk LeftEnd >>=? \wk1 ->
                            kcoWfKind sig cr g wg kco k2 dk RightEnd >>=? \wk2 ->
                                let g' = EType k1 : g
                                    wg' = ExtendCtx (TypeEntry wk1) wg
                                 in rcoSynthFinite sig cr g' wg' rb >>=? \(RCoSynth b1 b2 db) ->
                                        representationalAt sig cr g' wg' rb b1 KType db LeftEnd >>=? \kb1 ->
                                            representationalAt sig cr g' wg' rb b2 KType db RightEnd >>=? \kb2 ->
                                                Just (RCoSynth (TAll tm mf1 k1 b1) (TAll tm mf2 k2 (adjustAllBody k1 (I.forgetKCo kco) b2)) (RCAllD skt dm km1 km2 dk wk1 wk2 kb1 kb2 db))
rcoSynthFinite sig cr g wg (I.RCoExists flag scoped) =
    rcoSynthFinite sig cr g wg scoped >>=? \(RCoSynth t1 t2 d) -> rcoExistsSynth sig cr g wg flag scoped t1 t2 d
rcoSynthFinite sig cr g wg (I.RCoPi tm vl vr mp a co) =
    sameDictionary vl vr >>=? \origin ->
        checkFiniteKind sig cr g wg mp (KTy TMultiplicity) >>=? \kmp ->
            checkFiniteKind sig cr g wg a KType >>=? \ka ->
                rcoSynthFinite sig cr (ERet (I.forgetTy a) : g) (ExtendCtx (RetEntry (LiftedResult ka)) wg) co >>=? \(RCoSynth b1 b2 d) ->
                    representationalAt sig cr (ERet (I.forgetTy a) : g) (ExtendCtx (RetEntry (LiftedResult ka)) wg) co b1 KType d LeftEnd >>=? \kb1 ->
                        representationalAt sig cr (ERet (I.forgetTy a) : g) (ExtendCtx (RetEntry (LiftedResult ka)) wg) co b2 KType d RightEnd >>=? \kb2 ->
                            Just (RCoSynth (mkRetFun tm vl (I.forgetTy mp) (I.forgetTy a) b1) (mkRetFun tm vr (I.forgetTy mp) (I.forgetTy a) b2) (RCPi origin kmp ka kb1 kb2 d))
rcoSynthFinite sig cr g wg (I.RCoPiD tm vl vr cpi c1 c2) =
    sameDictionary vl vr >>=? \origin ->
        coSynthFinite sig cr g wg cpi >>=? \(CoSynth mp1 mp2 dp) ->
            nominalAt sig cr g wg cpi mp1 (KTy TMultiplicity) dp LeftEnd >>=? \kmp1 ->
                nominalAt sig cr g wg cpi mp2 (KTy TMultiplicity) dp RightEnd >>=? \kmp2 ->
                    coSynthFinite sig cr g wg c1 >>=? \(CoSynth a1 a2 d1) ->
                        nominalAt sig cr g wg c1 a1 KType d1 LeftEnd >>=? \ka1 ->
                            nominalAt sig cr g wg c1 a2 KType d1 RightEnd >>=? \ka2 ->
                                rcoSynthFinite sig cr (ERet a1 : g) (ExtendCtx (RetEntry (LiftedResult ka1)) wg) c2 >>=? \(RCoSynth b1 b2 d2) ->
                                    representationalAt sig cr (ERet a1 : g) (ExtendCtx (RetEntry (LiftedResult ka1)) wg) c2 b1 KType d2 LeftEnd >>=? \kb1 ->
                                        representationalAt sig cr (ERet a1 : g) (ExtendCtx (RetEntry (LiftedResult ka1)) wg) c2 b2 KType d2 RightEnd >>=? \kb2 ->
                                            Just (RCoSynth (mkRetFun tm vl mp1 a1 b1) (mkRetFun tm vr mp2 a2 (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero (I.forgetCo c1)))))) (RCPiD origin dp kmp1 kmp2 d1 ka1 ka2 kb1 kb2 d2))
rcoSynthFinite sig cr g wg (I.RCoCon d rargs) =
    withRoleTable
        cr
        ( \rt rsig mRtbl ->
            (case mRtbl of Just rtbl -> lookupNT rtbl d; Nothing -> lookupAt rt d) >>=? \(Found rs lrs) ->
                rcoArgsSynth sig cr g wg rargs rs >>=? \(RCoArgsSynth ts1 ts2 args) ->
                    constructorKind sig cr d >>=? \kf ->
                        representationArguments sig cr g wg rargs args (TCon d) kf LeftEnd >>=? \(SynthKind _ h1) ->
                            representationArguments sig cr g wg rargs args (TCon d) kf RightEnd >>=? \(SynthKind _ h2) ->
                                Just (RCoSynth (tConApp d ts1) (tConApp d ts2) (RCCon rsig lrs args h1 h2))
        )
rcoSynthFinite sig cr g wg (I.RCoApp rco co) =
    bindMaybeDep2 (rcoSynthFinite sig cr g wg rco) (coSynthFinite sig cr g wg co) $ \(RCoSynth f1 f2 d1) (CoSynth a1 a2 d2) ->
        bindMaybeDep2 (applicationKind a1 (representationalKind sig cr g wg rco f1 d1 LeftEnd) (\dom -> nominalAt sig cr g wg co a1 dom d2 LeftEnd)) (applicationKind a2 (representationalKind sig cr g wg rco f2 d1 RightEnd) (\dom -> nominalAt sig cr g wg co a2 dom d2 RightEnd)) $ \(SynthKind k1 hk1) (SynthKind k2 hk2) ->
            eqKind k1 k2 >>=? \Refl ->
                Just (RCoSynth (TApp f1 a1) (TApp f2 a2) (RCApp d1 d2 hk1 hk2))
rcoSynthFinite sig cr g wg (I.RCoFunDom r) =
    rcoSynthFinite sig cr g wg r >>=? \(RCoSynth t1 t2 d) ->
        someFun t1 >>=? \(SomeFun _ _ a1 _ v1) ->
            someFun t2 >>=? \(SomeFun _ _ a2 _ v2) ->
                Just (RCoSynth a1 a2 (RCFunDom v1 v2 d))
rcoSynthFinite sig cr g wg (I.RCoFunInst r e) =
    rcoSynthFinite sig cr g wg r >>=? \(RCoSynth t1 t2 d) ->
        someFun t1 >>=? \(SomeFun _ _ _ b1 v1) ->
            someFun t2 >>=? \(SomeFun _ _ a2 b2 v2) ->
                checkFinite sig cr g wg e a2 >>=? \de ->
                    Just (RCoSynth (instTm b1 (ECastR (I.forgetE e) (RCoSym (RCoFunDom (I.forgetRCo r))))) (instTm b2 (I.forgetE e)) (RCFunInst v1 v2 d de))
rcoSynthFinite sig cr g wg (I.RCoRCoArrL rco) = rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth t1 t2 drco) -> rcoArrLSynth t1 t2 drco
rcoSynthFinite sig cr g wg (I.RCoRCoArrR rco) = rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth t1 t2 drco) -> rcoArrRSynth t1 t2 drco
rcoSynthFinite sig cr g wg (I.RCoDom rco) = rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth t1 t2 d) -> rcoDomSynth t1 t2 d
rcoSynthFinite sig cr g wg (I.RCoSoloField rco) =
    rcoSynthFinite sig cr g wg rco >>=? \case
        RCoSynth ta@(TSolo a) tb@(TSolo b) d ->
            bindMaybeDep2
                (representationalAt sig cr g wg rco ta (KUnboxed LiftedSoloRep) d LeftEnd)
                (representationalAt sig cr g wg rco tb (KUnboxed LiftedSoloRep) d RightEnd)
                $ \(KSolo ka) (KSolo kb) -> Just (RCoSynth a b (RCSoloField ka kb d))
        _ -> Nothing
rcoSynthFinite sig cr g wg (I.RCoCod rco) = rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth t1 t2 d) -> rcoCodSynth t1 t2 d
rcoSynthFinite sig cr g wg (I.RCoInst rco t) = rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth t1 t2 d) -> rcoInstSynth (I.forgetTy t) t1 t2 d (\k -> checkFiniteKind sig cr g wg t k)
rcoSynthFinite sig cr g wg (I.RCoInstK rco t) = rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth t1 t2 d) -> rcoInstKSynth (I.forgetRCo rco) (I.forgetTy t) t1 t2 d (\k -> checkFiniteKind sig cr g wg t k)
rcoSynthFinite sig cr g wg (I.RCoInstArr rco t) = rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth t1 t2 d) -> rcoInstArrSynth sig cr g wg (I.forgetRCo rco) t t1 t2 d
rcoSynthFinite sig cr g wg (I.RCoPiDom rco) = rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth t1 t2 d) -> rcoPiDomSynth t1 t2 d
rcoSynthFinite sig cr g wg (I.RCoInstR rco e) = rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth t1 t2 d) -> rcoInstRSynth (I.forgetRCo rco) (I.forgetE e) t1 t2 d (\a -> checkFinite sig cr g wg e a)
rcoSynthFinite sig cr g wg (I.RCoCoInst rco co) = rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth t1 t2 d) -> rcoCoInstSynth (I.forgetRCo rco) (I.forgetCo co) t1 t2 d (coSynthFinite sig cr g wg co)
rcoSynthFinite sig cr g wg (I.RCoRCoInst rco co) = rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth t1 t2 d) -> rcoRCoInstSynth (I.forgetRCo rco) (I.forgetRCo co) t1 t2 d (rcoSynthFinite sig cr g wg co)
rcoSynthFinite sig cr g wg (I.RCoField j k xs kos es rco) =
    rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth t1 t2 d) -> rcoFieldSynth sig cr j k (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es) (I.forgetRCo rco) t1 t2 d (\ss env -> checkFiniteSlots sig cr g wg ss xs kos es env)
rcoSynthFinite sig cr g wg (I.RCoSizeArr c1 r2) =
    bindMaybeDep2 (coSynthFinite sig cr g wg c1) (rcoSynthFinite sig cr g wg r2) $ \(CoSynth p1 p2 d1) (RCoSynth b1 b2 d2) ->
        Just (RCoSynth (TSizeArr p1 b1) (TSizeArr p2 b2) (RCSizeArr d1 d2))
rcoSynthFinite sig cr g wg (I.RCoSizeArrCod rco) =
    rcoSynthFinite sig cr g wg rco >>=? \case
        RCoSynth (TSizeArr _ b1) (TSizeArr _ b2) d -> Just (RCoSynth b1 b2 (RCSizeArrCod d))
        _ -> Nothing

-- | The two type lists of the role-tagged arguments of 'RCoCon'.
data RCoArgsSynth (sig :: Sig) (g :: List Entry) (rargs :: List RArg) (rs :: List Role) where
    RCoArgsSynth ::
        foreach (ts1 :: List Ty) (ts2 :: List Ty) ->
        RCoArgs sig g rargs rs ts1 ts2 ->
        RCoArgsSynth sig g rargs rs

-- | Synthesize the argument coercions of 'RCoCon' against declared roles.
rcoArgsSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (rargs :: List (I.RArg (LocalScope g))) (rs :: List Role) ->
    Maybe (RCoArgsSynth sig g (I.forgetRArgs rargs) rs)
rcoArgsSynth _ _ _ _ [] _ = Just (RCoArgsSynth [] [] RCoArgsNil)
rcoArgsSynth sig cr g wg (arg : rargs) roles = case arg of
    I.RANom co -> case roles of
        RNom : rs ->
            bindMaybeDep2
                (coSynthFinite sig cr g wg co)
                (rcoArgsSynth sig cr g wg rargs rs)
                (\(CoSynth t1 t2 c) (RCoArgsSynth ts1 ts2 rest) -> Just (RCoArgsSynth (t1 : ts1) (t2 : ts2) (RCoArgsNom c rest)))
        _ -> Nothing
    I.RARep rco -> case roles of
        RRep : rs ->
            bindMaybeDep2
                (rcoSynthFinite sig cr g wg rco)
                (rcoArgsSynth sig cr g wg rargs rs)
                (\(RCoSynth t1 t2 r) (RCoArgsSynth ts1 ts2 rest) -> Just (RCoArgsSynth (t1 : ts1) (t2 : ts2) (RCoArgsRep r rest)))
        _ -> Nothing
    I.RAPhant t1 t2 -> case roles of
        RPhant : rs ->
            rcoArgsSynth sig cr g wg rargs rs >>=? \(RCoArgsSynth ts1 ts2 rest) ->
                Just (RCoArgsSynth (I.forgetTy t1 : ts1) (I.forgetTy t2 : ts2) (RCoArgsPhant rest))
        _ -> Nothing
    I.RASizeOrd _ -> Nothing
    I.RASizeSub _ -> Nothing

-- | Domain decomposition of an arrow representational coercion.
rcoDomSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> RCoHas sig g rco t1 t2 -> Maybe (RCoSynth sig g (RCoDom rco))
rcoDomSynth (TArr _ _ _ a1 _) (TArr _ _ _ a2 _) d = Just (RCoSynth a1 a2 (RCDom d))
rcoDomSynth _ _ _ = Nothing

-- | Codomain decomposition of an arrow representational coercion.
rcoCodSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> RCoHas sig g rco t1 t2 -> Maybe (RCoSynth sig g (RCoCod rco))
rcoCodSynth (TArr _ _ _ _ b1) (TArr _ _ _ _ b2) d = Just (RCoSynth b1 b2 (RCCod d))
rcoCodSynth _ _ _ = Nothing

-- | Lift a representational equality between well-kinded universal types.
rcoExistsSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (flag :: ExistsFlag) (scoped :: I.RCo (LocalScope g)) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g (I.forgetRCo scoped) t1 t2 ->
    Maybe (RCoSynth sig g (RCoExists flag (I.forgetRCo scoped)))
rcoExistsSynth sig cr g wg flag scoped (TAll ModeP (TTm (EMatch Unmatchable)) k1 b1) (TAll ModeP (TTm (EMatch Unmatchable)) k2 b2) d =
    bindMaybeDep2
        (representationalAt sig cr g wg scoped (TAll ModeP (TTm (EMatch Unmatchable)) k1 b1) KType d LeftEnd)
        (representationalAt sig cr g wg scoped (TAll ModeP (TTm (EMatch Unmatchable)) k2 b2) KType d RightEnd)
        (\h1 h2 -> Just (RCoSynth (TExists flag k1 b1) (TExists flag k2 b2) (RCExists d h1 h2)))
rcoExistsSynth _ _ _ _ _ _ _ _ _ = Nothing

-- | Instantiation of a universal representational coercion.
rcoInstSynth ::
    foreach (t :: Ty) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 -> (foreach (k :: Kind) -> Maybe (HasKind sig g t k)) -> Maybe (RCoSynth sig g (RCoInst rco t))
rcoInstSynth t (TAll _ _ k1 b1) (TAll _ _ k2 b2) d atKind =
    eqKind k1 k2 >>=? \Refl ->
        atKind k1 >>=? \kt ->
            Just (RCoSynth (instTy b1 t) (instTy b2 t) (RCInst d kt))
rcoInstSynth _ _ _ _ _ = Nothing

-- | Term-kinded instantiation of a universal representational coercion.
rcoInstKSynth ::
    foreach (rco :: RCo) (t :: Ty) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 -> (foreach (k :: Kind) -> Maybe (HasKind sig g t k)) -> Maybe (RCoSynth sig g (RCoInstK rco t))
rcoInstKSynth rco t (TAll _ _ (KTy _) b1) (TAll _ _ (KTy a2) b2) d atKind =
    atKind (KTy a2) >>=? \kt ->
        Just (RCoSynth (instTy b1 (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom rco)))))) (instTy b2 t) (RCInstK d kt))
rcoInstKSynth _ _ _ _ _ _ = Nothing

-- | Higher-kinded instantiation of a universal representational coercion.
rcoInstArrSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (rco :: RCo) (t :: I.Ty (LocalScope g)) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (RCoSynth sig g (RCoInstArr rco (I.forgetTy t)))
rcoInstArrSynth sig cr g wg rco scoped (TAll _ _ (KFun m1 _ _) b1) (TAll _ _ (KFun m2 k2a k2b) b2) d =
    checkFiniteKind sig cr g wg scoped (KFun m2 k2a k2b) >>=? \kt ->
        Just (RCoSynth (instTy b1 (TCast (I.forgetTy scoped) (KCoSym (KCoAllDom rco)))) (instTy b2 (I.forgetTy scoped)) (RCInstArr SHKFun d kt))
rcoInstArrSynth sig cr g wg rco scoped (TAll _ _ (KCoFun _ _ _) b1) (TAll _ _ (KCoFun t2 s2 k2) b2) d =
    checkFiniteKind sig cr g wg scoped (KCoFun t2 s2 k2) >>=? \kt ->
        Just (RCoSynth (instTy b1 (TCast (I.forgetTy scoped) (KCoSym (KCoAllDom rco)))) (instTy b2 (I.forgetTy scoped)) (RCInstArr SHKCoFun d kt))
rcoInstArrSynth _ _ _ _ _ _ _ _ _ = Nothing

-- | Domain decomposition of a dependent function representational coercion.
rcoPiDomSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> RCoHas sig g rco t1 t2 -> Maybe (RCoSynth sig g (RCoPiDom rco))
rcoPiDomSynth (TPi _ _ _ a1 _) (TPi _ _ _ a2 _) d = Just (RCoSynth a1 a2 (RCPiDom d))
rcoPiDomSynth _ _ _ = Nothing

-- | Instantiation of a dependent function representational coercion.
rcoInstRSynth ::
    foreach (rco :: RCo) (e :: Expr) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 -> (foreach (a :: Ty) -> Maybe (HasType sig g e a)) -> Maybe (RCoSynth sig g (RCoInstR rco e))
rcoInstRSynth rco e (TPi _ _ _ _ b1) (TPi _ _ _ a2 b2) d atType =
    atType a2 >>=? \de ->
        Just (RCoSynth (instTm b1 (ECastR e (RCoSym (RCoPiDom rco)))) (instTm b2 e) (RCInstR d de))
rcoInstRSynth _ _ _ _ _ _ = Nothing

-- | Instantiation of a coercion-arrow representational coercion.
rcoCoInstSynth ::
    foreach (rco :: RCo) (co :: Co) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 -> Maybe (CoSynth sig g co) -> Maybe (RCoSynth sig g (RCoCoInst rco co))
rcoCoInstSynth rco co (TCoArr _ _ b1) (TCoArr u1 u2 b2) d child =
    child >>=? \(CoSynth v1 v2 dco) ->
        eqTy u1 v1 >>=? \Refl ->
            eqTy u2 v2 >>=? \Refl ->
                Just
                    ( RCoSynth
                        (instCo b1 (CoTrans (CoCoArrL rco) (CoTrans co (CoSym (CoCoArrR rco)))))
                        (instCo b2 co)
                        (RCCoInst d dco)
                    )
rcoCoInstSynth _ _ _ _ _ _ = Nothing

rcoRCoInstSynth ::
    foreach (rco :: RCo) (co :: RCo) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 -> Maybe (RCoSynth sig g co) -> Maybe (RCoSynth sig g (RCoRCoInst rco co))
rcoRCoInstSynth rco co (TCoArrR _ _ b1) (TCoArrR u1 u2 b2) d child =
    child >>=? \(RCoSynth v1 v2 dco) ->
        eqTy u1 v1 >>=? \Refl ->
            eqTy u2 v2 >>=? \Refl ->
                Just
                    ( RCoSynth
                        (instRCo b1 (RCoTrans (RCoRCoArrL rco) (RCoTrans co (RCoSym (RCoRCoArrR rco)))))
                        (instRCo b2 co)
                        (RCCoInstR d dco)
                    )
rcoRCoInstSynth _ _ _ _ _ _ = Nothing

-- | The types of a representational field coercion.
rcoFieldSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (j :: Nat) (k :: Nat) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (rco :: RCo) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    (foreach (ss :: List Slot) (env :: List Arg) -> Maybe (SlotsOk sig g ss xs kos es env)) ->
    Maybe (RCoSynth sig g (RCoField j k xs kos es rco))
rcoFieldSynth sig cr j k xs kos es rco t1 t2 dc arguments =
    fieldSlot sig cr j k t1 t2 >>=? \(FieldSlot (Is as) (Is bs) (Is ks) (Is slots) (Is role) le re ld lc sa) ->
        checkSameLenKinds ks as >>=? \sl ->
            arguments slots (tyArgs (revTys as)) >>=? \ok ->
                isJust (instSlotAt slots k (tyArgs (revTys as)) xs kos es) >>=? \(IsJust a left) ->
                    let pushedTypes = pushXsOrdR (slotOrder slots) j rco xs Zero xs kos es
                        pushedCos = pushKosOrdR (slotOrder slots) j rco xs Zero kos es kos es
                        pushedTerms = pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es
                     in isJust (instSlotAt slots k (tyArgs (revTys bs)) pushedTypes pushedCos pushedTerms) >>=? \(IsJust b right) ->
                            Just (RCoSynth a b (RCField dc le re ld lc sl sa ok left right))

-- | A closed representational coercion with its least role table and endpoints.
data RCoChecked (sig :: Sig) (rco :: RCo) where
    RCoChecked ::
        WfSig sig ->
        foreach (rt :: RoleTable) ->
        LeastRoles sig rt ->
        foreach (t1 :: Ty) (t2 :: Ty) ->
        RCoHas sig [] rco t1 t2 ->
        RCoChecked sig rco

-- | Check a signature, infer its least sound role table, and synthesize a closed representational coercion.
checkRCoClosed :: foreach (sig :: Sig) (rco :: RCo) -> Maybe (RCoChecked sig rco)
checkRCoClosed sig rco =
    wfSig sig >>=? \ws ->
        I.elaborateRCo Zero Zero rco >>=? \(I.ImageRCo (Is tree) Refl) ->
            case inferLeastRoles sig ws of
                HasLeastRoles rt lr@(MkLeastRoles rsig _) ->
                    rcoSynthFinite sig (InSignature (Just ws) (buildSigTable sig) (CachedRoles rt rsig (buildFoundTable rt))) [] EmptyCtx tree >>=? \(RCoSynth t1 t2 d) ->
                        Just (RCoChecked ws rt lr t1 t2 d)

-- | A size ordering evidence term with its synthesized predicate.
data SizeOrdSynth (sig :: Sig) (g :: List Entry) (ev :: SizeOrdEv) where
    SizeOrdSynth :: foreach (p :: Ty) -> SizeOrdHas sig g ev p -> SizeOrdSynth sig g ev

-- | Synthesize the size ordering predicate proved by @ev@.
sizeOrdSynth :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (ev :: SizeOrdEv) -> Maybe (SizeOrdSynth sig g ev)
sizeOrdSynth sig roles g ev =
    let cr = prepareRoles sig roles
     in validatedContext sig cr g >>=? \wg ->
            I.elaborateSizeOrd (lenCtx g) (lenCtx g) ev >>=? \(I.ImageSizeOrd (Is scoped) Refl) ->
                sizeOrdSynthFinite sig cr g wg scoped

-- | Check scope-indexed size ordering evidence syntax.
sizeOrdSynthFinite ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (ev :: I.SizeOrdEv (LocalScope g)) ->
    Maybe (SizeOrdSynth sig g (I.forgetSizeOrd ev))
sizeOrdSynthFinite _ _ g _ (I.SOrdVar x) = case lookupFinite g x of
    FoundEntry (ESizeOrd p) l -> Just (SizeOrdSynth p (SO_Var l))
    _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdCast ev c1 c2) =
    sizeOrdSynthFinite sig cr g wg ev >>=? \(SizeOrdSynth p dev) ->
        coSynthFinite sig cr g wg c1 >>=? \(CoSynth u1 u2 d1) ->
            coSynthFinite sig cr g wg c2 >>=? \(CoSynth v1 v2 d2) ->
                case p of
                    TSizeLt s i1 j1 ->
                        eqTy i1 u1 >>=? \Refl ->
                            eqTy j1 v1 >>=? \Refl ->
                                nominalAt sig cr g wg c1 u2 (KTy TSize) d1 RightEnd >>=? \ku2 ->
                                    nominalAt sig cr g wg c2 v2 (sizeSortKind s) d2 RightEnd >>=? \kv2 ->
                                        Just (SizeOrdSynth (TSizeLt s u2 v2) (SO_CastLt dev d1 d2 ku2 kv2))
                    TSizeLe s i1 j1 ->
                        eqTy i1 u1 >>=? \Refl ->
                            eqTy j1 v1 >>=? \Refl ->
                                nominalAt sig cr g wg c1 u2 (sizeSortKind s) d1 RightEnd >>=? \ku2 ->
                                    nominalAt sig cr g wg c2 v2 (sizeSortKind s) d2 RightEnd >>=? \kv2 ->
                                        Just (SizeOrdSynth (TSizeLe s u2 v2) (SO_CastLe dev d1 d2 ku2 kv2))
                    _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdReflLe s i) =
    checkFiniteKind sig cr g wg i (sizeSortKind s) >>=? \ki ->
        Just (SizeOrdSynth (TSizeLe s (I.forgetTy i) (I.forgetTy i)) (SO_ReflLe ki))
sizeOrdSynthFinite sig cr g wg (I.SOrdZeroLe i) =
    checkFiniteKind sig cr g wg i (KTy TSize) >>=? \ki ->
        Just (SizeOrdSynth (TSizeLe SortSize TSize0 (I.forgetTy i)) (SO_ZeroLe ki))
sizeOrdSynthFinite sig cr g wg (I.SOrdUpLt i) =
    checkFiniteKind sig cr g wg i (KTy TSize) >>=? \ki ->
        Just (SizeOrdSynth (TSizeLt SortSize (I.forgetTy i) (TSizeUp (I.forgetTy i))) (SO_UpLt ki))
sizeOrdSynthFinite sig cr g wg (I.SOrdTransLe s e1 e2) =
    sizeOrdSynthFinite sig cr g wg e1 >>=? \case
        SizeOrdSynth (TSizeLe s1 i j) d1 ->
            eqSizeSort s s1 >>=? \Refl ->
                sizeOrdSynthFinite sig cr g wg e2 >>=? \case
                    SizeOrdSynth (TSizeLe s2 j' m) d2 ->
                        eqSizeSort s s2 >>=? \Refl ->
                            eqTy j j' >>=? \Refl -> Just (SizeOrdSynth (TSizeLe s i m) (SO_TransLe d1 d2))
                    _ -> Nothing
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdTransLt s e1 e2) =
    sizeOrdSynthFinite sig cr g wg e1 >>=? \case
        SizeOrdSynth (TSizeLt SortSize i j) d1 ->
            sizeOrdSynthFinite sig cr g wg e2 >>=? \case
                SizeOrdSynth (TSizeLt s2 j' m) d2 ->
                    eqSizeSort s s2 >>=? \Refl ->
                        eqTy j j' >>=? \Refl -> Just (SizeOrdSynth (TSizeLt s i m) (SO_TransLt d1 d2))
                _ -> Nothing
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdTransLtLe s e1 e2) =
    sizeOrdSynthFinite sig cr g wg e1 >>=? \case
        SizeOrdSynth (TSizeLt s1 i j) d1 ->
            eqSizeSort s s1 >>=? \Refl ->
                sizeOrdSynthFinite sig cr g wg e2 >>=? \case
                    SizeOrdSynth (TSizeLe s2 j' m) d2 ->
                        eqSizeSort s s2 >>=? \Refl ->
                            eqTy j j' >>=? \Refl -> Just (SizeOrdSynth (TSizeLt s i m) (SO_TransLtLe d1 d2))
                    _ -> Nothing
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdTransLeLt s e1 e2) =
    sizeOrdSynthFinite sig cr g wg e1 >>=? \case
        SizeOrdSynth (TSizeLe SortSize i j) d1 ->
            sizeOrdSynthFinite sig cr g wg e2 >>=? \case
                SizeOrdSynth (TSizeLt s2 j' m) d2 ->
                    eqSizeSort s s2 >>=? \Refl ->
                        eqTy j j' >>=? \Refl -> Just (SizeOrdSynth (TSizeLt s i m) (SO_TransLeLt d1 d2))
                _ -> Nothing
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdLtToLe e) =
    sizeOrdSynthFinite sig cr g wg e >>=? \case
        SizeOrdSynth (TSizeLt SortSize i j) d -> Just (SizeOrdSynth (TSizeLe SortSize i j) (SO_LtToLe d))
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdUpMonoLe e) =
    sizeOrdSynthFinite sig cr g wg e >>=? \case
        SizeOrdSynth (TSizeLe SortSize i j) d -> Just (SizeOrdSynth (TSizeLe SortSize (TSizeUp i) (TSizeUp j)) (SO_UpMonoLe d))
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdUpMonoLt e) =
    sizeOrdSynthFinite sig cr g wg e >>=? \case
        SizeOrdSynth (TSizeLt SortSize i j) d -> Just (SizeOrdSynth (TSizeLt SortSize (TSizeUp i) (TSizeUp j)) (SO_UpMonoLt d))
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdLtUp e) =
    sizeOrdSynthFinite sig cr g wg e >>=? \case
        SizeOrdSynth (TSizeLt SortSize i (TSizeUp j)) d -> Just (SizeOrdSynth (TSizeLe SortSize i j) (SO_LtUp d))
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdUpLe e) =
    sizeOrdSynthFinite sig cr g wg e >>=? \case
        SizeOrdSynth (TSizeLe SortSize (TSizeUp i) j) d -> Just (SizeOrdSynth (TSizeLt SortSize i j) (SO_UpLe d))
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdMaxL i j) =
    bindMaybeDep2 (checkFiniteKind sig cr g wg i (KTy TSize)) (checkFiniteKind sig cr g wg j (KTy TSize)) $ \ki kj ->
        Just (SizeOrdSynth (TSizeLe SortSize (I.forgetTy i) (TSizeMax (I.forgetTy i) (I.forgetTy j))) (SO_MaxL ki kj))
sizeOrdSynthFinite sig cr g wg (I.SOrdMaxR i j) =
    bindMaybeDep2 (checkFiniteKind sig cr g wg i (KTy TSize)) (checkFiniteKind sig cr g wg j (KTy TSize)) $ \ki kj ->
        Just (SizeOrdSynth (TSizeLe SortSize (I.forgetTy j) (TSizeMax (I.forgetTy i) (I.forgetTy j))) (SO_MaxR ki kj))
sizeOrdSynthFinite sig cr g wg (I.SOrdMaxLubLe e1 e2) =
    sizeOrdSynthFinite sig cr g wg e1 >>=? \case
        SizeOrdSynth (TSizeLe SortSize i m) d1 ->
            sizeOrdSynthFinite sig cr g wg e2 >>=? \case
                SizeOrdSynth (TSizeLe SortSize j m') d2 ->
                    eqTy m m' >>=? \Refl -> Just (SizeOrdSynth (TSizeLe SortSize (TSizeMax i j) m) (SO_MaxLubLe d1 d2))
                _ -> Nothing
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdMaxLubLt s e1 e2) =
    sizeOrdSynthFinite sig cr g wg e1 >>=? \case
        SizeOrdSynth (TSizeLt s1 i m) d1 ->
            eqSizeSort s s1 >>=? \Refl ->
                sizeOrdSynthFinite sig cr g wg e2 >>=? \case
                    SizeOrdSynth (TSizeLt s2 j m') d2 ->
                        eqSizeSort s s2 >>=? \Refl ->
                            eqTy m m' >>=? \Refl -> Just (SizeOrdSynth (TSizeLt s (TSizeMax i j) m) (SO_MaxLubLt d1 d2))
                    _ -> Nothing
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdFinInf i) =
    checkFiniteKind sig cr g wg i (KTy TSize) >>=? \ki ->
        Just (SizeOrdSynth (TSizeLt SortExtSize (I.forgetTy i) TSizeInfty) (SO_FinInf ki))
sizeOrdSynthFinite sig cr g wg (I.SOrdLeInf x) =
    checkFiniteKind sig cr g wg x (KTy TExtSize) >>=? \kx ->
        Just (SizeOrdSynth (TSizeLe SortExtSize (I.forgetTy x) TSizeInfty) (SO_LeInf kx))
sizeOrdSynthFinite sig cr g wg (I.SOrdExtZeroLe x) =
    checkFiniteKind sig cr g wg x (KTy TExtSize) >>=? \kx ->
        Just (SizeOrdSynth (TSizeLe SortExtSize (TSizeFin TSize0) (I.forgetTy x)) (SO_ExtZeroLe kx))
sizeOrdSynthFinite sig cr g wg (I.SOrdFinMonoLe e) =
    sizeOrdSynthFinite sig cr g wg e >>=? \case
        SizeOrdSynth (TSizeLe SortSize i j) d -> Just (SizeOrdSynth (TSizeLe SortExtSize (TSizeFin i) (TSizeFin j)) (SO_FinMonoLe d))
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdFinUnpackLe e) =
    sizeOrdSynthFinite sig cr g wg e >>=? \case
        SizeOrdSynth (TSizeLe SortExtSize (TSizeFin i) (TSizeFin j)) d -> Just (SizeOrdSynth (TSizeLe SortSize i j) (SO_FinUnpackLe d))
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdFinLt e) =
    sizeOrdSynthFinite sig cr g wg e >>=? \case
        SizeOrdSynth (TSizeLt SortSize i j) d -> Just (SizeOrdSynth (TSizeLt SortExtSize i (TSizeFin j)) (SO_FinLt d))
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdFinUnpackLt e) =
    sizeOrdSynthFinite sig cr g wg e >>=? \case
        SizeOrdSynth (TSizeLt SortExtSize i (TSizeFin j)) d -> Just (SizeOrdSynth (TSizeLt SortSize i j) (SO_FinUnpackLt d))
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdExtLtToLe e) =
    sizeOrdSynthFinite sig cr g wg e >>=? \case
        SizeOrdSynth (TSizeLt SortExtSize i x) d -> Just (SizeOrdSynth (TSizeLe SortExtSize (TSizeFin i) x) (SO_ExtLtToLe d))
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdExtUpLe e) =
    sizeOrdSynthFinite sig cr g wg e >>=? \case
        SizeOrdSynth (TSizeLe SortExtSize (TSizeFin (TSizeUp i)) x) d -> Just (SizeOrdSynth (TSizeLt SortExtSize i x) (SO_ExtUpLe d))
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdExtLtToUpLe e) =
    sizeOrdSynthFinite sig cr g wg e >>=? \case
        SizeOrdSynth (TSizeLt SortExtSize i x) d -> Just (SizeOrdSynth (TSizeLe SortExtSize (TSizeFin (TSizeUp i)) x) (SO_ExtLtToUpLe d))
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdExtMaxLubLe e1 e2) =
    sizeOrdSynthFinite sig cr g wg e1 >>=? \case
        SizeOrdSynth (TSizeLe SortExtSize (TSizeFin i) x) d1 ->
            sizeOrdSynthFinite sig cr g wg e2 >>=? \case
                SizeOrdSynth (TSizeLe SortExtSize (TSizeFin j) x') d2 ->
                    eqTy x x' >>=? \Refl -> Just (SizeOrdSynth (TSizeLe SortExtSize (TSizeFin (TSizeMax i j)) x) (SO_ExtMaxLubLe d1 d2))
                _ -> Nothing
        _ -> Nothing

-- | A size subtyping evidence term with its two types.
data SizeSubSynth (sig :: Sig) (g :: List Entry) (sc :: SizeSubEv) where
    SizeSubSynth :: foreach (a :: Ty) (b :: Ty) -> SizeSubHas sig g sc a b -> SizeSubSynth sig g sc

-- | Synthesize the endpoints of a directed size subtyping witness.
sizeSubSynth :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (sc :: SizeSubEv) -> Maybe (SizeSubSynth sig g sc)
sizeSubSynth sig roles g sc =
    let cr = prepareRoles sig roles
     in validatedContext sig cr g >>=? \wg ->
            I.elaborateSizeSub (lenCtx g) (lenCtx g) sc >>=? \(I.ImageSizeSub (Is scoped) Refl) ->
                sizeSubSynthFinite sig cr g wg scoped

-- | Recover the lifted kind of one endpoint of a checked size subtyping witness.
sizeSubEndKind ::
    foreach (sig :: Sig) (g :: List Entry) ->
    WfCtx sig g ->
    foreach (sc :: SizeSubEv) ->
    SizeSubHas sig g sc a b ->
    End a b t ->
    Maybe (HasKind sig g t KType)
sizeSubEndKind sig g wg (SSubVar _) (SSubVarEv l) LeftEnd = case lookupEntryWf sig g wg l of SizeSubEntry ka _ -> Just ka
sizeSubEndKind sig g wg (SSubVar _) (SSubVarEv l) RightEnd = case lookupEntryWf sig g wg l of SizeSubEntry _ kb -> Just kb
sizeSubEndKind _ _ _ (SubCast _ _) (SSubCast _ _ _ ka2 _) LeftEnd = Just ka2
sizeSubEndKind _ _ _ (SubCast _ _) (SSubCast _ _ _ _ kb2) RightEnd = Just kb2
sizeSubEndKind _ _ _ (SubRefl _) (SSubRefl ka) LeftEnd = Just ka
sizeSubEndKind _ _ _ (SubRefl _) (SSubRefl ka) RightEnd = Just ka
sizeSubEndKind sig g wg (SubTrans s1 _) (SSubTrans d1 _) LeftEnd = sizeSubEndKind sig g wg s1 d1 LeftEnd
sizeSubEndKind sig g wg (SubTrans _ s2) (SSubTrans _ d2) RightEnd = sizeSubEndKind sig g wg s2 d2 RightEnd
sizeSubEndKind _ _ _ (SubFun _ _ _ _ _) (SSubFun km kmp ka1 _ kb1 _ _ _) LeftEnd = Just (KArr km kmp ka1 kb1)
sizeSubEndKind _ _ _ (SubFun _ _ _ _ _) (SSubFun km kmp _ ka2 _ kb2 _ _) RightEnd = Just (KArr km kmp ka2 kb2)
sizeSubEndKind _ _ _ (SubDelay _ _ _ _ _ _ _) (SSubDelay ki _ kf _ _ _) LeftEnd = Just (KDelayed ki kf)
sizeSubEndKind _ _ _ (SubDelay _ _ _ _ _ _ _) (SSubDelay _ kk _ kh _ _) RightEnd = Just (KDelayed kk kh)

-- | Check scope-indexed size subtyping evidence syntax.
sizeSubSynthFinite ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (sc :: I.SizeSubEv (LocalScope g)) ->
    Maybe (SizeSubSynth sig g (I.forgetSizeSub sc))
sizeSubSynthFinite _ _ g _ (I.SSubVar x) = case lookupFinite g x of
    FoundEntry (ESizeSub a b) l -> Just (SizeSubSynth a b (SSubVarEv l))
    _ -> Nothing
sizeSubSynthFinite sig cr g wg (I.SubCast sc co) =
    sizeSubSynthFinite sig cr g wg sc >>=? \(SizeSubSynth a1 b1 dsc) ->
        coSynthFinite sig cr g wg co >>=? \case
            CoSynth (TSizeSub a1' b1') (TSizeSub a2 b2) dco ->
                eqTy a1 a1' >>=? \Refl ->
                    eqTy b1 b1' >>=? \Refl ->
                        sizeSubEndKind sig g wg (I.forgetSizeSub sc) dsc LeftEnd >>=? \ka1 ->
                            nominalAt sig cr g wg co (TSizeSub a2 b2) (KUnboxed ZeroBitRep) dco RightEnd >>=? \case
                                KSizeSub ka2 kb2 -> Just (SizeSubSynth a2 b2 (SSubCast dsc dco ka1 ka2 kb2))
                                _ -> Nothing
            _ -> Nothing
sizeSubSynthFinite sig cr g wg (I.SubRefl a) =
    checkFiniteKind sig cr g wg a KType >>=? \ka ->
        Just (SizeSubSynth (I.forgetTy a) (I.forgetTy a) (SSubRefl ka))
sizeSubSynthFinite sig cr g wg (I.SubTrans s1 s2) =
    bindMaybeDep2 (sizeSubSynthFinite sig cr g wg s1) (sizeSubSynthFinite sig cr g wg s2) $ \(SizeSubSynth a b d1) (SizeSubSynth b' c d2) ->
        eqTy b b' >>=? \Refl -> Just (SizeSubSynth a c (SSubTrans d1 d2))
sizeSubSynthFinite sig cr g wg (I.SubFun tm mf mp s1 s2) =
    checkFiniteKind sig cr g wg mf (KTy TMatchability) >>=? \km ->
        checkFiniteKind sig cr g wg mp (KTy TMultiplicity) >>=? \kmp ->
            sizeSubSynthFinite sig cr g wg s1 >>=? \(SizeSubSynth a2 a1 d1) ->
                sizeSubEndKind sig g wg (I.forgetSizeSub s1) d1 RightEnd >>=? \ka1 ->
                    sizeSubEndKind sig g wg (I.forgetSizeSub s1) d1 LeftEnd >>=? \ka2 ->
                        sizeSubSynthFinite sig cr g wg s2 >>=? \(SizeSubSynth b1 b2 d2) ->
                            sizeSubEndKind sig g wg (I.forgetSizeSub s2) d2 LeftEnd >>=? \kb1 ->
                                sizeSubEndKind sig g wg (I.forgetSizeSub s2) d2 RightEnd >>=? \kb2 ->
                                    Just (SizeSubSynth (TArr tm (I.forgetTy mf) (I.forgetTy mp) a1 b1) (TArr tm (I.forgetTy mf) (I.forgetTy mp) a2 b2) (SSubFun km kmp ka1 ka2 kb1 kb2 d1 d2))
sizeSubSynthFinite sig cr g wg (I.SubDelay s i k f h le pw) =
    checkFiniteKind sig cr g wg i (sizeSortKind s) >>=? \ki ->
        checkFiniteKind sig cr g wg k (sizeSortKind s) >>=? \kk ->
            synthFiniteKind sig cr g wg f >>=? \case
                SynthKind (KFun _ (KTy TSize) KType) kf ->
                    synthFiniteKind sig cr g wg h >>=? \case
                        SynthKind (KFun _ (KTy TSize) KType) kh ->
                            sizeOrdSynthFinite sig cr g wg le >>=? \(SizeOrdSynth ple dle) ->
                                eqTy ple (TSizeLe s (I.forgetTy k) (I.forgetTy i)) >>=? \Refl ->
                                    let g1 = EType (KTy TSize) : g
                                        wg1 = ExtendCtx (TypeEntry (WfKTy KSize)) wg
                                        ltPred = TSizeLt s (TVar Zero) (shiftTy Zero (I.forgetTy k))
                                        klt :: HasKind sig (EType (KTy TSize) : g) (TSizeLt s (TVar Zero) (shiftTy Zero (I.forgetTy k))) (KUnboxed ZeroBitRep)
                                        klt = case s of
                                            SortSize -> KSizeLt (KVarT EHere) (kindWk sig Zero g (I.forgetTy k) InsZ kk)
                                            SortExtSize -> KSizeLt (KVarT EHere) (kindWk sig Zero g (I.forgetTy k) InsZ kk)
                                        g2 = ESizeOrd ltPred : g1
                                        wg2 = ExtendCtx (SizeOrdEntry ISOPLt klt) wg1
                                     in sizeSubSynthFinite sig cr g2 wg2 pw >>=? \(SizeSubSynth a b dpw) ->
                                            eqTy a (TApp (shiftTy Zero (shiftTy Zero (I.forgetTy f))) (TVar (Succ Zero))) >>=? \Refl ->
                                                eqTy b (TApp (shiftTy Zero (shiftTy Zero (I.forgetTy h))) (TVar (Succ Zero))) >>=? \Refl ->
                                                    Just (SizeSubSynth (TDelayed s (I.forgetTy i) (I.forgetTy f)) (TDelayed s (I.forgetTy k) (I.forgetTy h)) (SSubDelay ki kk kf kh dle dpw))
                        _ -> Nothing
                _ -> Nothing
