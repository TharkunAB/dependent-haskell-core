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
    lookupAt (..),
    FoundEntry (..),
    lookupEntry (..),
    CheckRoles (NoRoles, WithRoles),
    checkRolesOf (..),
    typeRetKindDec (..),
    wfKind (..),
    checkKind (..),
    matchHead (..),
    TyHeadOf (..),
    tyHeadOf (..),
    apartDec (..),
    CoSynth (..),
    coSynth (..),
    RCoSynth (..),
    rcoSynth (..),
    RCoChecked (..),
    checkRCoClosed (..),
    Stepped (..),
    stepOf (..),
    Synth (..),
    synth (..),
    InferredIn (..),
    synthIn (..),
    checkIn (..),
    check (..),
    wfSig (..),
    Checked (..),
    checkClosed (..),
) where

import Control.Monad.Chain.Dependent (bindDecMaybe, bindMaybeDep2, (>>=?))
import DHCore.Dep.Check.EndpointKinds (End (..), FoundEntry (..), SynthKind (..), kindFromEntry, nominalEnd, repEnd)
import DHCore.Dep.Context (Insert (InsZ), typeOfD, tConSpineSound)
import DHCore.Dep.Meta (typedCanon, unreflectTyping)
import DHCore.Dep.Rel (relWkKind)
import DHCore.Dep.Subst (adjustedKind)
import qualified DHCore.Dep.Indexed.Reflect as IR
import DHCore.Dep.Ends (coRight, conEndOf (..), pushEsOrd (..), pushEsOrdR (..), pushKosOrd (..), pushKosOrdR (..), pushXsOrd (..), pushXsOrdR (..), rcoRight)
import DHCore.Dep.Eq
import DHCore.Dep.Erase (eraseTys (..))
import DHCore.Dep.Family.Equation
import DHCore.Dep.Family.Select (selectAt)
import DHCore.Dep.Fresh (freshDecTy, neqDec)
import qualified DHCore.Dep.Indexed as I
import qualified DHCore.Dep.Indexed.Context as IC
import DHCore.Dep.Indexed.Ends (spineArguments)
import qualified DHCore.Dep.Indexed.Params as IP
import qualified DHCore.Dep.Indexed.Reduce as I
import DHCore.Dep.Prim (eqPrimTy (..), litLT (..))
import DHCore.Dep.PrimCase (branchAt (..), findLit (..), validKeys (..))
import DHCore.Dep.Retained
import DHCore.Dep.Roles (HasLeastRoles (..), LeastRoles (..), inferLeastRoles)
import DHCore.Dep.Sig (Found (..), galtTy (..), instSlotAt (..), lookupAt (..), slotOrder (..), typeRetKindDec (..))
import DHCore.Dep.Step
import DHCore.Dep.StrictFields
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import DHCore.Dep.Weaken (kindWk, wfKindWk)
import DHCore.Type (decEqNat)
import Data.Fin.Dependent (Fin (..), finToNat (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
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

-- | Optional role table for checking representational coercions.
data CheckRoles (sig :: Sig) where
    NoRoles :: CheckRoles sig
    WithRoles :: foreach (rt :: RoleTable) -> RolesSig sig rt -> CheckRoles sig
    InSignature :: WfSig sig -> CheckRoles sig -> CheckRoles sig

-- | Infer the least sound role table for checking expressions in a well-formed signature.
checkRolesOf :: foreach (sig :: Sig) -> WfSig sig -> CheckRoles sig
checkRolesOf sig ws = case inferLeastRoles sig ws of
    HasLeastRoles rt (MkLeastRoles rsig _) -> WithRoles rt rsig

-- | Run a role check with the same role table inside a validated signature.
withRoleTable :: CheckRoles sig -> (foreach (rt :: RoleTable) -> RolesSig sig rt -> Maybe a) -> Maybe a
withRoleTable NoRoles _ = Nothing
withRoleTable (WithRoles rt evidence) k = k rt evidence
withRoleTable (InSignature _ roles) k = withRoleTable roles k

-- | Decide whether a kind telescope and type-argument list have equal length.
checkSameLenKinds :: foreach (ks :: List Kind) (ts :: List Ty) -> Maybe (sameLenKinds ks ts :~: True)
checkSameLenKinds [] [] = Just Refl
checkSameLenKinds (_ : ks) (_ : ts) = checkSameLenKinds ks ts
checkSameLenKinds [] (_ : _) = Nothing
checkSameLenKinds (_ : _) [] = Nothing

-- | Check that a kind is well formed in context @g@.
wfKind :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (k :: Kind) -> Maybe (WfKind sig g k)
wfKind sig cr g k =
    I.elaborateK (lenCtx g) (lenCtx g) k >>=? \(I.ImageK (Is scoped) Refl) ->
        wfFiniteKind sig cr g scoped

-- | Check scope-indexed kind syntax.
wfFiniteKind :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (k :: I.Kind (LocalScope g)) -> Maybe (WfKind sig g (I.forgetK k))
wfFiniteKind _ _ _ I.KType = Just WfKType
wfFiniteKind _ _ _ (I.KUnboxed _) = Nothing
wfFiniteKind sig cr g (I.KTy a) = case a of
    I.TPrim _ -> Just WfKPrimIndex
    _ -> checkFiniteKind sig cr g a KType >>=? \ka -> Just (WfKTy ka)
wfFiniteKind sig cr g (I.KFun m k1 k2) =
    checkFiniteKind sig cr g m (KTy TMatchability) >>=? \km ->
        bindMaybeDep2 (wfFiniteKind sig cr g k1) (wfFiniteKind sig cr (EType (I.forgetK k1) : g) k2) $ \wk1 wk2 ->
            typeRetKindDec (I.forgetK k2) >>=? \trk -> Just (WfKFun km wk1 wk2 trk)

-- | The derivation of an expression at a datatype type.
data ConHead (sig :: Sig) (g :: List Entry) (e :: Expr) where
    ConHead :: foreach (d :: Nat) (ts :: List Ty) -> HasType sig g e (tConApp d ts) -> ConHead sig g e

-- | See 'ConHead'.
conHead :: foreach (t :: Ty) -> HasType sig g e t -> Maybe (ConHead sig g e)
conHead t de = conHeadSpine t (tConSpine t) Refl de

-- | Helper for 'conHead' matching on @tConSpine t@.
conHeadSpine ::
    foreach (t :: Ty) (sp :: ConSpine) ->
    tConSpine t :~: sp ->
    HasType sig g e t ->
    Maybe (ConHead sig g e)
conHeadSpine t (IsConSpine d ts) eq de = case tConSpineSound t eq of
    Refl -> Just (ConHead d ts de)
conHeadSpine _ IsCastSpine _ _ = Nothing
conHeadSpine _ NoConSpine _ _ = Nothing

-- | The field types of a telescope, when every slot is a field.
data ConFields (slots :: List Slot) where
    ConFields :: foreach (fs :: List Ty) -> FieldsOf slots fs -> ConFields slots

-- | Check that every slot of a telescope is a field.
fieldsOfCheck :: foreach (slots :: List Slot) -> Maybe (ConFields slots)
fieldsOfCheck (SPrimField _ : _) = Nothing
fieldsOfCheck [] = Just (ConFields [] FieldsOfNil)
fieldsOfCheck (SField f : slots) = fieldsOfCheck slots >>=? \(ConFields fs fo) -> Just (ConFields (f : fs) (FieldsOfCons fo))
fieldsOfCheck (SEx _ : _) = Nothing
fieldsOfCheck (SEq _ : _) = Nothing
fieldsOfCheck (SEqR _ : _) = Nothing
fieldsOfCheck (SRField _ : _) = Nothing

-- | The kind of a promoted constructor.
proKind ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (d :: Nat) (i :: Nat) (ts :: List (I.Ty (LocalScope g))) (fs :: List (I.Ty (LocalScope g))) ->
    Maybe (HasKind sig g (TPro d i (I.forgetTys ts) (I.forgetTys fs)) (KTy (tConApp d (I.forgetTys ts))))
proKind sig cr g d i ts fs =
    lookupAt sig d >>=? \(Found decl l) ->
        case decl of
            MkDecl ks cs ->
                lookupAt cs i >>=? \(Found con lc) ->
                    case con of
                        MkCon slots ->
                            fieldsOfCheck slots >>=? \(ConFields fts fo) ->
                                bindMaybeDep2
                                    (checkFiniteKArgs sig cr g ts ks [])
                                    (checkFiniteKFields sig cr g fs (substParamsList (revTys (I.forgetTys ts)) fts))
                                    (\kts kf -> Just (KPro l kts lc fo kf))
            MkNewDecl _ _ -> Nothing
            MkFamilyDecl _ _ _ -> Nothing

-- | Synthesize the kind of a type ('KType', @KTy a@, or @KFun m k1 k2@).
synthKind :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (t :: Ty) -> Maybe (SynthKind sig g t)
synthKind sig cr g t =
    I.elaborateTy (lenCtx g) (lenCtx g) t >>=? \(I.ImageTy (Is scoped) Refl) ->
        synthFiniteKind sig cr g scoped

-- | Check scope-indexed type syntax.
synthFiniteKind :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (t :: I.Ty (LocalScope g)) -> Maybe (SynthKind sig g (I.forgetTy t))
synthFiniteKind _ _ _ (I.THidden _) = Nothing
synthFiniteKind _ _ _ I.TMatchability = Just (SynthKind KType KMatchability)
synthFiniteKind _ _ g (I.TVar x) = kindFromEntry (lookupFinite g x)
synthFiniteKind sig cr g (I.TArr mf a b) =
    bindMaybeDep2 (checkFiniteKind sig cr g mf (KTy TMatchability)) (checkFiniteKind sig cr g a KType) $ \km ka ->
        case b of
            I.TPrim _ -> Just (SynthKind KType (KArrPrim km ka))
            _ -> checkFiniteKind sig cr g b KType >>=? \kb -> Just (SynthKind KType (KArr km ka kb))
synthFiniteKind sig cr g (I.TAll mf k b) =
    checkFiniteKind sig cr g mf (KTy TMatchability) >>=? \km ->
        bindMaybeDep2
            (wfFiniteKind sig cr g k)
            (checkFiniteKind sig cr (EType (I.forgetK k) : g) b KType)
            (\wk kb -> Just (SynthKind KType (KAll km wk kb)))
synthFiniteKind sig cr g (I.TExists _ k b) =
    bindMaybeDep2
        (wfFiniteKind sig cr g k)
        (checkFiniteKind sig cr (EType (I.forgetK k) : g) b KType)
        (\wk kb -> Just (SynthKind KType (KExists wk kb)))
synthFiniteKind sig cr g (I.TPi vis a b) =
    canonicalRetained vis (I.forgetTy a) (I.forgetTy b) >>=? \canonical ->
        bindMaybeDep2
            (checkFiniteKind sig cr g a KType)
            (checkFiniteKind sig cr (ERet (I.forgetTy a) : g) b KType)
            (\ka kb -> Just (SynthKind KType (KPi canonical ka kb)))
synthFiniteKind sig cr g (I.TCoArr t1 t2 b) =
    synthFiniteKind sig cr g t1 >>=? \(SynthKind k k1) ->
        bindMaybeDep2
            (checkFiniteKind sig cr g t2 k)
            (checkFiniteKind sig cr (ECoer (I.forgetTy t1) (I.forgetTy t2) : g) b KType)
            (\k2 kb -> Just (SynthKind KType (KCoArr k1 k2 kb)))
synthFiniteKind sig cr g (I.TCoArrR t1 t2 b) =
    checkFiniteKind sig cr g t1 KType >>=? \k1 ->
        bindMaybeDep2
            (checkFiniteKind sig cr g t2 KType)
            (checkFiniteKind sig cr (ECoerR (I.forgetTy t1) (I.forgetTy t2) : g) b KType)
            (\k2 kb -> Just (SynthKind KType (KCoArrR k1 k2 kb)))
synthFiniteKind _ _ _ (I.TPrim p) = Just (SynthKind (KUnboxed (primRep p)) KPrim)
synthFiniteKind sig cr g (I.TFam f args) =
    lookupAt sig f >>=? \(Found decl l) -> case decl of
        MkFamilyDecl ks _ _ -> checkFiniteKArgs sig cr g args ks [] >>=? \ka -> Just (SynthKind KType (KFamily l ka))
        MkDecl _ _ -> Nothing
        MkNewDecl _ _ -> Nothing
synthFiniteKind sig _ _ (I.TCon d) =
    lookupAt sig d >>=? \(Found decl l) ->
        isTrue (rigidDecl decl) Refl >>=? \Refl -> Just (SynthKind (substParamsKind [] (declKind (declParams decl))) (KCon l))
synthFiniteKind sig cr g (I.TApp f a) =
    synthFiniteKind sig cr g f >>=? \(SynthKind kf df) ->
        case kf of
            KFun m k1 k2 ->
                checkFiniteKind sig cr g a k1 >>=? \da ->
                    typeRetKindDec k2 >>=? \trk ->
                        Just (SynthKind (substKind Zero (typeRepl (I.forgetTy a)) k2) (KApp df da trk))
            KUnboxed _ -> Nothing
            KType -> Nothing
            KTy _ -> Nothing
synthFiniteKind sig cr g (I.TCast t rco) =
    rcoSynthFinite sig cr g rco >>=? \(RCoSynth u1 u2 drco) ->
        tcastKindSynth sig cr g t u1 u2 drco
synthFiniteKind sig cr g (I.TPro d i ts fs) = proKind sig cr g d i ts fs >>=? \kt -> Just (SynthKind (KTy (tConApp d (I.forgetTys ts))) kt)
synthFiniteKind sig cr g (I.TTm e) =
    synthRelevant sig cr g e >>=? \(Synth a de) ->
        eqTy (reflect (I.forgetE e)) (TTm (I.forgetE e)) >>=? \eq ->
            Just (SynthKind (KTy a) (KTm de eq))

-- | Reuse a checked declaration only when checking supplied a well-formed signature.
knownSignature :: CheckRoles sig -> Maybe (WfSig sig)
knownSignature (InSignature ws _) = Just ws
knownSignature _ = Nothing

{- | Construct KApp from separately validated operands. Check an operand only
when the coercion rule does not supply its kinding.
-}
applicationKind ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (f :: Ty) (a :: Ty) ->
    Maybe (SynthKind sig g f) -> Maybe (SynthKind sig g a) -> Maybe (SynthKind sig g (TApp f a))
applicationKind sig cr g f a knownF knownA = case function of
    Just (SynthKind (KFun _ dom cod) hf) ->
        let operand = case knownA of
                Just (SynthKind k ha) -> eqKind dom k >>=? \Refl -> Just ha
                Nothing -> checkKind sig cr g a dom
         in operand >>=? \ha ->
                typeRetKindDec cod >>=? \trk ->
                    Just (SynthKind (substKind Zero (typeRepl a) cod) (KApp hf ha trk))
    _ -> Nothing
  where
    function = case knownF of
        Just k -> Just k
        Nothing -> synthKind sig cr g f

-- | Synthesize the kind of @TCast t rco@ from the endpoints of @rco@.
tcastKindSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (t :: I.Ty (LocalScope g)) (u1 :: Ty) (u2 :: Ty) ->
    RCoHas sig g rco u1 u2 ->
    Maybe (SynthKind sig g (TCast (I.forgetTy t) rco))
tcastKindSynth sig cr g t (TAll _ (KFun m1 k1a k1b) _) (TAll _ (KFun m2 k2a k2b) _) drco =
    checkFiniteKind sig cr g t (KFun m2 k2a k2b) >>=? \dt ->
        Just (SynthKind (KFun m1 k1a k1b) (KCast dt drco))
tcastKindSynth _ _ _ _ _ _ _ = Nothing

-- | Check the kind of a type.
checkKind ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (t :: Ty) (k :: Kind) ->
    Maybe (HasKind sig g t k)
checkKind sig cr g t k =
    I.elaborateTy (lenCtx g) (lenCtx g) t >>=? \(I.ImageTy (Is scoped) Refl) ->
        checkFiniteKind sig cr g scoped k

{- Note [Check term indices against the expected kind]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A term index has kind KTy a. Reject other expected kinds before checking
its expression. An ill-formed family rule can put a cast by its own
axiom in the result. Synthesizing that cast before checking the expected
kind would call back into the same result. When the expected kind is
KTy a, compare the computed cast endpoint with a before kinding it.
-}

-- | Check the expected kind of a type in its existing scope.
checkFiniteKind :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (t :: I.Ty (LocalScope g)) (k :: Kind) -> Maybe (HasKind sig g (I.forgetTy t) k)
checkFiniteKind sig cr g (I.TTm e) k = case k of
    KTy a -> case relCtxLength g of
        Refl ->
            checkFinite sig cr (relCtx g) e a >>=? \de ->
                eqTy (reflect (I.forgetE e)) (TTm (I.forgetE e)) >>=? \eq -> Just (KTm de eq)
    _ -> Nothing
checkFiniteKind sig cr g t k =
    synthFiniteKind sig cr g t >>=? \(SynthKind k' hk) ->
        eqKind k k' >>=? \Refl -> Just hk

-- | Check the arguments of a datatype against its parameter telescope.
checkKArgs ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (ts :: List Ty) (ks :: List Kind) (env :: List Ty) ->
    Maybe (KArgs sig g ts ks env)
checkKArgs sig cr g ts ks env =
    I.elaborateTys (lenCtx g) (lenCtx g) ts >>=? \(I.ImageTys (Is trees) Refl) ->
        checkFiniteKArgs sig cr g trees ks env

-- | Check finite type arguments against their instantiated parameter kinds.
checkFiniteKArgs ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (ts :: List (I.Ty (LocalScope g))) (ks :: List Kind) (env :: List Ty) ->
    Maybe (KArgs sig g (I.forgetTys ts) ks env)
checkFiniteKArgs _ _ _ [] [] _ = Just KArgsNil
checkFiniteKArgs sig cr g (t : ts) (k : ks) env =
    bindMaybeDep2
        (checkFiniteKind sig cr g t (substParamsKind env k))
        (checkFiniteKArgs sig cr g ts ks (I.forgetTy t : env))
        (\kt ka -> Just (KArgsCons kt ka))
checkFiniteKArgs _ _ _ _ _ _ = Nothing

-- | Check the index terms of a promoted constructor against its instantiated field types.
checkFiniteKFields ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (fs :: List (I.Ty (LocalScope g))) (fts :: List Ty) ->
    Maybe (KFields sig g (I.forgetTys fs) fts)
checkFiniteKFields _ _ _ [] [] = Just KFieldsNil
checkFiniteKFields sig cr g (f : fs) (ft : fts) =
    bindMaybeDep2
        (checkFiniteKind sig cr g f (KTy ft))
        (checkFiniteKFields sig cr g fs fts)
        (\kf kfs -> Just (KFieldsCons kf kfs))
checkFiniteKFields _ _ _ _ _ = Nothing

-- | An expression after one step, with the derivation of the step.
data Stepped (sig :: Sig) (e :: Expr) where
    Stepped :: foreach (e' :: Expr) -> Step sig e e' -> Stepped sig e

-- | Reduce a step coercion in the finite context that scopes both endpoints.
stepFinite :: foreach (d :: Nat) (n :: Nat) (sig :: Sig) (e :: I.Expr (I.Bounds d n)) -> Maybe (Stepped sig (I.forgetE e))
stepFinite d n sig e = case I.reduce d n sig e of
    Just (I.Reduced target step) -> Just (Stepped (I.forgetE target) step)
    Nothing -> Nothing

-- | Take an ordinary step or remove a representational cast at a strict field.
fieldObservation :: foreach (sig :: Sig) (e :: Expr) -> Maybe (Observation ELit (PrimFieldReduction sig) e)
fieldObservation _ (ELit l) = Just (Observed (Is l))
fieldObservation _ (ECastR (ELit l) _) = Just (Reduces (Is (ELit l)) FieldDropsCast)
fieldObservation sig e = stepOf sig e >>=? \(Stepped v st) -> Just (Reduces (Is v) (FieldReduces st))

-- | Check that every strict constructor field contains a bare literal.
fieldsReady :: foreach (ord :: List SlotTag) (es :: List Expr) -> Maybe (FieldsReady ELit ord es)
fieldsReady ord es = case scanFields onlyLiteral ord es of
    Just (AllReady ready) -> Just ready
    _ -> Nothing
  where
    onlyLiteral :: foreach (e :: Expr) -> Maybe (Observation ELit (PrimFieldReduction []) e)
    onlyLiteral (ELit l) = Just (Observed (Is l))
    onlyLiteral _ = Nothing

-- | Recognize the values that the step rules require inside a package.
valueOf :: foreach (sig :: Sig) (e :: Expr) -> Maybe (Value sig e)
valueOf _ (EMatch _) = Just VMatch
valueOf _ (ELam _ _) = Just VLam
valueOf _ (ELamR vis _ _) = Just VLamR
valueOf _ (ETLam _ _) = Just VTLam
valueOf _ (ECoLam _ _ _) = Just VCoLam
valueOf _ (ECoLamR _ _ _) = Just VCoLamR
valueOf _ (ECon _ _ _ ord _ _ es) = VCon <$> fieldsReady ord es
valueOf _ (ELit _) = Just VLit
valueOf sig (ECastR v rco) = castRValOf sig v rco >>=? \cv -> Just (VCastR cv)
valueOf sig (EPack _ _ payload) = valueOf sig payload >>=? \vp -> Just (VPack vp)
valueOf _ _ = Nothing

-- | Check whether @ECastR v rco@ is a representational-cast value.
castRValOf :: foreach (sig :: Sig) (v :: Expr) (rco :: RCo) -> Maybe (CastRValue sig v rco)
castRValOf _ (EMatch _) _ = Just CRVMatch
castRValOf _ (ELit _) _ = Just CRVLit
castRValOf _ (ELam _ _) _ = Just (CRVLam LVLam)
castRValOf _ (ELamR vis _ _) _ = Just (CRVLam LVLamR)
castRValOf _ (ETLam _ _) _ = Just (CRVLam LVTLam)
castRValOf _ (ECoLam _ _ _) _ = Just (CRVLam LVCoLam)
castRValOf _ (ECoLamR _ _ _) _ = Just (CRVLam LVCoLamR)
castRValOf sig (EPack _ _ payload) _ = valueOf sig payload >>=? \vp -> Just (CRVPack vp)
castRValOf sig (ECon d _ _ ord _ _ es) rco = fieldsReady ord es >>=? \ready -> castRValSpine d rco (conEndOf (rcoRight sig rco)) Refl ready
castRValOf _ (EVar _) _ = Nothing
castRValOf _ (EApp _ _) _ = Nothing
castRValOf _ (ETApp _ _) _ = Nothing
castRValOf _ (ECoApp _ _) _ = Nothing
castRValOf _ (ECoAppR _ _) _ = Nothing
castRValOf _ (ECast _ _) _ = Nothing
castRValOf _ (ECastR _ _) _ = Nothing
castRValOf _ (ECaseMatch _ _ _ _) _ = Nothing
castRValOf _ (ECaseLit _ _ _ _ _) _ = Nothing
castRValOf _ (ECase _ _ _) _ = Nothing
castRValOf _ (ECaseR _ _ _ _ _) _ = Nothing
castRValOf _ (ELet _ _ _) _ = Nothing
castRValOf _ (EUnpack _ _ _ _) _ = Nothing
castRValOf _ (EPrivateField _ _ _) _ = Nothing
castRValOf _ (EObservedCase _ _ _ _ _) _ = Nothing
castRValOf _ (EObservedField _ _ _) _ = Nothing
castRValOf _ (EUnpackNested _ _ _ _) _ = Nothing
castRValOf _ (EUnpackCase _ _ _ _) _ = Nothing
castRValOf _ (EUnpackPack _ _ _ _) _ = Nothing
castRValOf _ (EFix _ _) _ = Nothing
castRValOf _ (ETy _) _ = Nothing
castRValOf _ (EAbsurd _ _) _ = Nothing

-- | See 'castRValOf'.
castRValSpine ::
    forall sig j ts ord xs kos es.
    foreach (d :: Nat) (rco :: RCo) (sp :: ConSpine) ->
    sp :~: conEndOf (rcoRight sig rco) ->
    FieldsReady ELit ord es ->
    Maybe (CastRValue sig (ECon d j ts ord xs kos es) rco)
castRValSpine d _ (IsConSpine d' _) Refl ready = neqDec d d' >>=? \neq -> Just (CRVNew ready neq Refl)
castRValSpine _ _ IsCastSpine Refl ready = Just (CRVCast ready Refl)
castRValSpine _ _ NoConSpine _ _ = Nothing

{- | The step of an expression, if it takes one. It needs no types; the
checker uses it for 'CoStep'.
-}
stepOf :: foreach (sig :: Sig) (e :: Expr) -> Maybe (Stepped sig e)
stepOf _ (EMatch _) = Nothing
stepOf _ (ELit _) = Nothing
stepOf _ (EApp (ELam _ b) x) = Just (Stepped (substE Zero (termRepl x) b) SBeta)
stepOf _ (EApp (ELamR vis _ b) x) = Just (Stepped (substE Zero (termRepl x) b) SBetaR)
stepOf _ (EApp (ECastR (ELam a b) rco) x) =
    Just (Stepped (ECastR (EApp (ELam a b) (ECastR x (RCoSym (RCoFunDom rco)))) (RCoFunInst rco x)) SPushRApp)
stepOf _ (EApp (ECastR (ELamR vis a b) rco) x) =
    Just (Stepped (ECastR (EApp (ELamR vis a b) (ECastR x (RCoSym (RCoFunDom rco)))) (RCoFunInst rco x)) SPushRAppR)
stepOf sig (EApp f x) = stepOf sig f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' x) (SAppL st))
stepOf _ (ETApp (ETLam _ b) t) = Just (Stepped (substE Zero (typeRepl t) b) STBeta)
stepOf _ (ETApp (ECastR (ETLam KType b) rco) t) =
    Just (Stepped (ECastR (ETApp (ETLam KType b) t) (RCoInst rco t)) SPushRTApp)
stepOf _ (ETApp (ECastR (ETLam (KTy a) b) rco) t) =
    Just (Stepped (ECastR (ETApp (ETLam (KTy a) b) (TTm (ECast (unreflect t) (CoSym (CoAllDom rco))))) (RCoInstK rco t)) SPushRTAppK)
stepOf _ (ETApp (ECastR (ETLam (KFun m k1 k2) b) rco) t) =
    Just (Stepped (ECastR (ETApp (ETLam (KFun m k1 k2) b) (TCast t rco)) (RCoInstArr rco t)) SPushRTAppArr)
stepOf sig (ETApp e t) = stepOf sig e >>=? \(Stepped e' st) -> Just (Stepped (ETApp e' t) (STAppL st))
stepOf _ (ECoApp (ECoLam _ _ b) co) = Just (Stepped (substE Zero (coerRepl co) b) SCoBeta)
stepOf _ (ECoAppR (ECoLamR _ _ b) co) = Just (Stepped (substE Zero (repRepl co) b) SCoBetaR)
stepOf _ (ECoApp (ECastR (ECoLam t1 t2 b) rco) co) =
    Just
        ( Stepped
            (ECastR (ECoApp (ECoLam t1 t2 b) (CoTrans (CoCoArrL rco) (CoTrans co (CoSym (CoCoArrR rco))))) (RCoCoInst rco co))
            SPushRCoApp
        )
stepOf _ (ECoAppR (ECastR (ECoLamR t1 t2 b) rco) co) =
    Just
        ( Stepped
            (ECastR (ECoAppR (ECoLamR t1 t2 b) (RCoTrans (RCoRCoArrL rco) (RCoTrans co (RCoSym (RCoRCoArrR rco))))) (RCoRCoInst rco co))
            SPushRCoAppR
        )
stepOf sig (ECoApp f co) = stepOf sig f >>=? \(Stepped f' st) -> Just (Stepped (ECoApp f' co) (SCoAppL st))
stepOf sig (ECoAppR f co) = stepOf sig f >>=? \(Stepped f' st) -> Just (Stepped (ECoAppR f' co) (SCoAppLR st))
stepOf _ (ECast (EMatch m) co) = Just (Stepped (ECastR (EMatch m) (RCoSub co)) SCastMatch)
stepOf _ (ECast (ELit l) co) = Just (Stepped (ECastR (ELit l) (RCoSub co)) SCastLit)
stepOf _ (ECast (ELam a b) co) = Just (Stepped (ECastR (ELam a b) (RCoSub co)) (SCastLam LVLam))
stepOf _ (ECast (ELamR vis a b) co) = Just (Stepped (ECastR (ELamR vis a b) (RCoSub co)) (SCastLam LVLamR))
stepOf _ (ECast (ETLam k b) co) = Just (Stepped (ECastR (ETLam k b) (RCoSub co)) (SCastLam LVTLam))
stepOf _ (ECast (ECoLam t1 t2 b) co) = Just (Stepped (ECastR (ECoLam t1 t2 b) (RCoSub co)) (SCastLam LVCoLam))
stepOf _ (ECast (ECoLamR t1 t2 b) co) = Just (Stepped (ECastR (ECoLamR t1 t2 b) (RCoSub co)) (SCastLam LVCoLamR))
stepOf sig (ECast (EPack schema w payload) co) = case valueOf sig payload of
    Just vp -> Just (Stepped (ECastR (EPack schema w payload) (RCoSub co)) (SCastPack vp))
    Nothing -> stepOf sig payload >>=? \(Stepped e' st) -> Just (Stepped (ECast (EPack schema w e') co) (SCastCong (SPackCong st)))
stepOf sig (ECast (ECastR v rco) co) = case castRValOf sig v rco of
    Just crv -> Just (Stepped (ECastR v (RCoTrans rco (RCoSub co))) (SCastNomR crv))
    Nothing -> stepOf sig (ECastR v rco) >>=? \(Stepped e' st) -> Just (Stepped (ECast e' co) (SCastCong st))
stepOf sig (ECast (ECon d j ts ord xs kos es) co) =
    scanFields (fieldObservation sig) ord es >>=? \case
        AllReady ready -> pushOf sig d j ts ord xs kos es co (conEndOf (coRight sig co)) Refl ready
        NextField (Is fs) st -> Just (Stepped (ECast (ECon d j ts ord xs kos fs) co) (SCastCong (SConField st)))
stepOf sig (ECast e co) = stepOf sig e >>=? \(Stepped e' st) -> Just (Stepped (ECast e' co) (SCastCong st))
stepOf sig (ECastR (ECon d j ts ord xs kos es) rco) =
    scanFields (fieldObservation sig) ord es >>=? \case
        AllReady ready -> pushROf sig d j ord xs kos es rco (conEndOf (rcoRight sig rco)) Refl ready
        NextField (Is fs) st -> Just (Stepped (ECastR (ECon d j ts ord xs kos fs) rco) (SCastRCong (SConField st)))
stepOf sig (ECastR (ECastR v r1) r2) = case castRValOf sig v r1 of
    Just crv -> Just (Stepped (ECastR v (RCoTrans r1 r2)) (SCastRTrans crv))
    Nothing -> stepOf sig (ECastR v r1) >>=? \(Stepped e' st) -> Just (Stepped (ECastR e' r2) (SCastRCong st))
stepOf sig (ECastR e rco) = stepOf sig e >>=? \(Stepped e' st) -> Just (Stepped (ECastR e' rco) (SCastRCong st))
stepOf _ (ECaseMatch (EMatch Matchable) _ m _) = Just (Stepped m SCaseMatchM)
stepOf _ (ECaseMatch (EMatch Unmatchable) _ _ u) = Just (Stepped u SCaseMatchU)
stepOf _ (ECaseMatch (ECastR (EMatch Matchable) _) _ m _) = Just (Stepped m SCaseMatchCastM)
stepOf _ (ECaseMatch (ECastR (EMatch Unmatchable) _) _ _ u) = Just (Stepped u SCaseMatchCastU)
stepOf sig (ECaseMatch e r m u) = stepOf sig e >>=? \(Stepped e' st) -> Just (Stepped (ECaseMatch e' r m u) (SCaseMatchScrut st))
stepOf _ (ECaseLit (ELit l) _ keys alts def) = Just (Stepped (substE Zero (termRepl (ELit l)) (branchAt (findLit l keys) alts def)) SLitCase)
stepOf _ (ECaseLit (ECastR (ELit l) _) _ keys alts def) = Just (Stepped (substE Zero (termRepl (ELit l)) (branchAt (findLit l keys) alts def)) SLitCaseCast)
stepOf sig (ECaseLit e r keys alts def) = stepOf sig e >>=? \(Stepped e' st) -> Just (Stepped (ECaseLit e' r keys alts def) (SCaseLitScrut st))
stepOf sig (ECase (ECon d i ts ord xs kos es) r alts) =
    scanFields (fieldObservation sig) ord es >>=? \case
        AllReady ready -> lookupAt alts i >>=? \(Found alt la) -> Just (Stepped (applyOrd ord alt xs kos es) (SCase ready la))
        NextField (Is fs) st -> Just (Stepped (ECase (ECon d i ts ord xs kos fs) r alts) (SCaseScrut (SConField st)))
stepOf sig (ECase e r alts) = stepOf sig e >>=? \(Stepped e' st) -> Just (Stepped (ECase e' r alts) (SCaseScrut st))
stepOf sig (ECaseR i e@(ECon d j ts ord [] [] es) co r alts) =
    scanFields (fieldObservation sig) ord es >>=? \case
        AllReady ready -> lookupAt alts j >>=? \(Found alt la) -> Just (Stepped (ECoApp (applyOrd ord alt [] [] es) co) (SCaseR ready la))
        NextField (Is fs) st ->
            let e' = ECon d j ts ord [] [] fs
             in Just (Stepped (ECaseR i e' (CoTrans co (CoStep e e')) r alts) (SCaseRScrut (SConField st)))
stepOf sig (ECaseR i e co r alts) =
    stepOf sig e >>=? \(Stepped e' st) -> Just (Stepped (ECaseR i e' (CoTrans co (CoStep e e')) r alts) (SCaseRScrut st))
stepOf sig (EPack schema w payload) =
    stepOf sig payload >>=? \(Stepped e' st) -> Just (Stepped (EPack schema w e') (SPackCong st))
stepOf _ (EUnpack schema@(TExists _ k _) p _ body) = typeRetKindDec k >>=? \trk -> Just (Stepped (openPackBody (THidden p) (EPrivateField schema p p) body) (SUnpack trk))
stepOf _ (EUnpack _ _ _ _) = Nothing
stepOf sig (EPrivateField schema orig cur) = case valueOf sig cur of
    Nothing -> stepOf sig cur >>=? \(Stepped q st) -> Just (Stepped (EPrivateField schema orig q) (SSuspendScrut st))
    Just (VPack v) -> case schema of
        TExists _ k b ->
            typeRetKindDec k >>=? \trk -> case cur of
                EPack _ w field -> Just (Stepped (ECastR field (RCoReplay (instTy b w) (instTy b (THidden orig)) orig cur)) (SSuspendPack trk v))
        _ -> Nothing
    Just (VCastR (CRVPack v)) -> case schema of
        TExists _ k b ->
            typeRetKindDec k >>=? \trk -> case cur of
                ECastR (EPack source w field) gamma -> case source of
                    TExists f k1 b1 -> case pushedParts f k1 b1 k b w field gamma of
                        Is2 w2 e2 -> Just (Stepped (ECastR e2 (RCoReplay (instTy b w2) (instTy b (THidden orig)) orig cur)) (SSuspendCast trk v))
                    _ -> Nothing
        _ -> Nothing
    Just _ -> Nothing
stepOf sig (EObservedCase schema orig cur r arms) = case valueOf sig cur of
    Just (VPack v) -> case cur of EPack _ w e -> Just (Stepped (ECase e r (openPackArms w (EObservedField schema orig cur) arms)) (SObservedPack v))
    Just (VCastR (CRVPack v)) -> case schema of
        TExists _ k2 b2 -> case cur of
            ECastR (EPack source w e) gamma -> case source of
                TExists f k1 b1 -> case pushedParts f k1 b1 k2 b2 w e gamma of
                    Is2 w2 e2 -> Just (Stepped (ECase e2 r (openPackArms w2 (EObservedField schema orig cur) arms)) (SObservedCast v))
                _ -> Nothing
        _ -> Nothing
    Just _ -> Nothing
    Nothing -> stepOf sig cur >>=? \(Stepped q st) -> Just (Stepped (EObservedCase schema orig q r arms) (SObservedScrut st))
stepOf sig (EObservedField schema cur end) = case valueOf sig cur of
    Just (VPack v) -> case cur of EPack _ _ e -> Just (Stepped e (SObservedFieldPack v))
    Just (VCastR (CRVPack v)) -> case schema of
        TExists _ k2 b2 -> case cur of
            ECastR (EPack source w e) gamma -> case source of
                TExists f k1 b1 -> case pushedParts f k1 b1 k2 b2 w e gamma of
                    Is2 _ e2 -> Just (Stepped e2 (SObservedFieldCast v))
                _ -> Nothing
        _ -> Nothing
    Just _ -> Nothing
    Nothing -> stepOf sig cur >>=? \(Stepped q st) -> Just (Stepped (EObservedField schema q end) (SObservedFieldScrut st))
stepOf sig (EUnpackNested schema p r arms) = case valueOf sig p of
    Just (VPack v) -> case schema of
        TExists _ _ inner -> case p of EPack _ w e -> Just (Stepped (EUnpackCase (instTy inner w) e r (substEs (Succ Zero) (shiftRepl Zero (typeRepl w)) arms)) (SNestedPack v))
        _ -> Nothing
    Just (VCastR (CRVPack v)) -> case schema of
        TExists _ k2 b2 -> case p of
            ECastR (EPack source w e) co -> case source of
                TExists f k1 b1 -> case pushedParts f k1 b1 k2 b2 w e co of
                    Is2 w2 e2 -> Just (Stepped (EUnpackCase (instTy b2 w2) e2 r (substEs (Succ Zero) (shiftRepl Zero (typeRepl w2)) arms)) (SNestedCast v))
                _ -> Nothing
        _ -> Nothing
    Just _ -> Nothing
    Nothing -> stepOf sig p >>=? \(Stepped p' st) -> Just (Stepped (EUnpackNested schema p' r arms) (SNestedScrut st))
stepOf sig (EUnpackCase schema p r arms) = case valueOf sig p of
    Just (VPack v) -> case p of EPack _ w e -> Just (Stepped (ECase e r (substEs Zero (typeRepl w) arms)) (SOpenCasePack v))
    Just (VCastR (CRVPack v)) -> case schema of
        TExists _ k2 b2 -> case p of
            ECastR (EPack source w e) co -> case source of
                TExists f k1 b1 -> case pushedParts f k1 b1 k2 b2 w e co of
                    Is2 w2 e2 -> Just (Stepped (ECase e2 r (substEs Zero (typeRepl w2) arms)) (SOpenCaseCast v))
                _ -> Nothing
        _ -> Nothing
    Just _ -> Nothing
    Nothing -> stepOf sig p >>=? \(Stepped p' st) -> Just (Stepped (EUnpackCase schema p' r arms) (SOpenCaseScrut st))
stepOf _ (EUnpackPack _ w payload body) = Just (Stepped (openPackBody w payload body) SUnpackPack)
stepOf _ (ELet _ e b) = Just (Stepped (substE Zero (termRepl e) b) SLet)
stepOf _ (EFix a e) = Just (Stepped (substE Zero (termRepl (EFix a e)) e) SFix)
stepOf _ (EVar _) = Nothing
stepOf _ (ELam _ _) = Nothing
stepOf _ (ELamR vis _ _) = Nothing
stepOf _ (ETLam _ _) = Nothing
stepOf _ (ECoLam _ _ _) = Nothing
stepOf _ (ECoLamR _ _ _) = Nothing
stepOf sig (ECon d i ts ord xs kos es) =
    scanFields (fieldObservation sig) ord es >>=? \case
        AllReady _ -> Nothing
        NextField (Is fs) st -> Just (Stepped (ECon d i ts ord xs kos fs) (SConField st))
stepOf _ (ETy _) = Nothing
stepOf _ (EAbsurd _ _) = Nothing

{- | The push (or cast-head downgrade) of a nominal cast on a constructor, at
the computed right-endpoint spine of the coercion.
-}
pushOf ::
    foreach (sig :: Sig) (d :: Nat) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (co :: Co) (sp :: ConSpine) ->
    sp :~: conEndOf (coRight sig co) ->
    FieldsReady ELit ord es ->
    Maybe (Stepped sig (ECast (ECon d j ts ord xs kos es) co))
pushOf _ d j _ ord xs kos es co (IsConSpine d' ts') Refl ready =
    bindDecMaybe (decEqNat d d') $ \Refl ->
        Just
            ( Stepped
                (ECon d j ts' ord (pushXsOrd ord j co xs Zero xs kos es) (pushKosOrd ord j co xs Zero kos es kos es) (pushEsOrd ord j co xs Zero kos es kos es))
                (SPush ready Refl)
            )
pushOf _ d j ts ord xs kos es co IsCastSpine Refl ready =
    Just (Stepped (ECastR (ECon d j ts ord xs kos es) (RCoSub co)) (SCastCon ready Refl))
pushOf _ _ _ _ _ _ _ _ _ NoConSpine _ _ = Nothing

-- | The push of a representational cast into a constructor.
pushROf ::
    forall ts.
    foreach (sig :: Sig) (d :: Nat) (j :: Nat) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (rco :: RCo) (sp :: ConSpine) ->
    sp :~: conEndOf (rcoRight sig rco) ->
    FieldsReady ELit ord es ->
    Maybe (Stepped sig (ECastR (ECon d j ts ord xs kos es) rco))
pushROf _ d j ord xs kos es rco (IsConSpine d' ts') Refl ready =
    bindDecMaybe (decEqNat d d') $ \Refl ->
        Just
            ( Stepped
                (ECon d j ts' ord (pushXsOrdR ord j rco xs Zero xs kos es) (pushKosOrdR ord j rco xs Zero kos es kos es) (pushEsOrdR ord j rco xs Zero kos es kos es))
                (SPushRCon ready Refl)
            )
pushROf _ _ _ _ _ _ _ _ IsCastSpine _ _ = Nothing
pushROf _ _ _ _ _ _ _ _ NoConSpine _ _ = Nothing

-- | A coercion with its two types.
data CoSynth (sig :: Sig) (g :: List Entry) (co :: Co) where
    CoSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> CoHas sig g co t1 t2 -> CoSynth sig g co

-- | Synthesize the two types of a coercion.
coSynth :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (co :: Co) -> Maybe (CoSynth sig g co)
coSynth sig cr g co =
    I.elaborateCo (lenCtx g) (lenCtx g) co >>=? \(I.ImageCo (Is scoped) Refl) ->
        coSynthFinite sig cr g scoped

-- | Check scope-indexed nominal coercion syntax.
coSynthFinite :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (co :: I.Co (LocalScope g)) -> Maybe (CoSynth sig g (I.forgetCo co))
coSynthFinite _ _ _ (I.CoRefl t) = Just (CoSynth (I.forgetTy t) (I.forgetTy t) CRefl)
coSynthFinite sig cr g (I.CoSym co) = coSynthFinite sig cr g co >>=? \(CoSynth t1 t2 k) -> Just (CoSynth t2 t1 (CSym k))
coSynthFinite sig cr g (I.CoTrans co1 co2) =
    bindMaybeDep2
        (coSynthFinite sig cr g co1)
        (coSynthFinite sig cr g co2)
        (\(CoSynth t1 t2 k1) (CoSynth u1 u2 k2) -> eqTy t2 u1 >>=? \Refl -> Just (CoSynth t1 u2 (CTrans k1 k2)))
coSynthFinite _ _ g (I.CoVar x) =
    case lookupFinite g x of
        FoundEntry en l ->
            case en of
                ECoer t1 t2 -> Just (CoSynth t1 t2 (CVar l))
                ECoerR _ _ -> Nothing
                EType _ -> Nothing
                ETerm _ -> Nothing
                ERet _ -> Nothing
                ETypeR _ -> Nothing
coSynthFinite sig cr g (I.CoFamily f i ts actual) =
    lookupAt sig f >>=? \(Found decl l) -> case decl of
        MkFamilyDecl _ _ rules ->
            lookupAt rules i >>=? \(Found rule li) -> case rule of
                MkFamilyRule binds ps rhs ->
                    checkFiniteKArgs sig cr g ts binds [] >>=? \ka ->
                        case IP.reverseArguments ts of
                            I.ImageTys (Is env) Refl -> case IP.instantiateTys Zero IP.Root env (patternArgs Zero ps) of
                                I.ImageTys (Is lhs) Refl ->
                                    selectAt rules i (eraseTys (I.forgetTys lhs)) (eraseTys (I.forgetTys env)) li >>=? \chosen ->
                                        eqTys (I.forgetTys actual) (I.forgetTys lhs) >>=? \Refl ->
                                            case IP.instantiateTy Zero IP.Root env rhs of
                                                I.ImageTy (Is t) Refl -> Just (CoSynth (TFam f (I.forgetTys lhs)) (I.forgetTy t) (CFamily l li ka chosen))
        MkDecl _ _ -> Nothing
        MkNewDecl _ _ -> Nothing
coSynthFinite sig cr g (I.CoFamilyCong f cs) =
    lookupAt sig f >>=? \(Found decl l) -> case decl of
        MkFamilyDecl ks _ _ ->
            coArgsSynth sig cr g cs >>=? \(CoArgsSynth as bs es) ->
                kindCoArgs sig cr g cs as bs ks [] [] es >>=? \(KindedArgs ka kb) ->
                    Just (CoSynth (TFam f as) (TFam f bs) (CFamilyCong l es ka kb))
        MkDecl _ _ -> Nothing
        MkNewDecl _ _ -> Nothing
coSynthFinite sig cr g (I.CoCon d kos) =
    coArgsSynth sig cr g kos >>=? \(CoArgsSynth ts1 ts2 ks) -> Just (CoSynth (tConApp d ts1) (tConApp d ts2) (CCon ks))
coSynthFinite sig cr g (I.CoApp c1 c2) =
    bindMaybeDep2 (coSynthFinite sig cr g c1) (coSynthFinite sig cr g c2) $ \(CoSynth f1 f2 d1) (CoSynth a1 a2 d2) ->
        let fn :: forall out. End f1 f2 out -> Maybe (SynthKind sig g out)
            fn = nominalEnd sig lookupEntry (knownSignature cr) g (I.forgetCo c1) d1
            arg :: forall out. End a1 a2 out -> Maybe (SynthKind sig g out)
            arg = nominalEnd sig lookupEntry (knownSignature cr) g (I.forgetCo c2) d2
         in bindMaybeDep2 (applicationKind sig cr g f1 a1 (fn LeftEnd) (arg LeftEnd)) (applicationKind sig cr g f2 a2 (fn RightEnd) (arg RightEnd)) $ \(SynthKind k1 hk1) (SynthKind k2 hk2) ->
                eqKind k1 k2 >>=? \Refl ->
                    Just (CoSynth (TApp f1 a1) (TApp f2 a2) (CApp d1 d2 hk1 hk2))
coSynthFinite sig cr g (I.CoAppL co) = coSynthFinite sig cr g co >>=? \(CoSynth t1 t2 d) -> coAppLSynth sig cr g t1 t2 d
coSynthFinite sig cr g (I.CoAppR co) = coSynthFinite sig cr g co >>=? \(CoSynth t1 t2 d) -> coAppRSynth sig cr g t1 t2 d
coSynthFinite sig cr g (I.CoPro d i ts kos) =
    coArgsSynth sig cr g kos >>=? \(CoArgsSynth fs1 fs2 ks) -> Just (CoSynth (TPro d i (I.forgetTys ts) fs1) (TPro d i (I.forgetTys ts) fs2) (CPro ks))
coSynthFinite sig cr g (I.CoStep e e') =
    stepFinite (lenCtx g) (lenCtx g) sig e >>=? \(Stepped e'' st) ->
        eqE e'' (I.forgetE e') >>=? \Refl ->
            synthRelevant sig cr g e' >>=? \(Synth _ de) ->
                Just (CoSynth (TTm (I.forgetE e)) (reflect (I.forgetE e')) (CStep st de))
coSynthFinite sig cr g (I.CoNth k co) = coSynthFinite sig cr g co >>=? \(CoSynth t1 t2 dco) -> nthSynth k t1 t2 dco
coSynthFinite sig cr g (I.CoCaseR i k1 k2 r s ks) =
    coSynthFinite sig cr g i >>=? \(CoSynth i1 i2 di) ->
        coSynthFinite sig cr g r >>=? \(CoSynth r1 r2 dr) ->
            coSynthFinite sig cr g s >>=? \(CoSynth s1 s2 ds) ->
                coArgsSynth sig cr g ks >>=? \(CoArgsSynth as bs dks) ->
                    synthEndArms sig cr g ks as bs dks >>=? \(ArmsPair left right) ->
                    retainedEnd sig cr g i i1 di LeftEnd k1 r r1 dr LeftEnd s s1 ds LeftEnd as left >>=? \dl ->
                        retainedEnd sig cr g i i2 di RightEnd k2 r r2 dr RightEnd s s2 ds RightEnd bs right >>=? \du ->
                            Just (CoSynth (TTm (retainedCaseTerm i1 (I.forgetCo k1) r1 s1 as)) (TTm (retainedCaseTerm i2 (I.forgetCo k2) r2 s2 bs)) (CCaseR di dr ds dks dl du))
coSynthFinite sig cr g (I.CoCase r s ks) =
    coSynthFinite sig cr g r >>=? \(CoSynth r1 r2 dr) ->
        coSynthFinite sig cr g s >>=? \(CoSynth s1 s2 ds) ->
            coArgsSynth sig cr g ks >>=? \(CoArgsSynth as bs dks) ->
                synthEndArms sig cr g ks as bs dks >>=? \(ArmsPair left right) ->
                    ordinaryEnd sig cr g r r1 dr LeftEnd s s1 ds LeftEnd as left >>=? \dl ->
                        ordinaryEnd sig cr g r r2 dr RightEnd s s2 ds RightEnd bs right >>=? \du ->
                            Just (CoSynth (TTm (caseTerm r1 s1 as)) (TTm (caseTerm r2 s2 bs)) (CCase dr ds dks dl du))
coSynthFinite sig cr g (I.CoCall f kos) =
    coArgsSynth sig cr g kos >>=? \(CoArgsSynth ts1 ts2 ks) ->
        Just (CoSynth (reflect (applyArgs (I.forgetE f) (unreflects ts1))) (reflect (applyArgs (I.forgetE f) (unreflects ts2))) (CCall ks))
coSynthFinite sig cr g (I.CoArr mf c1 c2) =
    checkFiniteKind sig cr g mf (KTy TMatchability) >>=? \km ->
        bindMaybeDep2
            (coSynthFinite sig cr g c1)
            (coSynthFinite sig cr g c2)
            (\(CoSynth a1 a2 d1) (CoSynth b1 b2 d2) -> Just (CoSynth (TArr (I.forgetTy mf) a1 b1) (TArr (I.forgetTy mf) a2 b2) (CArr km d1 d2)))
coSynthFinite sig cr g (I.CoAllFunBody mf fc a b r) =
    coSynthFinite sig cr g fc >>=? \(CoSynth m1 m2 df) ->
        checkFiniteKind sig cr g mf (KTy TMatchability) >>=? \outer ->
            flagDomains sig cr g fc a b m1 m2 df >>=? \(DomainPair left right) ->
                let d1 = KFun m1 (I.forgetK a) (I.forgetK b)
                    d2 = KFun m2 (I.forgetK a) (I.forgetK b)
                    body = I.forgetTy r
                    gamma = RCoSub (CoAllFunFlag (I.forgetTy mf) (I.forgetCo fc) (I.forgetK a) (I.forgetK b) TMatchability)
                    dg = RCSub (CAllFunFlag df KMatchability (KAll outer left KMatchability) (KAll outer right KMatchability))
                 in checkFiniteKind sig cr (EType d1 : g) r KType >>=? \kb ->
                        let kr = adjustedKind sig g gamma m1 m2 (I.forgetK a) (I.forgetK b) body dg kb
                         in Just (CoSynth (TAll (I.forgetTy mf) d1 body) (TAll (I.forgetTy mf) d2 (instTy (shiftTy (Succ Zero) body) (TCast (TVar Zero) (shiftRCo Zero gamma)))) (CAllFunBody df (KAll outer left kb) (KAll outer right kr)))
coSynthFinite sig cr g (I.CoAllIndexDom mf m dc r) =
    coSynthFinite sig cr g dc >>=? \(CoSynth a1 a2 df) ->
        checkFiniteKind sig cr g mf (KTy TMatchability) >>=? \outer ->
            checkFiniteKind sig cr g m (KTy TMatchability) >>=? \km ->
                indexDomain sig cr g dc a1 df LeftEnd >>=? \da ->
                    indexDomain sig cr g dc a2 df RightEnd >>=? \db ->
                        checkFiniteKind sig cr g r KType >>=? \kr ->
                            let result = shiftTy Zero (I.forgetTy r)
                                left = TAll (I.forgetTy mf) (KFun (I.forgetTy m) (KTy a1) KType) result
                                right = TAll (I.forgetTy mf) (KFun (I.forgetTy m) (KTy a2) KType) result
                                kl = KAll outer (WfKFun km da WfKType TRKType) (kindWk sig Zero g (I.forgetTy r) InsZ kr)
                                kh = KAll outer (WfKFun km db WfKType TRKType) (kindWk sig Zero g (I.forgetTy r) InsZ kr)
                             in Just (CoSynth left right (CAllIndexDom df kr kl kh))
coSynthFinite sig cr g (I.CoAllFunFlag mf fc a b r) =
    coSynthFinite sig cr g fc >>=? \(CoSynth m1 m2 df) ->
        checkFiniteKind sig cr g mf (KTy TMatchability) >>=? \outer ->
            flagDomains sig cr g fc a b m1 m2 df >>=? \(DomainPair left right) ->
                checkFiniteKind sig cr g r KType >>=? \kr ->
                    let body = shiftTy Zero (I.forgetTy r)
                        kl = KAll outer left (kindWk sig Zero g (I.forgetTy r) InsZ kr)
                        kh = KAll outer right (kindWk sig Zero g (I.forgetTy r) InsZ kr)
                     in Just (CoSynth (TAll (I.forgetTy mf) (KFun m1 (I.forgetK a) (I.forgetK b)) body) (TAll (I.forgetTy mf) (KFun m2 (I.forgetK a) (I.forgetK b)) body) (CAllFunFlag df kr kl kh))
coSynthFinite sig cr g (I.CoAll mf k co) =
    checkFiniteKind sig cr g mf (KTy TMatchability) >>=? \km ->
        bindMaybeDep2
            (wfFiniteKind sig cr g k)
            (coSynthFinite sig cr (EType (I.forgetK k) : g) co)
            (\wk (CoSynth b1 b2 d) -> Just (CoSynth (TAll (I.forgetTy mf) (I.forgetK k) b1) (TAll (I.forgetTy mf) (I.forgetK k) b2) (CAll km wk d)))
coSynthFinite sig cr g (I.CoExists flag scoped) =
    coSynthFinite sig cr g scoped >>=? \(CoSynth t1 t2 d) -> coExistsSynth sig cr g flag t1 t2 d
coSynthFinite sig cr g (I.CoPi vl vr a co) =
    sameRetVis vl vr >>=? \compat ->
        checkFiniteKind sig cr g a KType >>=? \ka ->
            coSynthFinite sig cr (ERet (I.forgetTy a) : g) co >>=? \(CoSynth b1 b2 d) ->
                nominalAt sig cr (ERet (I.forgetTy a) : g) co b1 KType d LeftEnd >>=? \kb1 ->
                    nominalAt sig cr (ERet (I.forgetTy a) : g) co b2 KType d RightEnd >>=? \kb2 ->
                        Just (CoSynth (mkRetFun vl (I.forgetTy a) b1) (mkRetFun vr (I.forgetTy a) b2) (CPi compat ka kb1 kb2 d))
coSynthFinite sig cr g (I.CoPiD vl vr c1 c2) =
    sameRetVis vl vr >>=? \compat ->
        coSynthFinite sig cr g c1 >>=? \(CoSynth a1 a2 d1) ->
            nominalAt sig cr g c1 a1 KType d1 LeftEnd >>=? \ka1 ->
                nominalAt sig cr g c1 a2 KType d1 RightEnd >>=? \ka2 ->
                    coSynthFinite sig cr (ERet a1 : g) c2 >>=? \(CoSynth b1 b2 d2) ->
                        nominalAt sig cr (ERet a1 : g) c2 b1 KType d2 LeftEnd >>=? \kb1 ->
                            nominalAt sig cr (ERet a1 : g) c2 b2 KType d2 RightEnd >>=? \kb2 ->
                                Just (CoSynth (mkRetFun vl a1 b1) (mkRetFun vr a2 (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero (I.forgetCo c1)))))) (CPiD compat d1 ka1 ka2 kb1 kb2 d2))
coSynthFinite sig cr g (I.CoPiDom co) = coSynthFinite sig cr g co >>=? \(CoSynth t1 t2 d) -> coPiDomSynth t1 t2 d
coSynthFinite sig cr g (I.CoDom co) = coSynthFinite sig cr g co >>=? \(CoSynth t1 t2 d) -> coDomSynth t1 t2 d
coSynthFinite sig cr g (I.CoCod co) = coSynthFinite sig cr g co >>=? \(CoSynth t1 t2 d) -> coCodSynth t1 t2 d
coSynthFinite sig cr g (I.CoInst co t) = coSynthFinite sig cr g co >>=? \(CoSynth t1 t2 d) -> coInstSynth sig cr g t t1 t2 d
coSynthFinite sig cr g (I.CoGReflFun h scoped) =
    synthFiniteKind sig cr g (I.TCast h scoped) >>=? \(SynthKind _ kt) -> case kt of
        KCast{} -> Just (CoSynth (I.forgetTy h) (TCast (I.forgetTy h) (I.forgetRCo scoped)) (CGReflFun kt))
coSynthFinite sig cr g (I.CoGRefl t co) = synthFiniteKind sig cr g t >>=? \(SynthKind k kt) -> coGReflSynth sig cr g (I.forgetTy t) co k kt
coSynthFinite sig cr g (I.CoField j k xs kos es co) =
    coSynthFinite sig cr g co >>=? \(CoSynth t1 t2 dco) -> fieldSynth sig cr j k g xs kos es (I.forgetCo co) t1 t2 dco
coSynthFinite sig cr g (I.CoFieldR j k xs kos es rco) =
    rcoSynthFinite sig cr g rco >>=? \(RCoSynth t1 t2 drco) -> fieldRSynth sig cr j k g xs kos es (I.forgetRCo rco) t1 t2 drco
coSynthFinite sig cr g (I.CoCoArrL rco) = rcoSynthFinite sig cr g rco >>=? \(RCoSynth t1 t2 drco) -> coArrLSynth t1 t2 drco
coSynthFinite sig cr g (I.CoCoArrR rco) = rcoSynthFinite sig cr g rco >>=? \(RCoSynth t1 t2 drco) -> coArrRSynth t1 t2 drco
coSynthFinite sig cr g (I.CoAllDom rco) = rcoSynthFinite sig cr g rco >>=? \(RCoSynth t1 t2 drco) -> allDomSynth t1 t2 drco

-- | Check whether nominal application equality can be projected at this head.
matchHead :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (f :: Ty) -> Maybe (MatchHead sig g f)
matchHead sig cr g f = case rigidHead f of
    Just h -> Just (MHRigid h)
    Nothing ->
        synthKind sig cr g f >>=? \(SynthKind k hk) -> case k of
            KFun (TTm (EMatch Matchable)) _ _ -> Just (MHTyped hk)
            _ -> Nothing

-- | Left function decomposition of an application coercion.
coAppLSynth :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (t1 :: Ty) (t2 :: Ty) -> CoHas sig g co t1 t2 -> Maybe (CoSynth sig g (CoAppL co))
coAppLSynth sig cr g (TApp f1 _) (TApp f2 _) d =
    bindMaybeDep2 (matchHead sig cr g f1) (matchHead sig cr g f2) $ \h1 h2 -> Just (CoSynth f1 f2 (CAppL h1 h2 d))
coAppLSynth _ _ _ _ _ _ = Nothing

-- | Right argument decomposition of an application coercion.
coAppRSynth :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (t1 :: Ty) (t2 :: Ty) -> CoHas sig g co t1 t2 -> Maybe (CoSynth sig g (CoAppR co))
coAppRSynth sig cr g (TApp f1 a1) (TApp f2 a2) d =
    bindMaybeDep2 (matchHead sig cr g f1) (matchHead sig cr g f2) $ \h1 h2 -> Just (CoSynth a1 a2 (CAppR h1 h2 d))
coAppRSynth _ _ _ _ _ _ = Nothing

-- | Domain decomposition of a nominal dependent function coercion.
coPiDomSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> CoHas sig g co t1 t2 -> Maybe (CoSynth sig g (CoPiDom co))
coPiDomSynth (TPi _ a1 _) (TPi _ a2 _) d = Just (CoSynth a1 a2 (CPiDom d))
coPiDomSynth _ _ _ = Nothing

-- | Domain decomposition of a nominal arrow coercion.
coDomSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> CoHas sig g co t1 t2 -> Maybe (CoSynth sig g (CoDom co))
coDomSynth t1 t2 d =
    someFun t1 >>=? \(SomeFun a1 _ v1) ->
        someFun t2 >>=? \(SomeFun a2 _ v2) -> Just (CoSynth a1 a2 (CDom v1 v2 d))

-- | Codomain decomposition of a nominal arrow coercion.
coCodSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> CoHas sig g co t1 t2 -> Maybe (CoSynth sig g (CoCod co))
coCodSynth (TArr _ _ b1) (TArr _ _ b2) d = Just (CoSynth b1 b2 (CCod d))
coCodSynth _ _ _ = Nothing

-- | Lift a nominal equality between well-kinded universal types.
coExistsSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (flag :: ExistsFlag) (t1 :: Ty) (t2 :: Ty) ->
    CoHas sig g scoped t1 t2 ->
    Maybe (CoSynth sig g (CoExists flag scoped))
coExistsSynth sig cr g flag (TAll (TTm (EMatch Unmatchable)) k1 b1) (TAll (TTm (EMatch Unmatchable)) k2 b2) d =
    bindMaybeDep2
        (checkKind sig cr g (TAll (TTm (EMatch Unmatchable)) k1 b1) KType)
        (checkKind sig cr g (TAll (TTm (EMatch Unmatchable)) k2 b2) KType)
        (\h1 h2 -> Just (CoSynth (TExists flag k1 b1) (TExists flag k2 b2) (CExists d h1 h2)))
coExistsSynth _ _ _ _ _ _ _ = Nothing

-- | Instantiation of a nominal universal coercion.
coInstSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (t :: I.Ty (LocalScope g)) (t1 :: Ty) (t2 :: Ty) ->
    CoHas sig g co t1 t2 ->
    Maybe (CoSynth sig g (CoInst co (I.forgetTy t)))
coInstSynth sig cr g scoped (TAll _ k1 b1) (TAll _ k2 b2) d =
    eqKind k1 k2 >>=? \Refl ->
        checkFiniteKind sig cr g scoped k1 >>=? \kt ->
            Just (CoSynth (instTy b1 (I.forgetTy scoped)) (instTy b2 (I.forgetTy scoped)) (CInst d kt))
coInstSynth _ _ _ _ _ _ _ = Nothing

-- | Heterogeneous nominal coherence coercion on a value-kinded type.
coGReflSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (t :: Ty) (co :: I.Co (LocalScope g)) (k :: Kind) ->
    HasKind sig g t k ->
    Maybe (CoSynth sig g (CoGRefl t (I.forgetCo co)))
coGReflSynth sig cr g t scoped (KTy a1) kt =
    coSynthFinite sig cr g scoped >>=? \(CoSynth u1 _ dco) ->
        eqTy a1 u1 >>=? \Refl ->
            Just (CoSynth t (TTm (ECast (unreflect t) (I.forgetCo scoped))) (CGRefl kt dco))
coGReflSynth _ _ _ _ _ _ _ = Nothing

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
    Just (FoundSlot (TAll (TTm (EMatch Unmatchable)) (KFun m k1 k2) (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) RNom SAExArrHere)
findSlot (SEx (KFun _ _ _) : slots) (Succ k) = findSlot slots k >>=? \(FoundSlot f r sa) -> Just (FoundSlot f r (SAExArrThere sa))
findSlot (SEq (MkEqn l _) : _) Zero = Just (FoundSlot l RNom SAEqL)
findSlot (SEqR (MkEqn l _) : _) Zero = Just (FoundSlot l RRep SAEqLRep)
findSlot (SEq (MkEqn _ rt) : _) (Succ Zero) = Just (FoundSlot rt RNom SAEqR)
findSlot (SEqR (MkEqn _ rt) : _) (Succ Zero) = Just (FoundSlot rt RRep SAEqRRep)
findSlot (SEq (MkEqn _ _) : slots) (Succ (Succ k)) = findSlot slots k >>=? \(FoundSlot f r sa) -> Just (FoundSlot f r (SAEqThere sa))
findSlot (SEqR (MkEqn _ _) : slots) (Succ (Succ k)) = findSlot slots k >>=? \(FoundSlot f r sa) -> Just (FoundSlot f r (SAEqThereRep sa))
findSlot (SPrimField _ : _) Zero = Nothing
findSlot (SField f : _) Zero = Just (FoundSlot f RRep SAFieldHere)
findSlot (SField _ : slots) (Succ k) = findSlot slots k >>=? \(FoundSlot f r sa) -> Just (FoundSlot f r (SAFieldThere sa))
findSlot (SPrimField _ : slots) (Succ k) = findSlot slots k >>=? \(FoundSlot f r sa) -> Just (FoundSlot f r (SAPrimThere sa))
findSlot (SRField f : _) Zero = Just (FoundSlot f RRep SAFieldRHere)
findSlot (SRField _ : slots) (Succ k) = findSlot slots k >>=? \(FoundSlot f r sa) -> Just (FoundSlot f r (SAFieldRThere sa))

-- | Match a retained @Maybe Ty@ against @Just@, retaining the equality.
data IsJust (m :: Maybe Ty) where
    IsJust :: foreach (t :: Ty) -> m :~: Just t -> IsJust m

-- | See 'IsJust'.
isJust :: foreach (m :: Maybe Ty) -> Maybe (IsJust m)
isJust Nothing = Nothing
isJust (Just t) = Just (IsJust t Refl)

-- | The types of a field coercion: the slot type at the two arguments.
fieldSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (j :: Nat) (k :: Nat) (g :: List Entry) (xs :: List (I.Ty (LocalScope g))) (kos :: List (I.RArg (LocalScope g))) (es :: List (I.Expr (LocalScope g))) (co :: Co) (t1 :: Ty) (t2 :: Ty) ->
    CoHas sig g co t1 t2 ->
    Maybe (CoSynth sig g (CoField j k (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es) co))
fieldSynth sig cr j k g xs kos es co t1 t2 dco =
    fieldConSynth sig cr j k g xs kos es co dco (tConSpine t1) Refl (tConSpine t2) Refl

-- | See 'fieldSynth'.
fieldConSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (j :: Nat) (k :: Nat) (g :: List Entry) (xs :: List (I.Ty (LocalScope g))) (kos :: List (I.RArg (LocalScope g))) (es :: List (I.Expr (LocalScope g))) (co :: Co) ->
    CoHas sig g co t1 t2 ->
    foreach (sp1 :: ConSpine) ->
    sp1 :~: tConSpine t1 ->
    foreach (sp2 :: ConSpine) ->
    sp2 :~: tConSpine t2 ->
    Maybe (CoSynth sig g (CoField j k (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es) co))
fieldConSynth sig cr j k g xs kos es co dco (IsConSpine d1 ts1) Refl (IsConSpine d2 ts2) Refl =
    bindDecMaybe (decEqNat d1 d2) $ \Refl ->
        lookupAt sig d1 >>=? \(Found decl ld) ->
            case decl of
                MkDecl _ cs ->
                    lookupAt cs j >>=? \(Found con lc) ->
                        case con of
                            MkCon slots ->
                                findSlot slots k >>=? \(FoundSlot _ _ sa) ->
                                    checkFiniteSlots sig cr g slots xs kos es (revTys ts1) >>=? \ok ->
                                        isJust (instSlotAt slots k (revTys ts1) (I.forgetTys xs) (I.forgetEs es)) >>=? \(IsJust u1 eq1) ->
                                            isJust
                                                ( instSlotAt
                                                    slots
                                                    k
                                                    (revTys ts2)
                                                    (pushXsOrd (slotOrder slots) j co (I.forgetTys xs) Zero (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es))
                                                    (pushEsOrd (slotOrder slots) j co (I.forgetTys xs) Zero (I.forgetRArgs kos) (I.forgetEs es) (I.forgetRArgs kos) (I.forgetEs es))
                                                )
                                                >>=? \(IsJust u2 eq2) ->
                                                    Just (CoSynth u1 u2 (CField dco Refl Refl ld lc sa ok eq1 eq2))
                MkNewDecl _ _ -> Nothing
                MkFamilyDecl _ _ _ -> Nothing
fieldConSynth _ _ _ _ _ _ _ _ _ _ _ _ _ _ = Nothing

-- | The types of a nominal slot coercion extracted from a representational coercion.
fieldRSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (j :: Nat) (k :: Nat) (g :: List Entry) (xs :: List (I.Ty (LocalScope g))) (kos :: List (I.RArg (LocalScope g))) (es :: List (I.Expr (LocalScope g))) (rco :: RCo) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (CoSynth sig g (CoFieldR j k (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es) rco))
fieldRSynth sig cr j k g xs kos es rco t1 t2 drco =
    fieldRConSynth sig cr j k g xs kos es rco drco (tConSpine t1) Refl (tConSpine t2) Refl

-- | See 'fieldRSynth'.
fieldRConSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (j :: Nat) (k :: Nat) (g :: List Entry) (xs :: List (I.Ty (LocalScope g))) (kos :: List (I.RArg (LocalScope g))) (es :: List (I.Expr (LocalScope g))) (rco :: RCo) ->
    RCoHas sig g rco t1 t2 ->
    foreach (sp1 :: ConSpine) ->
    sp1 :~: tConSpine t1 ->
    foreach (sp2 :: ConSpine) ->
    sp2 :~: tConSpine t2 ->
    Maybe (CoSynth sig g (CoFieldR j k (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es) rco))
fieldRConSynth sig cr j k g xs kos es rco drco (IsConSpine d1 ts1) Refl (IsConSpine d2 ts2) Refl =
    bindDecMaybe (decEqNat d1 d2) $ \Refl ->
        lookupAt sig d1 >>=? \(Found decl ld) ->
            case decl of
                MkDecl ks cs ->
                    lookupAt cs j >>=? \(Found con lc) ->
                        case con of
                            MkCon slots ->
                                checkSameLenKinds ks ts1 >>=? \slK ->
                                    findSlot slots k >>=? \(FoundSlot _ r sa) ->
                                        case r of
                                            RNom ->
                                                checkFiniteSlots sig cr g slots xs kos es (revTys ts1) >>=? \ok ->
                                                    isJust (instSlotAt slots k (revTys ts1) (I.forgetTys xs) (I.forgetEs es)) >>=? \(IsJust u1 eq1) ->
                                                        isJust
                                                            ( instSlotAt
                                                                slots
                                                                k
                                                                (revTys ts2)
                                                                (pushXsOrdR (slotOrder slots) j rco (I.forgetTys xs) Zero (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es))
                                                                (pushEsOrdR (slotOrder slots) j rco (I.forgetTys xs) Zero (I.forgetRArgs kos) (I.forgetEs es) (I.forgetRArgs kos) (I.forgetEs es))
                                                            )
                                                            >>=? \(IsJust u2 eq2) ->
                                                                Just (CoSynth u1 u2 (CFieldR drco Refl Refl ld lc slK sa ok eq1 eq2))
                                            RRep -> Nothing
                                            RPhant -> Nothing
                MkNewDecl _ _ -> Nothing
                MkFamilyDecl _ _ _ -> Nothing
fieldRConSynth _ _ _ _ _ _ _ _ _ _ _ _ _ _ = Nothing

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

-- | Nominal domain decomposition of a term-kinded universal representational coercion.
allDomSynth ::
    foreach (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (CoSynth sig g (CoAllDom rco))
allDomSynth (TAll _ (KTy a1) _) (TAll _ (KTy a2) _) drco = Just (CoSynth a1 a2 (CAllDom drco))
allDomSynth _ _ _ = Nothing

-- | A list of coercions with their types.
data CoArgsSynth (sig :: Sig) (g :: List Entry) (kos :: List Co) where
    CoArgsSynth :: foreach (ts1 :: List Ty) (ts2 :: List Ty) -> CoArgs sig g kos ts1 ts2 -> CoArgsSynth sig g kos

-- | 'coSynth' on each coercion of a list.
coArgsSynth :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (kos :: List (I.Co (LocalScope g))) -> Maybe (CoArgsSynth sig g (I.forgetCos kos))
coArgsSynth _ _ _ [] = Just (CoArgsSynth [] [] CoArgsNil)
coArgsSynth sig cr g (co : kos) =
    bindMaybeDep2
        (coSynthFinite sig cr g co)
        (coArgsSynth sig cr g kos)
        (\(CoSynth t1 t2 k) (CoArgsSynth ts1 ts2 ks) -> Just (CoArgsSynth (t1 : ts1) (t2 : ts2) (CoArgsCons k ks)))

-- | A type with a derivation.
data Synth (sig :: Sig) (g :: List Entry) (e :: Expr) where
    Synth :: foreach (a :: Ty) -> HasType sig g e a -> Synth sig g e

-- | Check raw scope before synthesizing the type of an expression.
synth :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (e :: Expr) -> Maybe (Synth sig g e)
synth sig cr g e =
    I.elaborateE (lenCtx g) (lenCtx g) e >>=? \(I.ImageE (Is scoped) Refl) ->
        synthFinite sig cr g scoped

-- | Relevance preserves the length of the context.
relCtxLength :: foreach (g :: List Entry) -> lenCtx (relCtx g) :~: lenCtx g
relCtxLength [] = Refl
relCtxLength (_ : g) = case relCtxLength g of Refl -> Refl

-- | Check an index expression with all term variables available.
synthRelevant :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (e :: I.Expr (LocalScope g)) -> Maybe (Synth sig (relCtx g) (I.forgetE e))
synthRelevant sig cr g e = case relCtxLength g of
    Refl -> synthFinite sig cr (relCtx g) e

-- | Synthesize a type by recursion on scope-indexed expressions.
synthFinite :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (e :: I.Expr (LocalScope g)) -> Maybe (Synth sig g (I.forgetE e))
synthFinite _ _ _ (I.EMatch _) = Just (Synth TMatchability TyMatch)
synthFinite _ _ g (I.EVar x) =
    case lookupFinite g x of
        FoundEntry en l ->
            case en of
                ETerm a -> Just (Synth a (TyVar l))
                ERet a -> Just (Synth a (TyVarR l))
                ETypeR a -> Just (Synth a (TyVarTR l))
                EType _ -> Nothing
                ECoer _ _ -> Nothing
                ECoerR _ _ -> Nothing
synthFinite _ _ _ (I.ELit l) = Just (Synth (TPrim (litType l)) TyLit)
synthFinite sig cr g (I.ELam a body) =
    bindMaybeDep2 (checkFiniteKind sig cr g a KType) (synthFinite sig cr (ETerm (I.forgetTy a) : g) body) $ \ka (Synth b db) ->
        freshDecTy Zero b >>=? \fr ->
            Just (Synth (TArr (TTm (EMatch Unmatchable)) (I.forgetTy a) (lowerTy b)) (TyLam ka db fr))
synthFinite sig cr g (I.ELamR vis a body) =
    bindMaybeDep2 (checkFiniteKind sig cr g a KType) (synthFinite sig cr (ERet (I.forgetTy a) : g) body) $ \ka (Synth b db) ->
        checkKind sig cr (ERet (I.forgetTy a) : g) b KType >>=? \kb -> Just (Synth (mkRetFun vis (I.forgetTy a) b) (TyLamR ka kb db))
synthFinite sig cr g (I.EApp f e) =
    synthFinite sig cr g f >>=? \(Synth tf df) ->
        case tf of
            TArr _ a b -> checkFinite sig cr g e a >>=? \de -> Just (Synth b (TyApp df de))
            TPi _ a b -> checkFinite sig cr g e a >>=? \de -> Just (Synth (instTm b (I.forgetE e)) (TyAppR df de))
            _ -> Nothing
synthFinite sig cr g (I.ETLam k body) =
    bindMaybeDep2
        (wfFiniteKind sig cr g k)
        (synthFinite sig cr (EType (I.forgetK k) : g) body)
        (\wk (Synth b db) -> checkKind sig cr (EType (I.forgetK k) : g) b KType >>=? \kb -> Just (Synth (TAll (TTm (EMatch Unmatchable)) (I.forgetK k) b) (TyTLam wk kb db)))
synthFinite sig cr g (I.ETApp e t) =
    synthFinite sig cr g e >>=? \(Synth te de) ->
        case te of
            TAll _ k b -> checkFiniteKind sig cr g t k >>=? \kt -> Just (Synth (instTy b (I.forgetTy t)) (TyTApp de kt))
            _ -> Nothing
synthFinite sig cr g (I.EPack declared w payload) = case declared of
    I.TExists flag k schema ->
        checkFiniteKind sig cr g declared KType >>=? \kd ->
            checkFiniteKind sig cr g w (I.forgetK k) >>=? \kw ->
                checkFinite sig cr g payload (instTy (I.forgetTy schema) (I.forgetTy w)) >>=? \dp ->
                    Just (Synth (TExists flag (I.forgetK k) (I.forgetTy schema)) (TyPack kd kw dp))
    _ -> Nothing
synthFinite _ _ _ (I.EPrivateField _ _ _) = Nothing
synthFinite sig cr g (I.EUnpack schema p r body) = case schema of
    I.TExists _ k b ->
        typeRetKindDec (I.forgetK k) >>=? \trk ->
            checkFiniteKind sig cr g schema KType >>=? \ks ->
                checkFinite sig cr g p (I.forgetTy schema) >>=? \dp ->
                    checkFinite sig cr (ETerm (I.forgetTy b) : EType (I.forgetK k) : g) body (shiftTy Zero (shiftTy Zero (I.forgetTy r))) >>=? \db ->
                        Just (Synth (I.forgetTy r) (TyUnpack trk ks dp db))
    _ -> Nothing
synthFinite sig cr g (I.EUnpackNested schema pkg r arms) = case schema of
    I.TExists _ k1 (I.TExists _ k2 body) -> case Is (tConSpine (I.forgetTy body)) of
        Is (IsConSpine d ts) -> case (tConSpineSound (I.forgetTy body) Refl, spineArguments body [] Refl) of
            (Refl, I.ImageTys (Is args) Refl) ->
                lookupAt sig d >>=? \(Found decl l) -> case decl of
                    MkDecl kinds cs ->
                        checkFiniteKind sig cr g schema KType >>=? \ks ->
                            checkFinite sig cr g pkg (I.forgetTy schema) >>=? \dp ->
                                checkFiniteKArgs sig cr (EType (I.forgetK k2) : EType (I.forgetK k1) : g) args kinds [] >>=? \ka ->
                                    checkRuntimeType sig cr g r >>=? \kr ->
                                        checkAlts sig cr (EType (I.forgetK k2) : EType (I.forgetK k1) : g) arms cs ts (shiftTy Zero (shiftTy Zero (I.forgetTy r))) >>=? \da ->
                                            Just (Synth (I.forgetTy r) (TyUnpackNested (Is d) (Is ts) ks dp l ka kr da))
                    _ -> Nothing
        _ -> Nothing
    _ -> Nothing
synthFinite _ _ _ (I.EObservedField _ _ _) = Nothing
synthFinite sig cr g (I.EObservedCase schema orig pkg r arms) =
    eqE (I.forgetE orig) (I.forgetE pkg) >>=? \Refl -> case schema of
        I.TExists _ ki body -> case Is (tConSpine (I.forgetTy body)) of
            Is (IsConSpine d ts) -> case (tConSpineSound (I.forgetTy body) Refl, spineArguments body [] Refl) of
                (Refl, I.ImageTys (Is args) Refl) ->
                    lookupAt sig d >>=? \(Found decl l) -> case decl of
                        MkDecl kinds cs ->
                            checkFiniteKind sig cr g schema KType >>=? \ks ->
                                checkFinite sig cr g pkg (I.forgetTy schema) >>=? \dp ->
                                    checkFiniteKArgs sig cr (EType (I.forgetK ki) : g) args kinds [] >>=? \ka ->
                                        checkRuntimeType sig cr g r >>=? \kr ->
                                            checkAlts sig cr (ETerm (I.forgetTy body) : EType (I.forgetK ki) : g) arms cs (shiftTys Zero ts) (shiftTy Zero (shiftTy Zero (I.forgetTy r))) >>=? \da ->
                                                Just (Synth (I.forgetTy r) (TyObservedCase (Is d) (Is ts) ks dp dp StarRefl l ka kr da))
                        _ -> Nothing
            _ -> Nothing
        _ -> Nothing
synthFinite sig cr g (I.EUnpackCase schema pkg r arms) = case schema of
    I.TExists _ ki body -> case Is (tConSpine (I.forgetTy body)) of
        Is (IsConSpine d ts) -> case (tConSpineSound (I.forgetTy body) Refl, spineArguments body [] Refl) of
            (Refl, I.ImageTys (Is args) Refl) ->
                lookupAt sig d >>=? \(Found decl l) -> case decl of
                    MkDecl kinds cs ->
                        checkFiniteKind sig cr g schema KType >>=? \ks ->
                            checkFinite sig cr g pkg (I.forgetTy schema) >>=? \dp ->
                                checkFiniteKArgs sig cr (EType (I.forgetK ki) : g) args kinds [] >>=? \ka ->
                                    checkRuntimeType sig cr g r >>=? \kr ->
                                        checkAlts sig cr (EType (I.forgetK ki) : g) arms cs ts (shiftTy Zero (I.forgetTy r)) >>=? \da ->
                                            Just (Synth (I.forgetTy r) (TyUnpackCase (Is d) (Is ts) ks dp l ka kr da))
                    _ -> Nothing
        _ -> Nothing
    _ -> Nothing
synthFinite sig cr g (I.EUnpackPack declared w payload body) = case declared of
    I.TExists flag k schema ->
        checkFinite sig cr g (I.EPack declared w payload) (TExists flag (I.forgetK k) (I.forgetTy schema)) >>=? \dp ->
            synthFinite sig cr (ETerm (I.forgetTy schema) : EType (I.forgetK k) : g) body >>=? \(Synth rb db) ->
                let r = lowerTy (lowerTy rb)
                 in eqTy rb (shiftTy Zero (shiftTy Zero r)) >>=? \Refl ->
                        Just (Synth r (TyUnpackPack (Is r) dp db))
    _ -> Nothing
synthFinite sig cr g (I.ECoLam t1 t2 body) =
    synthFiniteKind sig cr g t1 >>=? \(SynthKind k k1) ->
        bindMaybeDep2
            (checkFiniteKind sig cr g t2 k)
            (synthFinite sig cr (ECoer (I.forgetTy t1) (I.forgetTy t2) : g) body)
            (\k2 (Synth b db) -> checkKind sig cr (ECoer (I.forgetTy t1) (I.forgetTy t2) : g) b KType >>=? \kb -> Just (Synth (TCoArr (I.forgetTy t1) (I.forgetTy t2) b) (TyCoLam k1 k2 kb db)))
synthFinite sig cr g (I.ECoLamR t1 t2 body) =
    checkFiniteKind sig cr g t1 KType >>=? \k1 ->
        bindMaybeDep2
            (checkFiniteKind sig cr g t2 KType)
            (synthFinite sig cr (ECoerR (I.forgetTy t1) (I.forgetTy t2) : g) body)
            (\k2 (Synth b db) -> checkKind sig cr (ECoerR (I.forgetTy t1) (I.forgetTy t2) : g) b KType >>=? \kb -> Just (Synth (TCoArrR (I.forgetTy t1) (I.forgetTy t2) b) (TyCoLamR k1 k2 kb db)))
synthFinite sig cr g (I.ECoApp f co) =
    synthFinite sig cr g f >>=? \(Synth tf df) ->
        case tf of
            TCoArr t1 t2 b ->
                coSynthFinite sig cr g co >>=? \(CoSynth u1 u2 dco) ->
                    eqTy t1 u1 >>=? \Refl ->
                        eqTy t2 u2 >>=? \Refl ->
                            Just (Synth (instCo b (I.forgetCo co)) (TyCoApp df dco))
            _ -> Nothing
synthFinite sig cr g (I.ECoAppR f co) =
    synthFinite sig cr g f >>=? \(Synth tf df) ->
        case tf of
            TCoArrR t1 t2 b ->
                rcoSynthFinite sig cr g co >>=? \(RCoSynth u1 u2 dco) ->
                    eqTy t1 u1 >>=? \Refl ->
                        eqTy t2 u2 >>=? \Refl ->
                            Just (Synth (instRCo b (I.forgetRCo co)) (TyCoAppR df dco))
            _ -> Nothing
synthFinite sig cr g (I.ECast e co) =
    bindMaybeDep2 (synthFinite sig cr g e) (coSynthFinite sig cr g co) $ \(Synth t1 de) (CoSynth u1 u2 dco) ->
        eqTy t1 u1 >>=? \Refl ->
            castIn sig cr g co t1 u2 de dco
synthFinite sig cr g (I.ECastR e rco) =
    bindMaybeDep2 (synthFinite sig cr g e) (rcoSynthFinite sig cr g rco) $ \(Synth t1 de) (RCoSynth u1 u2 drco) ->
        eqTy t1 u1 >>=? \Refl ->
            castRIn sig cr g rco t1 u2 de drco
synthFinite sig cr g (I.ECon d i ts ord xs kos es) =
    lookupAt sig d >>=? \(Found decl l) ->
        case decl of
            MkDecl ks cs ->
                lookupAt cs i >>=? \(Found con lc) ->
                    case con of
                        MkCon slots ->
                            bindMaybeDep2 (checkFiniteKArgs sig cr g ts ks []) (checkFiniteSlots sig cr g slots xs kos es (revTys (I.forgetTys ts))) $ \ka slotsOk ->
                                eqTags ord (slotOrder slots) >>=? \Refl ->
                                    Just (Synth (tConApp d (I.forgetTys ts)) (TyCon l lc ka slotsOk))
            MkNewDecl _ _ -> Nothing
            MkFamilyDecl _ _ _ -> Nothing
synthFinite sig cr g (I.ECaseMatch e r m u) =
    bindMaybeDep2 (checkFinite sig cr g e TMatchability) (checkRuntimeType sig cr g r) $ \de kr ->
        bindMaybeDep2 (checkFinite sig cr g m (I.forgetTy r)) (checkFinite sig cr g u (I.forgetTy r)) $ \dm du ->
            Just (Synth (I.forgetTy r) (TyCaseMatch de kr dm du))
synthFinite sig cr g (I.ECaseLit e r ks arms def) =
    synthFinite sig cr g e >>=? \(Synth t de) -> case t of
        TPrim p ->
            isTrue (validKeys p ks) Refl >>=? \valid ->
                checkRuntimeType sig cr g r >>=? \result ->
                    bindMaybeDep2 (checkLitBranches sig cr (ETerm (TPrim p) : g) ks arms (shiftTy Zero (I.forgetTy r))) (checkFinite sig cr (ETerm (TPrim p) : g) def (shiftTy Zero (I.forgetTy r))) $ \ds df ->
                        Just (Synth (I.forgetTy r) (TyCaseLit de result valid ds df))
        _ -> Nothing
synthFinite sig cr g (I.ECase e r alts) =
    synthFinite sig cr g e >>=? \(Synth te de0) ->
        conHead te de0 >>=? \(ConHead d ts de) ->
            lookupAt sig d >>=? \(Found decl l) ->
                case decl of
                    MkDecl ks cs ->
                        bindMaybeDep2 (checkKArgs sig cr g ts ks []) (checkRuntimeType sig cr g r) $ \ka kr ->
                            checkAlts sig cr g alts cs ts (I.forgetTy r) >>=? \ok ->
                                Just (Synth (I.forgetTy r) (TyCase de l ka kr ok))
                    MkNewDecl _ _ -> Nothing
                    MkFamilyDecl _ _ _ -> Nothing
synthFinite sig cr g (I.ECaseR i e co r alts) =
    synthFinite sig cr g e >>=? \(Synth te de0) ->
        conHead te de0 >>=? \(ConHead d ts de) ->
            lookupAt sig d >>=? \(Found decl l) ->
                case decl of
                    MkDecl ks cs ->
                        bindMaybeDep2 (checkKArgs sig cr g ts ks []) (checkFiniteKind sig cr g i (KTy (tConApp d ts))) $ \ka ki ->
                            coSynthFinite sig cr g co >>=? \(CoSynth u1 u2 dco) ->
                                eqTy u1 (I.forgetTy i) >>=? \Refl ->
                                    eqTy u2 (reflect (I.forgetE e)) >>=? \Refl ->
                                        bindMaybeDep2
                                            (checkFiniteKind sig cr g r KType)
                                            (checkAltsR sig cr g alts cs ts (I.forgetTy i) d Zero (I.forgetTy r))
                                            (\kr ok -> Just (Synth (I.forgetTy r) (TyCaseR de ki dco l ka kr ok)))
                    MkNewDecl _ _ -> Nothing
                    MkFamilyDecl _ _ _ -> Nothing
synthFinite sig cr g (I.ELet a e b) =
    bindMaybeDep2 (checkFiniteKind sig cr g a KType) (checkFinite sig cr g e (I.forgetTy a)) $ \ka de ->
        synthFinite sig cr (ETerm (I.forgetTy a) : g) b >>=? \(Synth r db) ->
            freshDecTy Zero r >>=? \fr ->
                Just (Synth (lowerTy r) (TyLet ka de db fr))
synthFinite sig cr g (I.EFix a e) =
    bindMaybeDep2
        (checkFiniteKind sig cr g a KType)
        (checkFinite sig cr (ETerm (I.forgetTy a) : g) e (shiftTy Zero (I.forgetTy a)))
        (\ka de -> Just (Synth (I.forgetTy a) (TyFix ka de)))
synthFinite sig cr g (I.EAbsurd r co) =
    coSynthFinite sig cr g co >>=? \(CoSynth t1 t2 dco) ->
        bindMaybeDep2
            (apartDec t1 t2)
            (checkFiniteKind sig cr g r KType)
            (\ap kr -> Just (Synth (I.forgetTy r) (TyAbsurd dco ap kr)))
synthFinite _ _ _ (I.ETy _) = Nothing

{- Note [Casting with a context variable]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A coercion declaration stores its endpoints in the tail where it was
introduced. EHere shifts them once. Each EThere shifts them once more.
Check both endpoints in the stored scope and weaken the target kind proof
along that same lookup. A primitive target requires its source at the
same representation. A lifted target requires both endpoints at KType.
-}

-- | The target kind of a checked nominal or representational declaration.
data CastEnds (sig :: Sig) (g :: List Entry) (en :: Entry) where
    NomEnds :: Is u -> WfKind sig g (KTy u) -> CastEnds sig g (ECoer t u)
    RepEnds :: Is u -> WfKind sig g (KTy u) -> CastEnds sig g (ECoerR t u)

-- | Preserve the target witness when the lookup crosses one binder.
weakenCastEnds :: forall en b. foreach (sig :: Sig) (g :: List Entry) -> CastEnds sig g en -> CastEnds sig (b : g) (shiftEntry Zero en)
weakenCastEnds sig g (NomEnds (Is u) ku) = NomEnds (Is (shiftTy Zero u)) (wfKindWk sig Zero g (KTy u) InsZ ku)
weakenCastEnds sig g (RepEnds (Is u) ku) = RepEnds (Is (shiftTy Zero u)) (wfKindWk sig Zero g (KTy u) InsZ ku)

-- | Check the stored endpoints before weakening them into the use scope.
checkCastEntry :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> LookupEntry g x en -> Maybe (CastEnds sig g en)
checkCastEntry sig cr (b : g) EHere = case b of
    ECoer t u -> checkCastEnds sig cr g t u >>=? \ku -> Just (weakenCastEnds @(ECoer t u) sig g (NomEnds (Is u) ku))
    ECoerR t u -> checkCastEnds sig cr g t u >>=? \ku -> Just (weakenCastEnds @(ECoerR t u) sig g (RepEnds (Is u) ku))
    _ -> Nothing
checkCastEntry sig cr (_ : g) (EThere l) = checkCastEntry sig cr g l >>=? \ku -> Just (weakenCastEnds sig g ku)
checkCastEntry _ _ [] l = case l of {}

-- | Check the source representation and obtain the target's kind witness.
checkCastEnds :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (t :: Ty) (u :: Ty) -> Maybe (WfKind sig g (KTy u))
checkCastEnds sig cr g t (TPrim p) = checkKind sig cr g t (KUnboxed (primRep p)) >>=? \_ -> Just WfKPrimIndex
checkCastEnds sig cr g t u = bindMaybeDep2 (checkKind sig cr g t KType) (checkKind sig cr g u KType) (\_ ku -> Just (WfKTy ku))

-- | Construct a cast from the kinds of the two ends of its given coercion.
castIn :: forall e. foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry)
    (co :: I.Co (LocalScope g)) (t :: Ty) (u :: Ty) -> HasType sig g e t -> CoHas sig g (I.forgetCo co) t u ->
    Maybe (Synth sig g (ECast e (I.forgetCo co)))
castIn sig cr g _ _ u de dc@(CVar l) =
    checkCastEntry sig cr g l >>=? \(NomEnds _ ku) -> Just (Synth u (castIndex ku de dc))
castIn sig cr g co t (TPrim p) de dc =
    nominalAt sig cr g co t (KUnboxed (primRep p)) dc LeftEnd >>=? \_ -> Just (Synth (TPrim p) (TyCastPrim de dc))
castIn sig cr g co _ u de dc@CRefl =
    nominalAt sig cr g co u KType dc RightEnd >>=? \ku -> Just (Synth u (TyCast de dc ku))
castIn sig cr g co t u de dc =
    nominalAt sig cr g co t KType dc LeftEnd >>=? \_ ->
        nominalAt sig cr g co u KType dc RightEnd >>=? \ku -> Just (Synth u (TyCast de dc ku))

-- | Validate the endpoints of a representational cast at their runtime kind.
castRIn :: forall e. foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry)
    (co :: I.RCo (LocalScope g)) (t :: Ty) (u :: Ty) -> HasType sig g e t -> RCoHas sig g (I.forgetRCo co) t u ->
    Maybe (Synth sig g (ECastR e (I.forgetRCo co)))
castRIn sig cr g _ _ u de dc@(RCVar l) = checkCastEntry sig cr g l >>=? \(RepEnds _ ku) -> case ku of
    WfKPrimIndex -> Just (Synth u (TyCastRPrim de dc))
    WfKTy kb -> Just (Synth u (TyCastR de dc kb))
castRIn sig cr g co t (TPrim p) de dc =
    representationalAt sig cr g co t (KUnboxed (primRep p)) dc LeftEnd >>=? \_ -> Just (Synth (TPrim p) (TyCastRPrim de dc))
castRIn sig cr g co _ u de dc@RCRefl =
    representationalAt sig cr g co u KType dc RightEnd >>=? \ku -> Just (Synth u (TyCastR de dc ku))
castRIn sig cr g co t u de dc =
    representationalAt sig cr g co t KType dc LeftEnd >>=? \_ ->
        representationalAt sig cr g co u KType dc RightEnd >>=? \ku -> Just (Synth u (TyCastR de dc ku))

-- | Keep evidence that a computed condition holds.
isTrue :: foreach (b :: Bool) -> b :~: ok -> Maybe (ok :~: True)
isTrue True Refl = Just Refl
isTrue False _ = Nothing

-- | Check a lifted type or a concrete primitive result.
checkRuntimeType :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (r :: I.Ty (LocalScope g)) -> Maybe (RuntimeType sig g (I.forgetTy r))
checkRuntimeType sig cr g r = case r of
    I.TPrim _ -> Just PrimitiveResult
    _ -> case checkFiniteKind sig cr g r KType of
        Just k -> Just (LiftedResult @sig @g @(I.forgetTy r) k)
        Nothing -> Nothing

-- | Check one branch for each key in the extended context.
checkLitBranches :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (ks :: List PrimLit) (arms :: List (I.Expr (LocalScope g))) (t :: Ty) -> Maybe (LitBranches sig g ks (I.forgetEs arms) t)
checkLitBranches _ _ _ [] [] _ = Just LBNil
checkLitBranches sig cr g (_ : ks) (e : es) t = bindMaybeDep2 (checkFinite sig cr g e t) (checkLitBranches sig cr g ks es t) (\de ds -> Just (LBCons de ds))
checkLitBranches _ _ _ _ _ _ = Nothing

-- | Check an expression whose variables have already been bounded.
checkFinite :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (e :: I.Expr (LocalScope g)) (a :: Ty) -> Maybe (HasType sig g (I.forgetE e) a)
checkFinite sig cr g e a = case e of
    I.ECast source co ->
        bindMaybeDep2 (synthFinite sig cr g source) (coSynthFinite sig cr g co) $ \(Synth t de) (CoSynth u v dc) ->
            eqTy t u >>=? \Refl -> eqTy a v >>=? \Refl -> atExpected a (castIn sig cr g co t v de dc)
    I.ECastR source co ->
        bindMaybeDep2 (synthFinite sig cr g source) (rcoSynthFinite sig cr g co) $ \(Synth t de) (RCoSynth u v dc) ->
            eqTy t u >>=? \Refl -> eqTy a v >>=? \Refl -> atExpected a (castRIn sig cr g co t v de dc)
    _ -> atExpected a (synthFinite sig cr g e)

-- | Return the derivation at its expected type.
atExpected :: foreach (a :: Ty) -> Maybe (Synth sig g e) -> Maybe (HasType sig g e a)
atExpected a inferred = inferred >>=? \(Synth b d) -> eqTy a b >>=? \Refl -> Just d

-- | Check a selected endpoint at the required kind. Reflexivity exposes its input directly.
nominalAt :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry)
    (co :: I.Co (LocalScope g)) (t :: Ty) (k :: Kind) -> CoHas sig g (I.forgetCo co) a b -> End a b t ->
    Maybe (HasKind sig g t k)
nominalAt sig cr g (I.CoRefl raw) _ k CRefl side = case sameEndpoint side of
    Refl -> checkFiniteKind sig cr g raw k
nominalAt sig cr g co t k dc side = case nominalEnd sig lookupEntry (knownSignature cr) g (I.forgetCo co) dc side of
    Just (SynthKind j h) -> eqKind k j >>=? \Refl -> Just h
    Nothing -> checkKind sig cr g t k

-- | Check the selected representational endpoint using its nominal evidence when available.
representationalAt :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry)
    (co :: I.RCo (LocalScope g)) (t :: Ty) (k :: Kind) -> RCoHas sig g (I.forgetRCo co) a b -> End a b t ->
    Maybe (HasKind sig g t k)
representationalAt sig cr g (I.RCoRefl raw) _ k RCRefl side = case sameEndpoint side of
    Refl -> checkFiniteKind sig cr g raw k
representationalAt sig cr g (I.RCoSub co) t k (RCSub dc) side = nominalAt sig cr g co t k dc side
representationalAt sig cr g co t k dc side = case repEnd sig lookupEntry (knownSignature cr) g (I.forgetRCo co) dc side of
    Just (SynthKind j h) -> eqKind k j >>=? \Refl -> Just h
    Nothing -> checkKind sig cr g t k

-- | The two argument sequences meet their respective dependent parameter telescopes.
data KindedArgs sig g as bs ks left right where
    KindedArgs :: KArgs sig g as ks left -> KArgs sig g bs ks right -> KindedArgs sig g as bs ks left right

kindCoArgs :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry)
    (cs :: List (I.Co (LocalScope g))) (as :: List Ty) (bs :: List Ty) (ks :: List Kind) (left :: List Ty) (right :: List Ty) ->
    CoArgs sig g (I.forgetCos cs) as bs -> Maybe (KindedArgs sig g as bs ks left right)
kindCoArgs _ _ _ [] [] [] [] _ _ CoArgsNil = Just (KindedArgs KArgsNil KArgsNil)
kindCoArgs sig cr g (c : cs) (a : as) (b : bs) (k : ks) left right (CoArgsCons d ds) =
    nominalAt sig cr g c a (substParamsKind left k) d LeftEnd >>=? \ka ->
        nominalAt sig cr g c b (substParamsKind right k) d RightEnd >>=? \kb ->
            kindCoArgs sig cr g cs as bs ks (a : left) (b : right) ds >>=? \(KindedArgs xs ys) ->
                Just (KindedArgs (KArgsCons ka xs) (KArgsCons kb ys))
kindCoArgs _ _ _ _ _ _ _ _ _ _ = Nothing

-- | Kinding of the same function domain with the two checked matchability flags.
data DomainPair sig g k j where
    DomainPair :: WfKind sig g k -> WfKind sig g j -> DomainPair sig g k j

flagDomains :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry)
    (fc :: I.Co (LocalScope g)) (a :: I.Kind (LocalScope g)) (b :: I.Kind (LocalScope (EType (I.forgetK a) : g))) (m1 :: Ty) (m2 :: Ty) ->
    CoHas sig g (I.forgetCo fc) m1 m2 -> Maybe (DomainPair sig g (KFun m1 (I.forgetK a) (I.forgetK b)) (KFun m2 (I.forgetK a) (I.forgetK b)))
flagDomains sig cr g fc a b m1 m2 df =
    nominalAt sig cr g fc m1 (KTy TMatchability) df LeftEnd >>=? \l ->
        nominalAt sig cr g fc m2 (KTy TMatchability) df RightEnd >>=? \r ->
            wfFiniteKind sig cr g a >>=? \wa ->
                wfFiniteKind sig cr (EType (I.forgetK a) : g) b >>=? \wb ->
                    typeRetKindDec (I.forgetK b) >>=? \tr ->
                        Just (DomainPair (WfKFun l wa wb tr) (WfKFun r wa wb tr))

-- | A primitive type can index a kind directly.
indexDomain :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry)
    (co :: I.Co (LocalScope g)) (t :: Ty) -> CoHas sig g (I.forgetCo co) a b -> End a b t -> Maybe (WfKind sig g (KTy t))
indexDomain _ _ _ _ (TPrim _) _ _ = Just WfKPrimIndex
indexDomain sig cr g co t dc side = nominalAt sig cr g co t KType dc side >>=? \kt -> Just (WfKTy kt)

sameEndpoint :: End a a t -> a :~: t
sameEndpoint LeftEnd = Refl
sameEndpoint RightEnd = Refl

-- | Synthesize an expression endpoint in the relevant context under its original coercion.
endTerm :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry)
    (co :: I.Co (LocalScope g)) (t :: Ty) -> CoHas sig g (I.forgetCo co) a b -> End a b t ->
    Maybe (Synth sig (relCtx g) (unreflect t))
endTerm sig cr g (I.CoRefl raw) _ CRefl side = case sameEndpoint side of
    Refl -> case IR.forgetUnreflect raw of
        Refl -> synthRelevant sig cr g (IR.unreflect raw)
endTerm sig cr g (I.CoStep e _) _ (CStep _ _) LeftEnd = synthRelevant sig cr g e
endTerm sig _ g (I.CoStep _ e) _ (CStep _ de) RightEnd = case typedCanon sig (I.forgetE e) de of
    Refl -> case typeOfD sig (relCtx g) (I.forgetE e) de of
        Is a -> Just (Synth a de)
endTerm sig cr g co t dc side = case nominalEnd sig lookupEntry (knownSignature cr) g (I.forgetCo co) dc side of
    Just (SynthKind (KTy a) hk) -> Just (Synth a (unreflectTyping g t hk))
    _ -> synth sig cr (relCtx g) (unreflect t)

-- | Check the type at this endpoint in the context in which its case is typed.
endAnnotation :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry)
    (co :: I.Co (LocalScope g)) (t :: Ty) (k :: Kind) -> CoHas sig g (I.forgetCo co) a b -> End a b t ->
    Maybe (HasKind sig (relCtx g) t k)
endAnnotation sig cr g (I.CoRefl raw) _ k CRefl side = case sameEndpoint side of
    Refl -> case relCtxLength g of
        Refl -> checkFiniteKind sig cr (relCtx g) raw k
endAnnotation sig cr g co t k dc side = case nominalEnd sig lookupEntry (knownSignature cr) g (I.forgetCo co) dc side of
    Just (SynthKind k' hk) -> eqKind k k' >>=? \Refl -> Just (relWkKind g hk)
    Nothing -> checkKind sig cr (relCtx g) t k

-- | The inferred type and proof of each arm in one case endpoint.
data TypedArms sig g ts where
    NoArms :: TypedArms sig g []
    NextArm :: Synth sig g (unreflect t) -> TypedArms sig g ts -> TypedArms sig g (t : ts)

data ArmsPair sig g as bs where
    ArmsPair :: TypedArms sig g as -> TypedArms sig g bs -> ArmsPair sig g as bs

synthEndArms :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry)
    (ks :: List (I.Co (LocalScope g))) (as :: List Ty) (bs :: List Ty) ->
    CoArgs sig g (I.forgetCos ks) as bs -> Maybe (ArmsPair sig (relCtx g) as bs)
synthEndArms _ _ _ [] [] [] CoArgsNil = Just (ArmsPair NoArms NoArms)
synthEndArms sig cr g (co : ks) (a : as) (b : bs) (CoArgsCons dc rest) =
    endTerm sig cr g co a dc LeftEnd >>=? \(Synth u left) ->
        endTerm sig cr g co b dc RightEnd >>=? \(Synth v right) ->
            synthEndArms sig cr g ks as bs rest >>=? \(ArmsPair ls rs) ->
                Just (ArmsPair (NextArm (Synth u left) ls) (NextArm (Synth v right) rs))
synthEndArms _ _ _ _ _ _ _ = Nothing

ordinaryArms :: foreach (arms :: List Ty) (cs :: List Con) (ts :: List Ty) (r :: Ty) ->
    TypedArms sig g arms -> Maybe (AltsOk sig g (unreflects arms) cs ts r)
ordinaryArms [] [] _ _ NoArms = Just AltsNil
ordinaryArms (_ : arms) (MkCon slots : cs) ts r (NextArm (Synth a h) hs) =
    eqTy a (galtTy slots (revTys ts) r) >>=? \Refl ->
        ordinaryArms arms cs ts r hs >>=? \rest -> Just (AltsCons h rest)
ordinaryArms _ _ _ _ _ = Nothing

retainedArmsAt :: foreach (arms :: List Ty) (cs :: List Con) (ts :: List Ty) (i :: Ty) (d :: Nat) (j :: Nat) (r :: Ty) ->
    TypedArms sig g arms -> Maybe (AltsROk sig g (unreflects arms) cs ts i d j r)
retainedArmsAt [] [] _ _ _ _ _ NoArms = Just AltsRNil
retainedArmsAt (_ : arms) (MkCon slots : cs) ts i d j r (NextArm (Synth a h) hs) =
    fieldsOfCheck slots >>=? \(ConFields fs fo) ->
        eqTy a (altTy fs i d j ts r []) >>=? \Refl ->
            retainedArmsAt arms cs ts i d (Succ j) r hs >>=? \rest -> Just (AltsRCons fo h rest)
retainedArmsAt _ _ _ _ _ _ _ _ = Nothing

endRuntime :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry)
    (co :: I.Co (LocalScope g)) (t :: Ty) -> CoHas sig g (I.forgetCo co) a b -> End a b t ->
    Maybe (RuntimeType sig (relCtx g) t)
endRuntime _ _ _ _ (TPrim _) _ _ = Just PrimitiveResult
endRuntime sig cr g co t dc side = endAnnotation sig cr g co t KType dc side >>=? \kh -> Just (LiftedResult kh)

-- | Build the endpoint of ordinary case congruence from its checked pieces.
ordinaryEnd :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry)
    (rc :: I.Co (LocalScope g)) (r :: Ty) -> CoHas sig g (I.forgetCo rc) r1 r2 -> End r1 r2 r ->
    foreach (sc :: I.Co (LocalScope g)) (s :: Ty) -> CoHas sig g (I.forgetCo sc) s1 s2 -> End s1 s2 s ->
    foreach (arms :: List Ty) -> TypedArms sig (relCtx g) arms ->
    Maybe (HasType sig (relCtx g) (caseTerm r s arms) r)
ordinaryEnd sig cr g rc r dr re sc s ds se arms hs =
    endTerm sig cr g sc s ds se >>=? \(Synth u h) ->
        conHead u h >>=? \(ConHead d ts scrut) ->
            lookupAt sig d >>=? \(Found decl ld) -> case decl of
                MkDecl ks cs -> checkKArgs sig cr (relCtx g) ts ks [] >>=? \ka ->
                    endRuntime sig cr g rc r dr re >>=? \kr ->
                        ordinaryArms arms cs ts r hs >>=? \branches -> Just (TyCase scrut ld ka kr branches)
                _ -> Nothing

-- | Build the retained case using the index and refinement of this endpoint.
retainedEnd :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry)
    (ic :: I.Co (LocalScope g)) (i :: Ty) -> CoHas sig g (I.forgetCo ic) i1 i2 -> End i1 i2 i ->
    foreach (refinement :: I.Co (LocalScope g)) (rc :: I.Co (LocalScope g)) (r :: Ty) ->
    CoHas sig g (I.forgetCo rc) r1 r2 -> End r1 r2 r ->
    foreach (sc :: I.Co (LocalScope g)) (s :: Ty) -> CoHas sig g (I.forgetCo sc) s1 s2 -> End s1 s2 s ->
    foreach (arms :: List Ty) -> TypedArms sig (relCtx g) arms ->
    Maybe (HasType sig (relCtx g) (retainedCaseTerm i (I.forgetCo refinement) r s arms) r)
retainedEnd sig cr g ic i di ie refinement rc r dr re sc s ds se arms hs =
    endTerm sig cr g sc s ds se >>=? \(Synth u h) ->
        conHead u h >>=? \(ConHead d ts scrut) ->
            lookupAt sig d >>=? \(Found decl ld) -> case decl of
                MkDecl ks cs -> case relCtxLength g of
                    Refl -> checkKArgs sig cr (relCtx g) ts ks [] >>=? \ka ->
                        endAnnotation sig cr g ic i (KTy (tConApp d ts)) di ie >>=? \ki ->
                            coSynthFinite sig cr (relCtx g) refinement >>=? \(CoSynth i' s' dco) ->
                                eqTy i i' >>=? \Refl ->
                                    eqTy (reflect (unreflect s)) s' >>=? \Refl ->
                                        endAnnotation sig cr g rc r KType dr re >>=? \kr ->
                                            retainedArmsAt arms cs ts i d Zero r hs >>=? \branches ->
                                                Just (TyCaseR scrut ki dco ld ka kr branches)
                _ -> Nothing

-- | Check an expression against a type.
check :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (e :: Expr) (a :: Ty) -> Maybe (HasType sig g e a)
check sig cr g e a =
    I.elaborateE (lenCtx g) (lenCtx g) e >>=? \(I.ImageE (Is scoped) Refl) -> checkFinite sig cr g scoped a

-- | Check the alternatives of an ordinary match.
checkAlts ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (alts :: List (I.Expr (LocalScope g))) (cs :: List Con) (ts :: List Ty) (r :: Ty) ->
    Maybe (AltsOk sig g (I.forgetEs alts) cs ts r)
checkAlts _ _ _ [] [] _ _ = Just AltsNil
checkAlts sig cr g (alt : alts) (con : cs) ts r = case con of
    MkCon slots ->
        bindMaybeDep2
            (checkFinite sig cr g alt (galtTy slots (revTys ts) r))
            (checkAlts sig cr g alts cs ts r)
            (\d ds -> Just (AltsCons d ds))
checkAlts _ _ _ _ _ _ _ = Nothing

-- | Check the alternatives of a retained match, from constructor @j@ on.
checkAltsR ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (alts :: List (I.Expr (LocalScope g))) (cs :: List Con) (ts :: List Ty) ->
    foreach (i :: Ty) (d :: Nat) (j :: Nat) (r :: Ty) ->
    Maybe (AltsROk sig g (I.forgetEs alts) cs ts i d j r)
checkAltsR _ _ _ [] [] _ _ _ _ _ = Just AltsRNil
checkAltsR sig cr g (alt : alts) (con : cs) ts i d j r = case con of
    MkCon slots ->
        fieldsOfCheck slots >>=? \(ConFields fs fo) ->
            bindMaybeDep2
                (checkFinite sig cr g alt (altTy fs i d j ts r []))
                (checkAltsR sig cr g alts cs ts i d (Succ j) r)
                (\da ds -> Just (AltsRCons fo da ds))
checkAltsR _ _ _ _ _ _ _ _ _ _ = Nothing

-- | Check that the slots of a telescope are well formed.
wfSlots :: foreach (sig :: Sig) (ps :: List Entry) (slots :: List Slot) -> Maybe (WfSlots sig ps slots)
wfSlots _ _ [] = Just WfSlotsNil
wfSlots sig ps (SEx k : slots) =
    bindMaybeDep2 (wfKind sig NoRoles ps k) (I.elaborateK Zero (lenCtx ps) k) $ \wk sc ->
        wfSlots sig (EType k : ps) slots >>=? \ws ->
            Just (WfSlotsEx wk sc ws)
wfSlots sig ps (SEq (MkEqn l rt) : slots) =
    synthKind sig NoRoles ps l >>=? \(SynthKind k kl) ->
        bindMaybeDep2 (checkKind sig NoRoles ps rt k) (I.elaborateTy Zero (lenCtx ps) l) $ \kr sl ->
            bindMaybeDep2 (I.elaborateTy Zero (lenCtx ps) rt) (wfSlots sig ps slots) $ \sr ws ->
                Just (WfSlotsEq kl kr sl sr ws)
wfSlots sig ps (SEqR (MkEqn l rt) : slots) =
    checkKind sig NoRoles ps l KType >>=? \kl ->
        bindMaybeDep2 (checkKind sig NoRoles ps rt KType) (I.elaborateTy Zero (lenCtx ps) l) $ \kr sl ->
            bindMaybeDep2 (I.elaborateTy Zero (lenCtx ps) rt) (wfSlots sig ps slots) $ \sr ws ->
                Just (WfSlotsEqR kl kr sl sr ws)
wfSlots sig ps (SPrimField _ : slots) = wfSlots sig ps slots >>=? \ws -> Just (WfSlotsPrim ws)
wfSlots sig ps (SField f : slots) =
    bindMaybeDep2 (checkKind sig NoRoles ps f KType) (I.elaborateTy Zero (lenCtx ps) f) $ \k sc ->
        wfSlots sig ps slots >>=? \ws ->
            Just (WfSlotsField k sc ws)
wfSlots sig ps (SRField f : slots) =
    bindMaybeDep2 (checkKind sig NoRoles ps f KType) (I.elaborateTy Zero (lenCtx ps) f) $ \k sc ->
        wfSlots sig (ERet f : ps) slots >>=? \ws ->
            Just (WfSlotsFieldR k sc ws)

-- | Check the parameter telescope kinds of a declaration.
wfKinds :: foreach (sig :: Sig) (ps :: List Entry) (ks :: List Kind) -> Maybe (WfKinds sig ps ks)
wfKinds _ _ [] = Just WfKindsNil
wfKinds sig ps (k : ks) =
    bindMaybeDep2 (wfKind sig NoRoles ps k) (I.elaborateK Zero (lenCtx ps) k) $ \wk sc ->
        wfKinds sig (EType k : ps) ks >>=? \wks -> Just (WfKindsCons wk sc wks)

-- | Check the arguments of a construction at a telescope.
checkFiniteSlots ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (slots :: List Slot) (xs :: List (I.Ty (LocalScope g))) (kos :: List (I.RArg (LocalScope g))) (es :: List (I.Expr (LocalScope g))) (env :: List Ty) ->
    Maybe (SlotsOk sig g slots (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es) env)
checkFiniteSlots _ _ _ [] [] [] [] _ = Just SlotsNil
checkFiniteSlots sig cr g (SEx k : slots) (x : xs) kos es env =
    bindMaybeDep2
        (checkFiniteKind sig cr g x (substParamsKind env k))
        (checkFiniteSlots sig cr g slots xs kos es (I.forgetTy x : env))
        (\kx rest -> Just (SlotsEx kx rest))
checkFiniteSlots sig cr g (SEq (MkEqn l rt) : slots) xs (arg : kos) es env = case arg of
    I.RANom k ->
        coSynthFinite sig cr g k >>=? \(CoSynth u1 u2 dk) ->
            eqTy u1 (substParams env l) >>=? \Refl ->
                eqTy u2 (substParams env rt) >>=? \Refl ->
                    checkFiniteSlots sig cr g slots xs kos es env >>=? \rest ->
                        Just (SlotsEq dk rest)
    _ -> Nothing
checkFiniteSlots sig cr g (SEqR (MkEqn l rt) : slots) xs (arg : kos) es env = case arg of
    I.RARep k ->
        rcoSynthFinite sig cr g k >>=? \(RCoSynth u1 u2 dk) ->
            eqTy u1 (substParams env l) >>=? \Refl ->
                eqTy u2 (substParams env rt) >>=? \Refl ->
                    checkFiniteSlots sig cr g slots xs kos es env >>=? \rest ->
                        Just (SlotsEqR dk rest)
    _ -> Nothing
checkFiniteSlots sig cr g (SPrimField p : slots) xs kos (e : es) env =
    bindMaybeDep2 (checkFinite sig cr g e (TPrim p)) (checkFiniteSlots sig cr g slots xs kos es env) (\de rest -> Just (SlotsPrim de rest))
checkFiniteSlots sig cr g (SField f : slots) xs kos (e : es) env =
    bindMaybeDep2
        (checkFinite sig cr g e (substParams env f))
        (checkFiniteSlots sig cr g slots xs kos es env)
        (\d rest -> Just (SlotsField d rest))
checkFiniteSlots sig cr g (SRField f : slots) xs kos (e : es) env =
    bindMaybeDep2
        (checkFinite sig cr g e (substParams env f))
        (checkFiniteSlots sig cr g slots xs kos es (reflect (I.forgetE e) : env))
        (\de rest -> Just (SlotsFieldR de rest))
checkFiniteSlots _ _ _ _ _ _ _ _ = Nothing

-- | Outer head tag witness for a type.
data TyHeadOf (t :: Ty) where
    TyHeadOf :: foreach (h :: Nat) -> TyHead t h -> TyHeadOf t

-- | Compute the tag of a rigid outer type form.
tyHeadOf :: foreach (t :: Ty) -> Maybe (TyHeadOf t)
tyHeadOf (TArr _ _ _) = Just (TyHeadOf 0 THArr)
tyHeadOf (TAll _ _ _) = Just (TyHeadOf 1 THAll)
tyHeadOf (TPi v _ _) = Just (TyHeadOf (retHeadTag v) THPi)
tyHeadOf (TCoArr _ _ _) = Just (TyHeadOf 3 THCoArr)
tyHeadOf (TCoArrR _ _ _) = Just (TyHeadOf 10 THCoArrR)
tyHeadOf (TCon _) = Just (TyHeadOf 4 THCon)
tyHeadOf (TPrim _) = Just (TyHeadOf 8 THPrim)
tyHeadOf (TPro _ _ _ _) = Just (TyHeadOf 5 THPro)
tyHeadOf (TApp f _) = rigidHead f >>=? \h -> Just (TyHeadOf 6 (THApp h))
tyHeadOf (TExists _ _ _) = Just (TyHeadOf 7 THExists)
tyHeadOf TMatchability = Just (TyHeadOf 9 THMatchability)
tyHeadOf (THidden _) = Nothing
tyHeadOf (TFam _ _) = Nothing
tyHeadOf (TVar _) = Nothing
tyHeadOf (TCast _ _) = Nothing
tyHeadOf (TTm _) = Nothing

-- | Decide that two types have distinct outer heads.
apartDec :: foreach (t1 :: Ty) (t2 :: Ty) -> Maybe (Apart t1 t2)
apartDec (TTm (ELit a)) (TTm (ELit b)) =
    eqPrimTy (litType a) (litType b) >>=? \same ->
        case isTrue (litLT a b) Refl of
            Just lt -> Just (ApartLit same (Left lt))
            Nothing -> isTrue (litLT b a) Refl >>=? \gt -> Just (ApartLit same (Right gt))
apartDec (TTm (EMatch m)) (TTm (EMatch u)) = ApartMatch <$> neqDec (matchFlagTag m) (matchFlagTag u)
apartDec (TArr (TTm (EMatch m)) _ _) (TArr (TTm (EMatch u)) _ _) = ApartArrMatch <$> neqDec (matchFlagTag m) (matchFlagTag u)
apartDec (TPro _ i _ _) (TPro _ j _ _) = neqDec i j >>=? \n -> Just (ApartPro n)
apartDec (TCon d1) (TCon d2) = neqDec d1 d2 >>=? \n -> Just (ApartCon n)
apartDec t1 t2 =
    bindMaybeDep2 (tyHeadOf t1) (tyHeadOf t2) $ \(TyHeadOf h1 th1) (TyHeadOf h2 th2) ->
        neqDec h1 h2 >>=? \n -> Just (ApartHead th1 th2 n)

-- | Check each constructor of a declaration with the parameter kinds @ks@.
wfCons :: foreach (sig :: Sig) (ks :: List Kind) (cs :: List Con) -> Maybe (WfCons sig ks cs)
wfCons _ _ [] = Just WfConsNil
wfCons sig ks (con : cs) = case con of
    MkCon slots ->
        bindMaybeDep2
            (wfSlots sig (paramCtx ks) slots)
            (wfCons sig ks cs)
            (\ws wc -> Just (WfConsCons (WfCon ws) wc))

-- | Check that each declaration of a list is well formed.
wfDecls :: foreach (sig :: Sig) (ds :: List Decl) -> Maybe (WfDecls sig ds)
wfDecls _ [] = Just WfDeclsNil
wfDecls sig (decl : ds) = case decl of
    MkDecl ks cs ->
        bindMaybeDep2 (wfKinds sig [] ks) (wfCons sig ks cs) $ \wks wc ->
            wfDecls sig ds >>=? \wd -> Just (WfDeclsCons wks wc wd)
    MkFamilyDecl ks mode rules ->
        isTrue (consistentRules mode rules) Refl >>=? \disjoint ->
            bindMaybeDep2 (wfKinds sig [] ks) (wfFamilyRules sig ks rules) $ \wk wr ->
                wfDecls sig ds >>=? \wd -> Just (WfDeclsFamily wk disjoint wr wd)
    MkNewDecl ks rep ->
        bindMaybeDep2 (wfKinds sig [] ks) (checkKind sig NoRoles (paramCtx ks) rep KType) $ \wks krep ->
            bindMaybeDep2 (I.elaborateTy Zero (lenCtx (paramCtx ks)) rep) (wfDecls sig ds) $ \sc wd ->
                Just (WfDeclsNew (WfNew wks krep sc) wd)

-- | Check each branch under its own ordinary type telescope.
wfFamilyRules :: foreach (sig :: Sig) (ks :: List Kind) (rules :: List FamilyRule) -> Maybe (WfFamilyRules sig ks rules)
wfFamilyRules _ _ [] = Just WfRulesNil
wfFamilyRules sig ks (MkFamilyRule binds ps rhs : rs) =
    bindDecMaybe (decEqNat (nextVar Zero ps) (lenCtx (paramCtx binds))) $ \arity ->
        bindMaybeDep2 (wfKinds sig [] binds) (checkKArgs sig NoRoles (paramCtx binds) (patternArgs Zero ps) ks []) $ \wb lhs ->
            bindMaybeDep2 (checkKind sig NoRoles (paramCtx binds) rhs KType) (I.elaborateTy Zero (lenCtx (paramCtx binds)) rhs) $ \kr sc ->
                wfFamilyRules sig ks rs >>=? \rest -> Just (WfRulesCons wb arity lhs kr sc rest)

-- | Check that a signature is well formed.
wfSig :: foreach (sig :: Sig) -> Maybe (WfSig sig)
wfSig sig = wfDecls sig sig

-- | A closed expression with its type, in a well-formed signature.
data Checked (sig :: Sig) (e :: Expr) where
    Checked :: WfSig sig -> foreach (a :: Ty) -> HasType sig [] e a -> Checked sig e

-- | The inferred type and its derivation share the input telescope.
data InferredIn (sig :: Sig) (g :: IC.Context n) (e :: I.Expr (IC.Local n)) where
    InferredIn :: Is (t :: I.Ty (IC.Local n)) -> HasType sig (IC.forgetContext g) (I.forgetE e) (I.forgetTy t) -> InferredIn sig (g :: IC.Context n) e

-- | Synthesize in a finite telescope and retain the result at that scope.
synthIn :: forall {n :: Nat}. foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: IC.Context n) (e :: I.Expr (IC.Local n)) -> Maybe (InferredIn sig g e)
synthIn sig cr g e = case IC.contextLength g of
    Refl -> case synthFinite sig cr (IC.forgetContext g) e of
        Just (Synth a d) -> case I.elaborateTy (lenCtx (IC.forgetContext g)) (lenCtx (IC.forgetContext g)) a of
            Just (I.ImageTy (Is t) Refl) -> Just (InferredIn (Is t) d)
            Nothing -> Nothing
        Nothing -> Nothing

-- | Check a finite expression against an expected type in the same telescope.
checkIn :: forall {n :: Nat}. foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: IC.Context n) (e :: I.Expr (IC.Local n)) (a :: I.Ty (IC.Local n)) -> Maybe (HasType sig (IC.forgetContext g) (I.forgetE e) (I.forgetTy a))
checkIn sig cr g e a = case IC.contextLength g of
    Refl -> case synthFinite sig cr (IC.forgetContext g) e of
        Just (Synth actual d) -> case eqTy actual (I.forgetTy a) of
            Just Refl -> Just d
            Nothing -> Nothing
        Nothing -> Nothing

-- | Check a signature and a closed expression.
checkClosed :: foreach (sig :: Sig) (e :: Expr) -> Maybe (Checked sig e)
checkClosed sig e =
    wfSig sig >>=? \ws -> case I.elaborateE Zero Zero e of
        Just (I.ImageE (Is term) Refl) -> case synthIn sig (InSignature ws (checkRolesOf sig ws)) IC.Empty term of
            Just (InferredIn (Is a) d) -> Just (Checked ws (I.forgetTy a) d)
            Nothing -> Nothing
        Nothing -> Nothing

-- | A representational coercion with its two types.
data RCoSynth (sig :: Sig) (g :: List Entry) (rco :: RCo) where
    RCoSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> RCoHas sig g rco t1 t2 -> RCoSynth sig g rco

-- | Synthesize the two types of a representational coercion.
rcoSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (rco :: RCo) ->
    Maybe (RCoSynth sig g rco)
rcoSynth sig cr g rco =
    I.elaborateRCo (lenCtx g) (lenCtx g) rco >>=? \(I.ImageRCo (Is scoped) Refl) ->
        rcoSynthFinite sig cr g scoped

-- | Check scope-indexed representational coercion syntax.
rcoSynthFinite :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (rco :: I.RCo (LocalScope g)) -> Maybe (RCoSynth sig g (I.forgetRCo rco))
rcoSynthFinite _ _ g (I.RCoVar x) =
    case lookupFinite g x of
        FoundEntry (ECoerR t1 t2) l -> Just (RCoSynth t1 t2 (RCVar l))
        _ -> Nothing
rcoSynthFinite _ _ _ (I.RCoReplay _ _ _ _) = Nothing
rcoSynthFinite _ _ _ (I.RCoPackPush _ _ _ _) = Nothing
rcoSynthFinite _ _ _ (I.RCoRefl t) = Just (RCoSynth (I.forgetTy t) (I.forgetTy t) RCRefl)
rcoSynthFinite sig cr g (I.RCoSym rco) = rcoSynthFinite sig cr g rco >>=? \(RCoSynth t1 t2 d) -> Just (RCoSynth t2 t1 (RCSym d))
rcoSynthFinite sig cr g (I.RCoTrans r1 r2) =
    bindMaybeDep2
        (rcoSynthFinite sig cr g r1)
        (rcoSynthFinite sig cr g r2)
        (\(RCoSynth t1 t2 d1) (RCoSynth u1 u2 d2) -> eqTy t2 u1 >>=? \Refl -> Just (RCoSynth t1 u2 (RCTrans d1 d2)))
rcoSynthFinite sig cr g (I.RCoSub co) = coSynthFinite sig cr g co >>=? \(CoSynth t1 t2 d) -> Just (RCoSynth t1 t2 (RCSub d))
rcoSynthFinite sig cr g (I.RCoNew d ts) =
    lookupAt sig d >>=? \(Found decl ld) ->
        case decl of
            MkNewDecl ks rep ->
                checkFiniteKArgs sig cr g ts ks [] >>=? \kargs ->
                    case IP.reverseArguments ts of
                        I.ImageTys (Is env) Refl -> case IP.instantiateTy Zero IP.Root env rep of
                            I.ImageTy (Is t) Refl -> Just (RCoSynth (tConApp d (I.forgetTys ts)) (I.forgetTy t) (RCNew ld kargs))
            MkDecl _ _ -> Nothing
            MkFamilyDecl _ _ _ -> Nothing
rcoSynthFinite sig cr g (I.RCoArr mf r1 r2) =
    checkFiniteKind sig cr g mf (KTy TMatchability) >>=? \km ->
        bindMaybeDep2
            (rcoSynthFinite sig cr g r1)
            (rcoSynthFinite sig cr g r2)
            (\(RCoSynth a1 a2 d1) (RCoSynth b1 b2 d2) -> Just (RCoSynth (TArr (I.forgetTy mf) a1 b1) (TArr (I.forgetTy mf) a2 b2) (RCArr km d1 d2)))
rcoSynthFinite sig cr g (I.RCoAll mf k r) =
    checkFiniteKind sig cr g mf (KTy TMatchability) >>=? \km ->
        bindMaybeDep2
            (wfFiniteKind sig cr g k)
            (rcoSynthFinite sig cr (EType (I.forgetK k) : g) r)
            (\wk (RCoSynth b1 b2 d) -> Just (RCoSynth (TAll (I.forgetTy mf) (I.forgetK k) b1) (TAll (I.forgetTy mf) (I.forgetK k) b2) (RCAll km wk d)))
rcoSynthFinite sig cr g (I.RCoExists flag scoped) =
    rcoSynthFinite sig cr g scoped >>=? \(RCoSynth t1 t2 d) -> rcoExistsSynth sig cr g flag t1 t2 d
rcoSynthFinite sig cr g (I.RCoPi vl vr a co) =
    sameDictionary vl vr >>=? \origin ->
        checkFiniteKind sig cr g a KType >>=? \ka ->
            rcoSynthFinite sig cr (ERet (I.forgetTy a) : g) co >>=? \(RCoSynth b1 b2 d) ->
                representationalAt sig cr (ERet (I.forgetTy a) : g) co b1 KType d LeftEnd >>=? \kb1 ->
                    representationalAt sig cr (ERet (I.forgetTy a) : g) co b2 KType d RightEnd >>=? \kb2 ->
                        Just (RCoSynth (mkRetFun vl (I.forgetTy a) b1) (mkRetFun vr (I.forgetTy a) b2) (RCPi origin ka kb1 kb2 d))
rcoSynthFinite sig cr g (I.RCoPiD vl vr c1 c2) =
    sameDictionary vl vr >>=? \origin ->
        coSynthFinite sig cr g c1 >>=? \(CoSynth a1 a2 d1) ->
            nominalAt sig cr g c1 a1 KType d1 LeftEnd >>=? \ka1 ->
                nominalAt sig cr g c1 a2 KType d1 RightEnd >>=? \ka2 ->
                    rcoSynthFinite sig cr (ERet a1 : g) c2 >>=? \(RCoSynth b1 b2 d2) ->
                        representationalAt sig cr (ERet a1 : g) c2 b1 KType d2 LeftEnd >>=? \kb1 ->
                            representationalAt sig cr (ERet a1 : g) c2 b2 KType d2 RightEnd >>=? \kb2 ->
                                Just (RCoSynth (mkRetFun vl a1 b1) (mkRetFun vr a2 (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero (I.forgetCo c1)))))) (RCPiD origin d1 ka1 ka2 kb1 kb2 d2))
rcoSynthFinite sig cr g (I.RCoCon d rargs) =
    withRoleTable
        cr
        ( \rt rsig ->
            lookupAt rt d >>=? \(Found rs lrs) ->
                rcoArgsSynth sig cr g rargs rs >>=? \(RCoArgsSynth ts1 ts2 args) ->
                    Just (RCoSynth (tConApp d ts1) (tConApp d ts2) (RCCon rsig lrs args))
        )
rcoSynthFinite sig cr g (I.RCoApp rco co) =
    bindMaybeDep2 (rcoSynthFinite sig cr g rco) (coSynthFinite sig cr g co) $ \(RCoSynth f1 f2 d1) (CoSynth a1 a2 d2) ->
        let fn :: forall out. End f1 f2 out -> Maybe (SynthKind sig g out)
            fn = repEnd sig lookupEntry (knownSignature cr) g (I.forgetRCo rco) d1
            arg :: forall out. End a1 a2 out -> Maybe (SynthKind sig g out)
            arg = nominalEnd sig lookupEntry (knownSignature cr) g (I.forgetCo co) d2
         in bindMaybeDep2 (applicationKind sig cr g f1 a1 (fn LeftEnd) (arg LeftEnd)) (applicationKind sig cr g f2 a2 (fn RightEnd) (arg RightEnd)) $ \(SynthKind k1 hk1) (SynthKind k2 hk2) ->
                eqKind k1 k2 >>=? \Refl ->
                    Just (RCoSynth (TApp f1 a1) (TApp f2 a2) (RCApp d1 d2 hk1 hk2))
rcoSynthFinite sig cr g (I.RCoFunDom r) =
    rcoSynthFinite sig cr g r >>=? \(RCoSynth t1 t2 d) ->
        someFun t1 >>=? \(SomeFun a1 _ v1) ->
            someFun t2 >>=? \(SomeFun a2 _ v2) ->
                Just (RCoSynth a1 a2 (RCFunDom v1 v2 d))
rcoSynthFinite sig cr g (I.RCoFunInst r e) =
    rcoSynthFinite sig cr g r >>=? \(RCoSynth t1 t2 d) ->
        someFun t1 >>=? \(SomeFun _ b1 v1) ->
            someFun t2 >>=? \(SomeFun a2 b2 v2) ->
                checkFinite sig cr g e a2 >>=? \de ->
                    Just (RCoSynth (instTm b1 (ECastR (I.forgetE e) (RCoSym (RCoFunDom (I.forgetRCo r))))) (instTm b2 (I.forgetE e)) (RCFunInst v1 v2 d de))
rcoSynthFinite sig cr g (I.RCoRCoArrL rco) = rcoSynthFinite sig cr g rco >>=? \(RCoSynth t1 t2 drco) -> rcoArrLSynth t1 t2 drco
rcoSynthFinite sig cr g (I.RCoRCoArrR rco) = rcoSynthFinite sig cr g rco >>=? \(RCoSynth t1 t2 drco) -> rcoArrRSynth t1 t2 drco
rcoSynthFinite sig cr g (I.RCoDom rco) = rcoSynthFinite sig cr g rco >>=? \(RCoSynth t1 t2 d) -> rcoDomSynth t1 t2 d
rcoSynthFinite sig cr g (I.RCoCod rco) = rcoSynthFinite sig cr g rco >>=? \(RCoSynth t1 t2 d) -> rcoCodSynth t1 t2 d
rcoSynthFinite sig cr g (I.RCoInst rco t) = rcoSynthFinite sig cr g rco >>=? \(RCoSynth t1 t2 d) -> rcoInstSynth sig cr g t t1 t2 d
rcoSynthFinite sig cr g (I.RCoInstK rco t) = rcoSynthFinite sig cr g rco >>=? \(RCoSynth t1 t2 d) -> rcoInstKSynth sig cr g (I.forgetRCo rco) t t1 t2 d
rcoSynthFinite sig cr g (I.RCoInstArr rco t) = rcoSynthFinite sig cr g rco >>=? \(RCoSynth t1 t2 d) -> rcoInstArrSynth sig cr g (I.forgetRCo rco) t t1 t2 d
rcoSynthFinite sig cr g (I.RCoPiDom rco) = rcoSynthFinite sig cr g rco >>=? \(RCoSynth t1 t2 d) -> rcoPiDomSynth t1 t2 d
rcoSynthFinite sig cr g (I.RCoInstR rco e) = rcoSynthFinite sig cr g rco >>=? \(RCoSynth t1 t2 d) -> rcoInstRSynth sig cr g (I.forgetRCo rco) e t1 t2 d
rcoSynthFinite sig cr g (I.RCoCoInst rco co) = rcoSynthFinite sig cr g rco >>=? \(RCoSynth t1 t2 d) -> rcoCoInstSynth sig cr g (I.forgetRCo rco) co t1 t2 d
rcoSynthFinite sig cr g (I.RCoRCoInst rco co) = rcoSynthFinite sig cr g rco >>=? \(RCoSynth t1 t2 d) -> rcoRCoInstSynth sig cr g (I.forgetRCo rco) co t1 t2 d
rcoSynthFinite sig cr g (I.RCoField j k xs kos es rco) =
    rcoSynthFinite sig cr g rco >>=? \(RCoSynth t1 t2 d) -> rcoFieldSynth sig cr j k g xs kos es (I.forgetRCo rco) t1 t2 d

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
    foreach (g :: List Entry) (rargs :: List (I.RArg (LocalScope g))) (rs :: List Role) ->
    Maybe (RCoArgsSynth sig g (I.forgetRArgs rargs) rs)
rcoArgsSynth _ _ _ [] _ = Just (RCoArgsSynth [] [] RCoArgsNil)
rcoArgsSynth sig cr g (arg : rargs) roles = case arg of
    I.RANom co -> case roles of
        RNom : rs ->
            bindMaybeDep2
                (coSynthFinite sig cr g co)
                (rcoArgsSynth sig cr g rargs rs)
                (\(CoSynth t1 t2 c) (RCoArgsSynth ts1 ts2 rest) -> Just (RCoArgsSynth (t1 : ts1) (t2 : ts2) (RCoArgsNom c rest)))
        _ -> Nothing
    I.RARep rco -> case roles of
        RRep : rs ->
            bindMaybeDep2
                (rcoSynthFinite sig cr g rco)
                (rcoArgsSynth sig cr g rargs rs)
                (\(RCoSynth t1 t2 r) (RCoArgsSynth ts1 ts2 rest) -> Just (RCoArgsSynth (t1 : ts1) (t2 : ts2) (RCoArgsRep r rest)))
        _ -> Nothing
    I.RAPhant t1 t2 -> case roles of
        RPhant : rs ->
            rcoArgsSynth sig cr g rargs rs >>=? \(RCoArgsSynth ts1 ts2 rest) ->
                Just (RCoArgsSynth (I.forgetTy t1 : ts1) (I.forgetTy t2 : ts2) (RCoArgsPhant rest))
        _ -> Nothing

-- | Domain decomposition of an arrow representational coercion.
rcoDomSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> RCoHas sig g rco t1 t2 -> Maybe (RCoSynth sig g (RCoDom rco))
rcoDomSynth (TArr _ a1 _) (TArr _ a2 _) d = Just (RCoSynth a1 a2 (RCDom d))
rcoDomSynth _ _ _ = Nothing

-- | Codomain decomposition of an arrow representational coercion.
rcoCodSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> RCoHas sig g rco t1 t2 -> Maybe (RCoSynth sig g (RCoCod rco))
rcoCodSynth (TArr _ _ b1) (TArr _ _ b2) d = Just (RCoSynth b1 b2 (RCCod d))
rcoCodSynth _ _ _ = Nothing

-- | Lift a representational equality between well-kinded universal types.
rcoExistsSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (flag :: ExistsFlag) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g scoped t1 t2 ->
    Maybe (RCoSynth sig g (RCoExists flag scoped))
rcoExistsSynth sig cr g flag (TAll (TTm (EMatch Unmatchable)) k1 b1) (TAll (TTm (EMatch Unmatchable)) k2 b2) d =
    bindMaybeDep2
        (checkKind sig cr g (TAll (TTm (EMatch Unmatchable)) k1 b1) KType)
        (checkKind sig cr g (TAll (TTm (EMatch Unmatchable)) k2 b2) KType)
        (\h1 h2 -> Just (RCoSynth (TExists flag k1 b1) (TExists flag k2 b2) (RCExists d h1 h2)))
rcoExistsSynth _ _ _ _ _ _ _ = Nothing

-- | Instantiation of a universal representational coercion.
rcoInstSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (t :: I.Ty (LocalScope g)) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (RCoSynth sig g (RCoInst rco (I.forgetTy t)))
rcoInstSynth sig cr g scoped (TAll _ k1 b1) (TAll _ k2 b2) d =
    eqKind k1 k2 >>=? \Refl ->
        checkFiniteKind sig cr g scoped k1 >>=? \kt ->
            Just (RCoSynth (instTy b1 (I.forgetTy scoped)) (instTy b2 (I.forgetTy scoped)) (RCInst d kt))
rcoInstSynth _ _ _ _ _ _ _ = Nothing

-- | Term-kinded instantiation of a universal representational coercion.
rcoInstKSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (rco :: RCo) (t :: I.Ty (LocalScope g)) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (RCoSynth sig g (RCoInstK rco (I.forgetTy t)))
rcoInstKSynth sig cr g rco scoped (TAll _ (KTy _) b1) (TAll _ (KTy a2) b2) d =
    checkFiniteKind sig cr g scoped (KTy a2) >>=? \kt ->
        Just (RCoSynth (instTy b1 (TTm (ECast (unreflect (I.forgetTy scoped)) (CoSym (CoAllDom rco))))) (instTy b2 (I.forgetTy scoped)) (RCInstK d kt))
rcoInstKSynth _ _ _ _ _ _ _ _ = Nothing

-- | Higher-kinded instantiation of a universal representational coercion.
rcoInstArrSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (rco :: RCo) (t :: I.Ty (LocalScope g)) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (RCoSynth sig g (RCoInstArr rco (I.forgetTy t)))
rcoInstArrSynth sig cr g rco scoped (TAll _ (KFun m1 _ _) b1) (TAll _ (KFun m2 k2a k2b) b2) d =
    checkFiniteKind sig cr g scoped (KFun m2 k2a k2b) >>=? \kt ->
        Just (RCoSynth (instTy b1 (TCast (I.forgetTy scoped) rco)) (instTy b2 (I.forgetTy scoped)) (RCInstArr d kt))
rcoInstArrSynth _ _ _ _ _ _ _ _ = Nothing

-- | Domain decomposition of a dependent function representational coercion.
rcoPiDomSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> RCoHas sig g rco t1 t2 -> Maybe (RCoSynth sig g (RCoPiDom rco))
rcoPiDomSynth (TPi _ a1 _) (TPi _ a2 _) d = Just (RCoSynth a1 a2 (RCPiDom d))
rcoPiDomSynth _ _ _ = Nothing

-- | Instantiation of a dependent function representational coercion.
rcoInstRSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (rco :: RCo) (e :: I.Expr (LocalScope g)) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (RCoSynth sig g (RCoInstR rco (I.forgetE e)))
rcoInstRSynth sig cr g rco scoped (TPi _ _ b1) (TPi _ a2 b2) d =
    checkFinite sig cr g scoped a2 >>=? \de ->
        Just (RCoSynth (instTm b1 (ECastR (I.forgetE scoped) (RCoSym (RCoPiDom rco)))) (instTm b2 (I.forgetE scoped)) (RCInstR d de))
rcoInstRSynth _ _ _ _ _ _ _ _ = Nothing

-- | Instantiation of a coercion-arrow representational coercion.
rcoCoInstSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (rco :: RCo) (co :: I.Co (LocalScope g)) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (RCoSynth sig g (RCoCoInst rco (I.forgetCo co)))
rcoCoInstSynth sig cr g rco scoped (TCoArr _ _ b1) (TCoArr u1 u2 b2) d =
    coSynthFinite sig cr g scoped >>=? \(CoSynth v1 v2 dco) ->
        eqTy u1 v1 >>=? \Refl ->
            eqTy u2 v2 >>=? \Refl ->
                Just
                    ( RCoSynth
                        (instCo b1 (CoTrans (CoCoArrL rco) (CoTrans (I.forgetCo scoped) (CoSym (CoCoArrR rco)))))
                        (instCo b2 (I.forgetCo scoped))
                        (RCCoInst d dco)
                    )
rcoCoInstSynth _ _ _ _ _ _ _ _ = Nothing

rcoRCoInstSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (rco :: RCo) (co :: I.RCo (LocalScope g)) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (RCoSynth sig g (RCoRCoInst rco (I.forgetRCo co)))
rcoRCoInstSynth sig cr g rco scoped (TCoArrR _ _ b1) (TCoArrR u1 u2 b2) d =
    rcoSynthFinite sig cr g scoped >>=? \(RCoSynth v1 v2 dco) ->
        eqTy u1 v1 >>=? \Refl ->
            eqTy u2 v2 >>=? \Refl ->
                Just
                    ( RCoSynth
                        (instRCo b1 (RCoTrans (RCoRCoArrL rco) (RCoTrans (I.forgetRCo scoped) (RCoSym (RCoRCoArrR rco)))))
                        (instRCo b2 (I.forgetRCo scoped))
                        (RCCoInstR d dco)
                    )
rcoRCoInstSynth _ _ _ _ _ _ _ _ = Nothing

-- | The types of a representational field coercion.
rcoFieldSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (j :: Nat) (k :: Nat) (g :: List Entry) (xs :: List (I.Ty (LocalScope g))) (kos :: List (I.RArg (LocalScope g))) (es :: List (I.Expr (LocalScope g))) (rco :: RCo) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (RCoSynth sig g (RCoField j k (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es) rco))
rcoFieldSynth sig cr j k g xs kos es rco t1 t2 drco =
    rcoFieldConSynth sig cr j k g xs kos es rco drco (tConSpine t1) Refl (tConSpine t2) Refl

-- | See 'rcoFieldSynth'.
rcoFieldConSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (j :: Nat) (k :: Nat) (g :: List Entry) (xs :: List (I.Ty (LocalScope g))) (kos :: List (I.RArg (LocalScope g))) (es :: List (I.Expr (LocalScope g))) (rco :: RCo) ->
    RCoHas sig g rco t1 t2 ->
    foreach (sp1 :: ConSpine) ->
    sp1 :~: tConSpine t1 ->
    foreach (sp2 :: ConSpine) ->
    sp2 :~: tConSpine t2 ->
    Maybe (RCoSynth sig g (RCoField j k (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es) rco))
rcoFieldConSynth sig cr j k g xs kos es rco drco (IsConSpine d1 ts1) Refl (IsConSpine d2 ts2) Refl =
    bindDecMaybe (decEqNat d1 d2) $ \Refl ->
        lookupAt sig d1 >>=? \(Found decl ld) ->
            case decl of
                MkDecl ks cs ->
                    lookupAt cs j >>=? \(Found con lc) ->
                        case con of
                            MkCon slots ->
                                checkSameLenKinds ks ts1 >>=? \slK ->
                                    findSlot slots k >>=? \(FoundSlot _ _ sa) ->
                                        checkFiniteSlots sig cr g slots xs kos es (revTys ts1) >>=? \ok ->
                                            isJust (instSlotAt slots k (revTys ts1) (I.forgetTys xs) (I.forgetEs es)) >>=? \(IsJust u1 eq1) ->
                                                isJust
                                                    ( instSlotAt
                                                        slots
                                                        k
                                                        (revTys ts2)
                                                        (pushXsOrdR (slotOrder slots) j rco (I.forgetTys xs) Zero (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es))
                                                        (pushEsOrdR (slotOrder slots) j rco (I.forgetTys xs) Zero (I.forgetRArgs kos) (I.forgetEs es) (I.forgetRArgs kos) (I.forgetEs es))
                                                    )
                                                    >>=? \(IsJust u2 eq2) ->
                                                        Just (RCoSynth u1 u2 (RCField drco Refl Refl ld lc slK sa ok eq1 eq2))
                MkNewDecl _ _ -> Nothing
                MkFamilyDecl _ _ _ -> Nothing
rcoFieldConSynth _ _ _ _ _ _ _ _ _ _ _ _ _ _ = Nothing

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
                    rcoSynthFinite sig (InSignature ws (WithRoles rt rsig)) [] tree >>=? \(RCoSynth t1 t2 d) ->
                        Just (RCoChecked ws rt lr t1 t2 d)
