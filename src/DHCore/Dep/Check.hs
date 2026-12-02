{-# LANGUAGE DependentTypes #-}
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
    CheckRoles (..),
    checkRolesOf (..),
    wfKind (..),
    checkKind (..),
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
    check (..),
    wfSig (..),
    Checked (..),
    checkClosed (..),
) where

import Control.Monad.Chain.Dependent (bindDecMaybe, bindMaybeDep2, (>>=?))
import DHCore.Dep.Ends (coRight, pushEsOrd (..), pushEsOrdR (..), pushXsOrd (..), pushXsOrdR (..), rcoRight)
import DHCore.Dep.Eq
import DHCore.Dep.Fresh (freshDecTy, neqDec)
import DHCore.Dep.Roles (HasLeastRoles (..), LeastRoles (..), inferLeastRoles)
import DHCore.Dep.Sig (galtTy (..), instSlotAt (..), slotOrder (..))
import DHCore.Dep.Step
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import DHCore.Type (decEqNat)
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

The checker splits a retained type with helpers such as 'appHead': a match
on the retained type in an equation refines the type of the derivation
argument.

'CoStep' needs the step of its expression: 'stepOf' computes it with its
derivation, and the checker compares the result with the second
expression of the coercion.
-}

-- | An element of a list, with its position.
data Found (xs :: List a) (i :: Nat) where
    Found :: foreach (x :: a) -> Lookup xs i x -> Found xs i

-- | Look up a position of a list.
lookupAt :: forall a. foreach (xs :: List a) (i :: Nat) -> Maybe (Found xs i)
lookupAt [] _ = Nothing
lookupAt (x : _) Zero = Just (Found x LHere)
lookupAt (_ : xs) (Succ i) = lookupAt xs i >>=? \(Found x p) -> Just (Found x (LThere p))

-- | An entry of a context, with its types relative to the whole context.
data FoundEntry (g :: List Entry) (x :: Nat) where
    FoundEntry :: foreach (en :: Entry) -> LookupEntry g x en -> FoundEntry g x

-- | Look up a position of a context.
lookupEntry :: foreach (g :: List Entry) (x :: Nat) -> Maybe (FoundEntry g x)
lookupEntry [] _ = Nothing
lookupEntry (b : _) Zero = Just (FoundEntry (shiftEntry Zero b) EHere)
lookupEntry (_ : g) (Succ x) = lookupEntry g x >>=? \(FoundEntry en l) -> Just (FoundEntry (shiftEntry Zero en) (EThere l))

-- | Optional role table for checking representational coercions.
data CheckRoles (sig :: Sig) where
    NoRoles :: CheckRoles sig
    WithRoles :: foreach (rt :: RoleTable) -> RolesSig sig rt -> CheckRoles sig

-- | Infer the least sound role table for checking expressions in a well-formed signature.
checkRolesOf :: foreach (sig :: Sig) -> WfSig sig -> CheckRoles sig
checkRolesOf sig ws = case inferLeastRoles sig ws of
    HasLeastRoles rt (MkLeastRoles rsig _) -> WithRoles rt rsig

-- | Check that a kind is well formed in context @g@.
wfKind :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (k :: Kind) -> Maybe (WfKind sig g k)
wfKind _ _ _ KType = Just WfKType
wfKind sig cr g (KTy a) = checkKind sig cr g a KType >>=? \ka -> Just (WfKTy ka)

-- | The derivation of a function at a function type.
data AppHead (sig :: Sig) (g :: List Entry) (f :: Expr) where
    HeadArr :: foreach (a :: Ty) (b :: Ty) -> HasType sig g f (TArr a b) -> AppHead sig g f
    HeadPi :: foreach (a :: Ty) (b :: Ty) -> HasType sig g f (TPi a b) -> AppHead sig g f

-- | See 'AppHead'.
appHead :: foreach (t :: Ty) -> HasType sig g f t -> Maybe (AppHead sig g f)
appHead (TArr a b) df = Just (HeadArr a b df)
appHead (TPi a b) df = Just (HeadPi a b df)
appHead (TVar _) _ = Nothing
appHead (TAll _ _) _ = Nothing
appHead (TCoArr _ _ _) _ = Nothing
appHead (TCon _ _) _ = Nothing
appHead (TPro _ _ _ _) _ = Nothing
appHead (TTm _) _ = Nothing

-- | The derivation of an expression at a universal type.
data AllHead (sig :: Sig) (g :: List Entry) (e :: Expr) where
    AllHead :: foreach (k :: Kind) (b :: Ty) -> HasType sig g e (TAll k b) -> AllHead sig g e

-- | See 'AllHead'.
allHead :: foreach (t :: Ty) -> HasType sig g e t -> Maybe (AllHead sig g e)
allHead (TAll k b) de = Just (AllHead k b de)
allHead (TVar _) _ = Nothing
allHead (TArr _ _) _ = Nothing
allHead (TPi _ _) _ = Nothing
allHead (TCoArr _ _ _) _ = Nothing
allHead (TCon _ _) _ = Nothing
allHead (TPro _ _ _ _) _ = Nothing
allHead (TTm _) _ = Nothing

-- | The derivation of an expression at a coercion function type.
data CoArrHead (sig :: Sig) (g :: List Entry) (e :: Expr) where
    CoArrHead :: foreach (t1 :: Ty) (t2 :: Ty) (b :: Ty) -> HasType sig g e (TCoArr t1 t2 b) -> CoArrHead sig g e

-- | See 'CoArrHead'.
coArrHead :: foreach (t :: Ty) -> HasType sig g e t -> Maybe (CoArrHead sig g e)
coArrHead (TCoArr t1 t2 b) de = Just (CoArrHead t1 t2 b de)
coArrHead (TVar _) _ = Nothing
coArrHead (TArr _ _) _ = Nothing
coArrHead (TAll _ _) _ = Nothing
coArrHead (TPi _ _) _ = Nothing
coArrHead (TCon _ _) _ = Nothing
coArrHead (TPro _ _ _ _) _ = Nothing
coArrHead (TTm _) _ = Nothing

-- | The derivation of an expression at a datatype type.
data ConHead (sig :: Sig) (g :: List Entry) (e :: Expr) where
    ConHead :: foreach (d :: Nat) (ts :: List Ty) -> HasType sig g e (TCon d ts) -> ConHead sig g e

-- | See 'ConHead'.
conHead :: foreach (t :: Ty) -> HasType sig g e t -> Maybe (ConHead sig g e)
conHead (TCon d ts) de = Just (ConHead d ts de)
conHead (TVar _) _ = Nothing
conHead (TArr _ _) _ = Nothing
conHead (TAll _ _) _ = Nothing
conHead (TPi _ _) _ = Nothing
conHead (TCoArr _ _ _) _ = Nothing
conHead (TPro _ _ _ _) _ = Nothing
conHead (TTm _) _ = Nothing

-- | The field types of a telescope, when every slot is a field.
data ConFields (slots :: List Slot) where
    ConFields :: foreach (fs :: List Ty) -> FieldsOf slots fs -> ConFields slots

-- | Check that every slot of a telescope is a field.
fieldsOfCheck :: foreach (slots :: List Slot) -> Maybe (ConFields slots)
fieldsOfCheck [] = Just (ConFields [] FieldsOfNil)
fieldsOfCheck (SField f : slots) = fieldsOfCheck slots >>=? \(ConFields fs fo) -> Just (ConFields (f : fs) (FieldsOfCons fo))
fieldsOfCheck (SEx _ : _) = Nothing
fieldsOfCheck (SEq _ : _) = Nothing
fieldsOfCheck (SRField _ : _) = Nothing

-- | The kind of a promoted constructor.
proKind ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (d :: Nat) (i :: Nat) (ts :: List Ty) (fs :: List Ty) ->
    Maybe (HasKind sig g (TPro d i ts fs) (KTy (TCon d ts)))
proKind sig cr g d i ts fs =
    lookupAt sig d >>=? \(Found decl l) ->
        case decl of
            MkDecl ks cs ->
                lookupAt cs i >>=? \(Found con lc) ->
                    case con of
                        MkCon slots ->
                            fieldsOfCheck slots >>=? \(ConFields fts fo) ->
                                bindMaybeDep2
                                    (checkKArgs sig cr g ts ks [])
                                    (checkKFields sig cr g fs (substParamsList (revTys ts) fts))
                                    (\kts kf -> Just (KPro l kts lc fo kf))
            MkNewDecl _ _ -> Nothing

-- | A type with its synthesized kind.
data SynthKind (sig :: Sig) (g :: List Entry) (t :: Ty) where
    SynthKind :: foreach (k :: Kind) -> HasKind sig g t k -> SynthKind sig g t

-- | Synthesize the kind of a type ('KType' or @KTy a@).
synthKind :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (t :: Ty) -> Maybe (SynthKind sig g t)
synthKind _ _ g (TVar x) =
    lookupEntry g x >>=? \(FoundEntry en l) ->
        case en of
            EType k -> Just (SynthKind k (KVarT l))
            ETypeR a -> Just (SynthKind (KTy a) (KVarTR l))
            ERet a -> Just (SynthKind (KTy a) (KVarR l))
            ETerm a -> Just (SynthKind (KTy a) (KVarO l))
            ECoer _ _ -> Nothing
synthKind sig cr g (TArr a b) =
    bindMaybeDep2
        (checkKind sig cr g a KType)
        (checkKind sig cr g b KType)
        (\ka kb -> Just (SynthKind KType (KArr ka kb)))
synthKind sig cr g (TAll k b) =
    bindMaybeDep2
        (wfKind sig cr g k)
        (checkKind sig cr (EType k : g) b KType)
        (\wk kb -> Just (SynthKind KType (KAll wk kb)))
synthKind sig cr g (TPi a b) =
    bindMaybeDep2
        (checkKind sig cr g a KType)
        (checkKind sig cr (ERet a : g) b KType)
        (\ka kb -> Just (SynthKind KType (KPi ka kb)))
synthKind sig cr g (TCoArr t1 t2 b) =
    synthKind sig cr g t1 >>=? \(SynthKind k k1) ->
        bindMaybeDep2
            (checkKind sig cr g t2 k)
            (checkKind sig cr (ECoer t1 t2 : g) b KType)
            (\k2 kb -> Just (SynthKind KType (KCoArr k1 k2 kb)))
synthKind sig cr g (TCon d ts) =
    lookupAt sig d >>=? \(Found decl l) ->
        case decl of
            MkDecl ks _ -> checkKArgs sig cr g ts ks [] >>=? \ka -> Just (SynthKind KType (KCon l ka))
            MkNewDecl ks _ -> checkKArgs sig cr g ts ks [] >>=? \ka -> Just (SynthKind KType (KNew l ka))
synthKind sig cr g (TPro d i ts fs) = proKind sig cr g d i ts fs >>=? \kt -> Just (SynthKind (KTy (TCon d ts)) kt)
synthKind sig cr g (TTm e) =
    synth sig cr (relCtx g) e >>=? \(Synth a de) ->
        eqTy (reflect e) (TTm e) >>=? \eq ->
            Just (SynthKind (KTy a) (KTm de eq))

-- | Check the kind of a type.
checkKind ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (t :: Ty) (k :: Kind) ->
    Maybe (HasKind sig g t k)
checkKind sig cr g t k =
    synthKind sig cr g t >>=? \(SynthKind k' hk) ->
        eqKind k k' >>=? \Refl -> Just hk

-- | Check the arguments of a datatype against its parameter telescope.
checkKArgs ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (ts :: List Ty) (ks :: List Kind) (env :: List Ty) ->
    Maybe (KArgs sig g ts ks env)
checkKArgs _ _ _ [] [] _ = Just KArgsNil
checkKArgs sig cr g (t : ts) (k : ks) env =
    bindMaybeDep2
        (checkKind sig cr g t (substParamsKind env k))
        (checkKArgs sig cr g ts ks (t : env))
        (\kt ka -> Just (KArgsCons kt ka))
checkKArgs _ _ _ _ _ _ = Nothing

-- | Check the index terms of a promoted constructor against its instantiated field types.
checkKFields ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (fs :: List Ty) (fts :: List Ty) ->
    Maybe (KFields sig g fs fts)
checkKFields _ _ _ [] [] = Just KFieldsNil
checkKFields sig cr g (f : fs) (ft : fts) =
    bindMaybeDep2
        (checkKind sig cr g f (KTy ft))
        (checkKFields sig cr g fs fts)
        (\kf kfs -> Just (KFieldsCons kf kfs))
checkKFields _ _ _ _ _ = Nothing

-- | An expression after one step, with the derivation of the step.
data Stepped (sig :: Sig) (e :: Expr) where
    Stepped :: foreach (e' :: Expr) -> Step sig e e' -> Stepped sig e

-- | Check whether @ECastR v rco@ is a representational-cast value.
castRValOf :: foreach (sig :: Sig) (v :: Expr) (rco :: RCo) -> Maybe (CastRValue sig v rco)
castRValOf _ (ELam _ _) _ = Just (CRVLam LVLam)
castRValOf _ (ELamR _ _) _ = Just (CRVLam LVLamR)
castRValOf _ (ETLam _ _) _ = Just (CRVLam LVTLam)
castRValOf _ (ECoLam _ _ _) _ = Just (CRVLam LVCoLam)
castRValOf sig (ECon d _ _ _ _ _ _) rco = castRValNew d rco (rcoRight sig rco) Refl
castRValOf _ (EVar _) _ = Nothing
castRValOf _ (EApp _ _) _ = Nothing
castRValOf _ (ETApp _ _) _ = Nothing
castRValOf _ (ECoApp _ _) _ = Nothing
castRValOf _ (ECast _ _) _ = Nothing
castRValOf _ (ECastR _ _) _ = Nothing
castRValOf _ (ECase _ _ _) _ = Nothing
castRValOf _ (ECaseR _ _ _ _ _) _ = Nothing
castRValOf _ (ELet _ _ _) _ = Nothing
castRValOf _ (EFix _ _) _ = Nothing
castRValOf _ (ETy _) _ = Nothing
castRValOf _ (EAbsurd _ _) _ = Nothing

-- | See 'castRValOf'.
castRValNew ::
    forall sig j ts ord xs kos es.
    foreach (d :: Nat) (rco :: RCo) (m :: Maybe Ty) ->
    m :~: rcoRight sig rco ->
    Maybe (CastRValue sig (ECon d j ts ord xs kos es) rco)
castRValNew d _ (Just (TCon d' _)) Refl = neqDec d d' >>=? \neq -> Just (CRVNew neq Refl)
castRValNew _ _ _ _ = Nothing

{- | The step of an expression, if it takes one. It needs no types; the
checker uses it for 'CoStep'.
-}
stepOf :: foreach (sig :: Sig) (e :: Expr) -> Maybe (Stepped sig e)
stepOf _ (EApp (ELam _ b) x) = Just (Stepped (substE Zero (termRepl x) b) SBeta)
stepOf _ (EApp (ELamR _ b) x) = Just (Stepped (substE Zero (termRepl x) b) SBetaR)
stepOf _ (EApp (ECastR (ELam a b) rco) x) =
    Just (Stepped (ECastR (EApp (ELam a b) (ECastR x (RCoSym (RCoDom rco)))) (RCoCod rco)) SPushRApp)
stepOf _ (EApp (ECastR (ELamR a b) rco) x) =
    Just (Stepped (ECastR (EApp (ELamR a b) (ECastR x (RCoSym (RCoPiDom rco)))) (RCoInstR rco x)) SPushRAppR)
stepOf sig (EApp f x) = stepOf sig f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' x) (SAppL st))
stepOf _ (ETApp (ETLam _ b) t) = Just (Stepped (substE Zero (typeRepl t) b) STBeta)
stepOf _ (ETApp (ECastR (ETLam KType b) rco) t) =
    Just (Stepped (ECastR (ETApp (ETLam KType b) t) (RCoInst rco t)) SPushRTApp)
stepOf _ (ETApp (ECastR (ETLam (KTy a) b) rco) t) =
    Just (Stepped (ECastR (ETApp (ETLam (KTy a) b) (TTm (ECast (unreflect t) (CoSym (CoAllDom rco))))) (RCoInstK rco t)) SPushRTAppK)
stepOf sig (ETApp e t) = stepOf sig e >>=? \(Stepped e' st) -> Just (Stepped (ETApp e' t) (STAppL st))
stepOf _ (ECoApp (ECoLam _ _ b) co) = Just (Stepped (substE Zero (coerRepl co) b) SCoBeta)
stepOf _ (ECoApp (ECastR (ECoLam t1 t2 b) rco) co) =
    Just
        ( Stepped
            (ECastR (ECoApp (ECoLam t1 t2 b) (CoTrans (CoCoArrL rco) (CoTrans co (CoSym (CoCoArrR rco))))) (RCoCoInst rco co))
            SPushRCoApp
        )
stepOf sig (ECoApp f co) = stepOf sig f >>=? \(Stepped f' st) -> Just (Stepped (ECoApp f' co) (SCoAppL st))
stepOf _ (ECast (ELam a b) co) = Just (Stepped (ECastR (ELam a b) (RCoSub co)) (SCastLam LVLam))
stepOf _ (ECast (ELamR a b) co) = Just (Stepped (ECastR (ELamR a b) (RCoSub co)) (SCastLam LVLamR))
stepOf _ (ECast (ETLam k b) co) = Just (Stepped (ECastR (ETLam k b) (RCoSub co)) (SCastLam LVTLam))
stepOf _ (ECast (ECoLam t1 t2 b) co) = Just (Stepped (ECastR (ECoLam t1 t2 b) (RCoSub co)) (SCastLam LVCoLam))
stepOf sig (ECast (ECastR v rco) co) = case castRValOf sig v rco of
    Just crv -> Just (Stepped (ECastR v (RCoTrans rco (RCoSub co))) (SCastNomR crv))
    Nothing -> stepOf sig (ECastR v rco) >>=? \(Stepped e' st) -> Just (Stepped (ECast e' co) (SCastCong st))
stepOf sig (ECast (ECon d j _ ord xs kos es) co) = pushOf sig d j ord xs kos es co (coRight sig co) Refl
stepOf sig (ECast e co) = stepOf sig e >>=? \(Stepped e' st) -> Just (Stepped (ECast e' co) (SCastCong st))
stepOf sig (ECastR (ECon d j _ ord xs kos es) rco) = pushROf sig d j ord xs kos es rco (rcoRight sig rco) Refl
stepOf sig (ECastR (ECastR v r1) r2) = case castRValOf sig v r1 of
    Just crv -> Just (Stepped (ECastR v (RCoTrans r1 r2)) (SCastRTrans crv))
    Nothing -> stepOf sig (ECastR v r1) >>=? \(Stepped e' st) -> Just (Stepped (ECastR e' r2) (SCastRCong st))
stepOf sig (ECastR e rco) = stepOf sig e >>=? \(Stepped e' st) -> Just (Stepped (ECastR e' rco) (SCastRCong st))
stepOf _ (ECase (ECon _ i _ ord xs kos es) _ alts) =
    lookupAt alts i >>=? \(Found alt la) -> Just (Stepped (applyOrd ord alt xs kos es) (SCase la))
stepOf sig (ECase e r alts) = stepOf sig e >>=? \(Stepped e' st) -> Just (Stepped (ECase e' r alts) (SCaseScrut st))
stepOf _ (ECaseR _ (ECon _ j _ ord [] [] es) co _ alts) =
    lookupAt alts j >>=? \(Found alt la) -> Just (Stepped (ECoApp (applyOrd ord alt [] [] es) co) (SCaseR la))
stepOf sig (ECaseR i e co r alts) =
    stepOf sig e >>=? \(Stepped e' st) -> Just (Stepped (ECaseR i e' (CoTrans co (CoStep e e')) r alts) (SCaseRScrut st))
stepOf _ (ELet _ e b) = Just (Stepped (substE Zero (termRepl e) b) SLet)
stepOf _ (EFix a e) = Just (Stepped (substE Zero (termRepl (EFix a e)) e) SFix)
stepOf _ (EVar _) = Nothing
stepOf _ (ELam _ _) = Nothing
stepOf _ (ELamR _ _) = Nothing
stepOf _ (ETLam _ _) = Nothing
stepOf _ (ECoLam _ _ _) = Nothing
stepOf _ (ECon _ _ _ _ _ _ _) = Nothing
stepOf _ (ETy _) = Nothing
stepOf _ (EAbsurd _ _) = Nothing

{- | The push of a cast into a constructor, at the computed right type @r@ of
the coercion.
-}
pushOf ::
    forall ts.
    foreach (sig :: Sig) (d :: Nat) (j :: Nat) (ord :: List SlotTag) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (co :: Co) (r :: Maybe Ty) ->
    r :~: coRight sig co ->
    Maybe (Stepped sig (ECast (ECon d j ts ord xs kos es) co))
pushOf _ d j ord xs kos es co (Just t) eq = pushTo d j ord xs kos es co t eq
pushOf _ _ _ _ _ _ _ _ Nothing _ = Nothing

-- | See 'pushOf'.
pushTo ::
    forall sig ts.
    foreach (d :: Nat) (j :: Nat) (ord :: List SlotTag) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (co :: Co) (t :: Ty) ->
    Just t :~: coRight sig co ->
    Maybe (Stepped sig (ECast (ECon d j ts ord xs kos es) co))
pushTo d j ord xs kos es co (TCon d' ts') Refl =
    bindDecMaybe (decEqNat d d') $ \Refl ->
        Just
            ( Stepped
                (ECon d j ts' ord (pushXsOrd ord j co xs Zero xs kos es) (pushKosOrd ord j co xs Zero kos es kos es) (pushEsOrd ord j co xs Zero kos es kos es))
                (SPush Refl)
            )
pushTo _ _ _ _ _ _ _ (TVar _) _ = Nothing
pushTo _ _ _ _ _ _ _ (TArr _ _) _ = Nothing
pushTo _ _ _ _ _ _ _ (TAll _ _) _ = Nothing
pushTo _ _ _ _ _ _ _ (TPi _ _) _ = Nothing
pushTo _ _ _ _ _ _ _ (TCoArr _ _ _) _ = Nothing
pushTo _ _ _ _ _ _ _ (TPro _ _ _ _) _ = Nothing
pushTo _ _ _ _ _ _ _ (TTm _) _ = Nothing

-- | The push of a representational cast into a constructor.
pushROf ::
    forall ts.
    foreach (sig :: Sig) (d :: Nat) (j :: Nat) (ord :: List SlotTag) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (rco :: RCo) (r :: Maybe Ty) ->
    r :~: rcoRight sig rco ->
    Maybe (Stepped sig (ECastR (ECon d j ts ord xs kos es) rco))
pushROf _ d j ord xs kos es rco (Just t) eq = pushRTo d j ord xs kos es rco t eq
pushROf _ _ _ _ _ _ _ _ Nothing _ = Nothing

-- | See 'pushROf'.
pushRTo ::
    forall sig ts.
    foreach (d :: Nat) (j :: Nat) (ord :: List SlotTag) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (rco :: RCo) (t :: Ty) ->
    Just t :~: rcoRight sig rco ->
    Maybe (Stepped sig (ECastR (ECon d j ts ord xs kos es) rco))
pushRTo d j ord xs kos es rco (TCon d' ts') Refl =
    bindDecMaybe (decEqNat d d') $ \Refl ->
        Just
            ( Stepped
                (ECon d j ts' ord (pushXsOrdR ord j rco xs Zero xs kos es) (pushKosOrdR ord j rco xs Zero kos es kos es) (pushEsOrdR ord j rco xs Zero kos es kos es))
                (SPushRCon Refl)
            )
pushRTo _ _ _ _ _ _ _ (TVar _) _ = Nothing
pushRTo _ _ _ _ _ _ _ (TArr _ _) _ = Nothing
pushRTo _ _ _ _ _ _ _ (TAll _ _) _ = Nothing
pushRTo _ _ _ _ _ _ _ (TPi _ _) _ = Nothing
pushRTo _ _ _ _ _ _ _ (TCoArr _ _ _) _ = Nothing
pushRTo _ _ _ _ _ _ _ (TPro _ _ _ _) _ = Nothing
pushRTo _ _ _ _ _ _ _ (TTm _) _ = Nothing

-- | A coercion with its two types.
data CoSynth (sig :: Sig) (g :: List Entry) (co :: Co) where
    CoSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> CoHas sig g co t1 t2 -> CoSynth sig g co

-- | Synthesize the two types of a coercion.
coSynth :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (co :: Co) -> Maybe (CoSynth sig g co)
coSynth _ _ _ (CoRefl t) = Just (CoSynth t t CRefl)
coSynth sig cr g (CoSym co) = coSynth sig cr g co >>=? \(CoSynth t1 t2 k) -> Just (CoSynth t2 t1 (CSym k))
coSynth sig cr g (CoTrans co1 co2) =
    bindMaybeDep2
        (coSynth sig cr g co1)
        (coSynth sig cr g co2)
        (\(CoSynth t1 t2 k1) (CoSynth u1 u2 k2) -> eqTy t2 u1 >>=? \Refl -> Just (CoSynth t1 u2 (CTrans k1 k2)))
coSynth _ _ g (CoVar x) =
    lookupEntry g x >>=? \(FoundEntry en l) ->
        case en of
            ECoer t1 t2 -> Just (CoSynth t1 t2 (CVar l))
            EType _ -> Nothing
            ETerm _ -> Nothing
            ERet _ -> Nothing
            ETypeR _ -> Nothing
coSynth sig cr g (CoCon d kos) =
    coArgsSynth sig cr g kos >>=? \(CoArgsSynth ts1 ts2 ks) -> Just (CoSynth (TCon d ts1) (TCon d ts2) (CCon ks))
coSynth sig cr g (CoPro d i ts kos) =
    coArgsSynth sig cr g kos >>=? \(CoArgsSynth fs1 fs2 ks) -> Just (CoSynth (TPro d i ts fs1) (TPro d i ts fs2) (CPro ks))
coSynth sig cr g (CoStep e e') =
    stepOf sig e >>=? \(Stepped e'' st) ->
        eqE e'' e' >>=? \Refl ->
            synth sig cr (relCtx g) e' >>=? \(Synth _ de) ->
                Just (CoSynth (TTm e) (reflect e') (CStep st de))
coSynth sig cr g (CoNth k co) = coSynth sig cr g co >>=? \(CoSynth t1 t2 dco) -> nthSynth k t1 t2 dco
coSynth sig cr g (CoCall f kos) =
    coArgsSynth sig cr g kos >>=? \(CoArgsSynth ts1 ts2 ks) ->
        Just (CoSynth (reflect (applyArgs f (unreflects ts1))) (reflect (applyArgs f (unreflects ts2))) (CCall ks))
coSynth sig cr g (CoArr c1 c2) =
    bindMaybeDep2
        (coSynth sig cr g c1)
        (coSynth sig cr g c2)
        (\(CoSynth a1 a2 d1) (CoSynth b1 b2 d2) -> Just (CoSynth (TArr a1 b1) (TArr a2 b2) (CArr d1 d2)))
coSynth sig cr g (CoAll k co) =
    bindMaybeDep2
        (wfKind sig cr g k)
        (coSynth sig cr (EType k : g) co)
        (\wk (CoSynth b1 b2 d) -> Just (CoSynth (TAll k b1) (TAll k b2) (CAll wk d)))
coSynth sig cr g (CoPi a co) =
    bindMaybeDep2
        (checkKind sig cr g a KType)
        (coSynth sig cr (ERet a : g) co)
        (\ka (CoSynth b1 b2 d) -> Just (CoSynth (TPi a b1) (TPi a b2) (CPi ka d)))
coSynth sig cr g (CoDom co) = coSynth sig cr g co >>=? \(CoSynth t1 t2 d) -> coDomSynth t1 t2 d
coSynth sig cr g (CoCod co) = coSynth sig cr g co >>=? \(CoSynth t1 t2 d) -> coCodSynth t1 t2 d
coSynth sig cr g (CoInst co t) = coSynth sig cr g co >>=? \(CoSynth t1 t2 d) -> coInstSynth sig cr g t t1 t2 d
coSynth sig cr g (CoField j k xs kos es co) =
    coSynth sig cr g co >>=? \(CoSynth t1 t2 dco) -> fieldSynth sig cr j k xs kos es co g t1 t2 dco
coSynth sig cr g (CoFieldR j k xs kos es rco) =
    rcoSynth sig cr g rco >>=? \(RCoSynth t1 t2 drco) -> fieldRSynth sig cr j k xs kos es rco g t1 t2 drco
coSynth sig cr g (CoCoArrL rco) = rcoSynth sig cr g rco >>=? \(RCoSynth t1 t2 drco) -> coArrLSynth t1 t2 drco
coSynth sig cr g (CoCoArrR rco) = rcoSynth sig cr g rco >>=? \(RCoSynth t1 t2 drco) -> coArrRSynth t1 t2 drco
coSynth sig cr g (CoAllDom rco) = rcoSynth sig cr g rco >>=? \(RCoSynth t1 t2 drco) -> allDomSynth t1 t2 drco

-- | Domain decomposition of a nominal arrow coercion.
coDomSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> CoHas sig g co t1 t2 -> Maybe (CoSynth sig g (CoDom co))
coDomSynth (TArr a1 _) (TArr a2 _) d = Just (CoSynth a1 a2 (CDom d))
coDomSynth _ _ _ = Nothing

-- | Codomain decomposition of a nominal arrow coercion.
coCodSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> CoHas sig g co t1 t2 -> Maybe (CoSynth sig g (CoCod co))
coCodSynth (TArr _ b1) (TArr _ b2) d = Just (CoSynth b1 b2 (CCod d))
coCodSynth _ _ _ = Nothing

-- | Instantiation of a nominal universal coercion.
coInstSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (t :: Ty) (t1 :: Ty) (t2 :: Ty) ->
    CoHas sig g co t1 t2 ->
    Maybe (CoSynth sig g (CoInst co t))
coInstSynth sig cr g t (TAll k1 b1) (TAll k2 b2) d =
    eqKind k1 k2 >>=? \Refl ->
        checkKind sig cr g t k1 >>=? \kt ->
            Just (CoSynth (instTy b1 t) (instTy b2 t) (CInst d kt))
coInstSynth _ _ _ _ _ _ _ = Nothing

-- | The types of a decomposition: the arguments at a position.
nthSynth :: foreach (k :: Nat) (t1 :: Ty) (t2 :: Ty) -> CoHas sig g co t1 t2 -> Maybe (CoSynth sig g (CoNth k co))
nthSynth k (TCon _ ts1) (TCon _ ts2) dco =
    bindMaybeDep2
        (lookupAt ts1 k)
        (lookupAt ts2 k)
        (\(Found u1 l1) (Found u2 l2) -> Just (CoSynth u1 u2 (CNthCon dco l1 l2)))
nthSynth k (TPro _ _ _ fs1) (TPro _ _ _ fs2) dco =
    bindMaybeDep2
        (lookupAt fs1 k)
        (lookupAt fs2 k)
        (\(Found u1 l1) (Found u2 l2) -> Just (CoSynth u1 u2 (CNthPro dco l1 l2)))
nthSynth _ _ _ _ = Nothing

-- | A looked-up slot type at position @k@, with its 'SlotAt' witness.
data FoundSlot (slots :: List Slot) (k :: Nat) where
    FoundSlot :: foreach (f :: Ty) (r :: Role) -> SlotAt slots k f r -> FoundSlot slots k

-- | Locate slot type @k@ in a constructor telescope.
findSlot :: foreach (slots :: List Slot) (k :: Nat) -> Maybe (FoundSlot slots k)
findSlot [] _ = Nothing
findSlot (SEx KType : slots) k = findSlot slots k >>=? \(FoundSlot f r sa) -> Just (FoundSlot f r (SAExTThere sa))
findSlot (SEx (KTy f) : _) Zero = Just (FoundSlot f RNom SAExKHere)
findSlot (SEx (KTy _) : slots) (Succ k) = findSlot slots k >>=? \(FoundSlot f r sa) -> Just (FoundSlot f r (SAExKThere sa))
findSlot (SEq (MkEqn l _) : _) Zero = Just (FoundSlot l RNom SAEqL)
findSlot (SEq (MkEqn _ rt) : _) (Succ Zero) = Just (FoundSlot rt RNom SAEqR)
findSlot (SEq (MkEqn _ _) : slots) (Succ (Succ k)) = findSlot slots k >>=? \(FoundSlot f r sa) -> Just (FoundSlot f r (SAEqThere sa))
findSlot (SField f : _) Zero = Just (FoundSlot f RRep SAFieldHere)
findSlot (SField _ : slots) (Succ k) = findSlot slots k >>=? \(FoundSlot f r sa) -> Just (FoundSlot f r (SAFieldThere sa))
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
    foreach (j :: Nat) (k :: Nat) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (co :: Co) (g :: List Entry) (t1 :: Ty) (t2 :: Ty) ->
    CoHas sig g co t1 t2 ->
    Maybe (CoSynth sig g (CoField j k xs kos es co))
fieldSynth sig cr j k xs kos es co g (TCon d1 ts1) (TCon d2 ts2) dco =
    bindDecMaybe (decEqNat d1 d2) $ \Refl ->
        lookupAt sig d1 >>=? \(Found decl ld) ->
            case decl of
                MkDecl _ cs ->
                    lookupAt cs j >>=? \(Found con lc) ->
                        case con of
                            MkCon slots ->
                                findSlot slots k >>=? \(FoundSlot f _ sa) ->
                                    noTmDec f >>=? \nt ->
                                        checkSlots sig cr g slots xs kos es (revTys ts1) >>=? \ok ->
                                            isJust (instSlotAt slots k (revTys ts1) xs es) >>=? \(IsJust u1 eq1) ->
                                                isJust
                                                    ( instSlotAt
                                                        slots
                                                        k
                                                        (revTys ts2)
                                                        (pushXsOrd (slotOrder slots) j co xs Zero xs kos es)
                                                        (pushEsOrd (slotOrder slots) j co xs Zero kos es kos es)
                                                    )
                                                    >>=? \(IsJust u2 eq2) ->
                                                        Just (CoSynth u1 u2 (CField dco ld lc sa nt ok eq1 eq2))
                MkNewDecl _ _ -> Nothing
fieldSynth _ _ _ _ _ _ _ _ _ _ _ _ = Nothing

-- | The types of a nominal slot coercion extracted from a representational coercion.
fieldRSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (j :: Nat) (k :: Nat) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (rco :: RCo) (g :: List Entry) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (CoSynth sig g (CoFieldR j k xs kos es rco))
fieldRSynth sig cr j k xs kos es rco g (TCon d1 ts1) (TCon d2 ts2) drco =
    bindDecMaybe (decEqNat d1 d2) $ \Refl ->
        lookupAt sig d1 >>=? \(Found decl ld) ->
            case decl of
                MkDecl _ cs ->
                    lookupAt cs j >>=? \(Found con lc) ->
                        case con of
                            MkCon slots ->
                                findSlot slots k >>=? \(FoundSlot f r sa) ->
                                    case r of
                                        RNom ->
                                            noTmDec f >>=? \nt ->
                                                checkSlots sig cr g slots xs kos es (revTys ts1) >>=? \ok ->
                                                    isJust (instSlotAt slots k (revTys ts1) xs es) >>=? \(IsJust u1 eq1) ->
                                                        isJust
                                                            ( instSlotAt
                                                                slots
                                                                k
                                                                (revTys ts2)
                                                                (pushXsOrdR (slotOrder slots) j rco xs Zero xs kos es)
                                                                (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es)
                                                            )
                                                            >>=? \(IsJust u2 eq2) ->
                                                                Just (CoSynth u1 u2 (CFieldR drco ld lc sa nt ok eq1 eq2))
                                        RRep -> Nothing
                                        RPhant -> Nothing
                MkNewDecl _ _ -> Nothing
fieldRSynth _ _ _ _ _ _ _ _ _ _ _ _ = Nothing

-- | Left nominal endpoint decomposition of a coercion-arrow representational coercion.
coArrLSynth ::
    foreach (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (CoSynth sig g (CoCoArrL rco))
coArrLSynth (TCoArr a1 _ _) (TCoArr b1 _ _) drco = Just (CoSynth a1 b1 (CCoArrL drco))
coArrLSynth _ _ _ = Nothing

-- | Right nominal endpoint decomposition of a coercion-arrow representational coercion.
coArrRSynth ::
    foreach (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (CoSynth sig g (CoCoArrR rco))
coArrRSynth (TCoArr _ a2 _) (TCoArr _ b2 _) drco = Just (CoSynth a2 b2 (CCoArrR drco))
coArrRSynth _ _ _ = Nothing

-- | Nominal domain decomposition of a term-kinded universal representational coercion.
allDomSynth ::
    foreach (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (CoSynth sig g (CoAllDom rco))
allDomSynth (TAll (KTy a1) _) (TAll (KTy a2) _) drco = Just (CoSynth a1 a2 (CAllDom drco))
allDomSynth _ _ _ = Nothing

-- | A list of coercions with their types.
data CoArgsSynth (sig :: Sig) (g :: List Entry) (kos :: List Co) where
    CoArgsSynth :: foreach (ts1 :: List Ty) (ts2 :: List Ty) -> CoArgs sig g kos ts1 ts2 -> CoArgsSynth sig g kos

-- | 'coSynth' on each coercion of a list.
coArgsSynth :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (kos :: List Co) -> Maybe (CoArgsSynth sig g kos)
coArgsSynth _ _ _ [] = Just (CoArgsSynth [] [] CoArgsNil)
coArgsSynth sig cr g (co : kos) =
    bindMaybeDep2
        (coSynth sig cr g co)
        (coArgsSynth sig cr g kos)
        (\(CoSynth t1 t2 k) (CoArgsSynth ts1 ts2 ks) -> Just (CoArgsSynth (t1 : ts1) (t2 : ts2) (CoArgsCons k ks)))

-- | Decide that a kind contains no 'TTm'.
noTmKindDec :: foreach (k :: Kind) -> Maybe (NoTmKind k)
noTmKindDec KType = Just NoTmKType
noTmKindDec (KTy a) = noTmDec a >>=? \na -> Just (NoTmKTy na)

-- | Decide that a type contains no 'TTm'.
noTmDec :: foreach (t :: Ty) -> Maybe (NoTmTy t)
noTmDec (TVar _) = Just NoTmVar
noTmDec (TArr a b) = bindMaybeDep2 (noTmDec a) (noTmDec b) (\na nb -> Just (NoTmArr na nb))
noTmDec (TAll k b) = bindMaybeDep2 (noTmKindDec k) (noTmDec b) (\nk nb -> Just (NoTmAll nk nb))
noTmDec (TPi a b) = bindMaybeDep2 (noTmDec a) (noTmDec b) (\na nb -> Just (NoTmPi na nb))
noTmDec (TCoArr t1 t2 b) =
    bindMaybeDep2 (noTmDec t1) (noTmDec t2) $ \n1 n2 ->
        noTmDec b >>=? \nb -> Just (NoTmCoArr n1 n2 nb)
noTmDec (TCon _ us) = noTmTysDec us >>=? \nus -> Just (NoTmCon nus)
noTmDec (TPro _ _ ts fs) = bindMaybeDep2 (noTmTysDec ts) (noTmTysDec fs) (\nts nfs -> Just (NoTmPro nts nfs))
noTmDec (TTm _) = Nothing

-- | 'noTmDec' on each type of a list.
noTmTysDec :: foreach (us :: List Ty) -> Maybe (NoTmTys us)
noTmTysDec [] = Just NoTmNil
noTmTysDec (u : us) = bindMaybeDep2 (noTmDec u) (noTmTysDec us) (\nu nus -> Just (NoTmCons nu nus))

-- | A type with a derivation.
data Synth (sig :: Sig) (g :: List Entry) (e :: Expr) where
    Synth :: foreach (a :: Ty) -> HasType sig g e a -> Synth sig g e

-- | Synthesize the type of an expression.
synth :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (e :: Expr) -> Maybe (Synth sig g e)
synth _ _ g (EVar x) =
    lookupEntry g x >>=? \(FoundEntry en l) ->
        case en of
            ETerm a -> Just (Synth a (TyVar l))
            ERet a -> Just (Synth a (TyVarR l))
            ETypeR a -> Just (Synth a (TyVarTR l))
            EType _ -> Nothing
            ECoer _ _ -> Nothing
synth sig cr g (ELam a body) =
    bindMaybeDep2 (checkKind sig cr g a KType) (synth sig cr (ETerm a : g) body) $ \ka (Synth b db) ->
        freshDecTy Zero b >>=? \fr ->
            Just (Synth (TArr a (lowerTy b)) (TyLam ka db fr))
synth sig cr g (ELamR a body) = lamR sig cr g a body
synth sig cr g (EApp f e) =
    synth sig cr g f >>=? \(Synth tf df0) ->
        appHead tf df0 >>=? \ah ->
            case ah of
                HeadArr a b df -> check sig cr g e a >>=? \de -> Just (Synth b (TyApp df de))
                HeadPi a b df -> check sig cr g e a >>=? \de -> Just (Synth (instTm b e) (TyAppR df de))
synth sig cr g (ETLam k body) =
    bindMaybeDep2
        (wfKind sig cr g k)
        (synth sig cr (EType k : g) body)
        (\wk (Synth b db) -> Just (Synth (TAll k b) (TyTLam wk db)))
synth sig cr g (ETApp e t) =
    synth sig cr g e >>=? \(Synth te de0) ->
        allHead te de0 >>=? \(AllHead k b de) ->
            checkKind sig cr g t k >>=? \kt ->
                Just (Synth (instTy b t) (TyTApp de kt))
synth sig cr g (ECoLam t1 t2 body) =
    synthKind sig cr g t1 >>=? \(SynthKind k k1) ->
        bindMaybeDep2
            (checkKind sig cr g t2 k)
            (synth sig cr (ECoer t1 t2 : g) body)
            (\k2 (Synth b db) -> Just (Synth (TCoArr t1 t2 b) (TyCoLam k1 k2 db)))
synth sig cr g (ECoApp f co) =
    synth sig cr g f >>=? \(Synth tf df0) ->
        coArrHead tf df0 >>=? \(CoArrHead t1 t2 b df) ->
            coSynth sig cr g co >>=? \(CoSynth u1 u2 dco) ->
                eqTy t1 u1 >>=? \Refl ->
                    eqTy t2 u2 >>=? \Refl ->
                        Just (Synth (instCo b co) (TyCoApp df dco))
synth sig cr g (ECast e co) =
    bindMaybeDep2 (synth sig cr g e) (coSynth sig cr g co) $ \(Synth t1 de) (CoSynth u1 u2 dco) ->
        eqTy t1 u1 >>=? \Refl ->
            checkKind sig cr g u2 KType >>=? \k2 ->
                Just (Synth u2 (TyCast de dco k2))
synth sig cr g (ECastR e rco) =
    bindMaybeDep2 (synth sig cr g e) (rcoSynth sig cr g rco) $ \(Synth t1 de) (RCoSynth u1 u2 drco) ->
        eqTy t1 u1 >>=? \Refl ->
            checkKind sig cr g u2 KType >>=? \k2 ->
                Just (Synth u2 (TyCastR de drco k2))
synth sig cr g (ECon d i ts ord xs kos es) =
    lookupAt sig d >>=? \(Found decl l) ->
        case decl of
            MkDecl ks cs ->
                lookupAt cs i >>=? \(Found con lc) ->
                    case con of
                        MkCon slots ->
                            bindMaybeDep2 (checkKArgs sig cr g ts ks []) (checkSlots sig cr g slots xs kos es (revTys ts)) $ \ka slotsOk ->
                                eqTags ord (slotOrder slots) >>=? \Refl ->
                                    Just (Synth (TCon d ts) (TyCon l lc ka slotsOk))
            MkNewDecl _ _ -> Nothing
synth sig cr g (ECase e r alts) =
    synth sig cr g e >>=? \(Synth te de0) ->
        conHead te de0 >>=? \(ConHead d ts de) ->
            lookupAt sig d >>=? \(Found decl l) ->
                case decl of
                    MkDecl ks cs ->
                        bindMaybeDep2 (checkKArgs sig cr g ts ks []) (checkKind sig cr g r KType) $ \ka kr ->
                            checkAlts sig cr g alts cs ts r >>=? \ok ->
                                Just (Synth r (TyCase de l ka kr ok))
                    MkNewDecl _ _ -> Nothing
synth sig cr g (ECaseR i e co r alts) =
    synth sig cr g e >>=? \(Synth te de0) ->
        conHead te de0 >>=? \(ConHead d ts de) ->
            lookupAt sig d >>=? \(Found decl l) ->
                case decl of
                    MkDecl ks cs ->
                        bindMaybeDep2 (checkKArgs sig cr g ts ks []) (checkKind sig cr g i (KTy (TCon d ts))) $ \ka ki ->
                            coSynth sig cr g co >>=? \(CoSynth u1 u2 dco) ->
                                eqTy u1 i >>=? \Refl ->
                                    eqTy u2 (reflect e) >>=? \Refl ->
                                        bindMaybeDep2
                                            (checkKind sig cr g r KType)
                                            (checkAltsR sig cr g alts cs ts i d Zero r)
                                            (\kr ok -> Just (Synth r (TyCaseR de ki dco l ka kr ok)))
                    MkNewDecl _ _ -> Nothing
synth sig cr g (ELet a e b) =
    bindMaybeDep2 (checkKind sig cr g a KType) (check sig cr g e a) $ \ka de ->
        synth sig cr (ETerm a : g) b >>=? \(Synth r db) ->
            freshDecTy Zero r >>=? \fr ->
                Just (Synth (lowerTy r) (TyLet ka de db fr))
synth sig cr g (EFix a e) =
    bindMaybeDep2
        (checkKind sig cr g a KType)
        (check sig cr (ETerm a : g) e (shiftTy Zero a))
        (\ka de -> Just (Synth a (TyFix ka de)))
synth sig cr g (EAbsurd r co) =
    coSynth sig cr g co >>=? \(CoSynth t1 t2 dco) ->
        bindMaybeDep2
            (apartDec t1 t2)
            (checkKind sig cr g r KType)
            (\ap kr -> Just (Synth r (TyAbsurd dco ap kr)))
synth _ _ _ (ETy _) = Nothing

-- | Synthesize the type of a retained lambda. Its binder has kind 'KType'.
lamR :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (a :: Ty) (body :: Expr) -> Maybe (Synth sig g (ELamR a body))
lamR sig cr g a body =
    bindMaybeDep2
        (checkKind sig cr g a KType)
        (synth sig cr (ERet a : g) body)
        (\ka (Synth b db) -> Just (Synth (TPi a b) (TyLamR ka db)))

-- | Check an expression against a type.
check :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (e :: Expr) (a :: Ty) -> Maybe (HasType sig g e a)
check sig cr g e a =
    synth sig cr g e >>=? \(Synth a' d) ->
        eqTy a a' >>=? \Refl -> Just d

-- | Check the alternatives of an ordinary match.
checkAlts ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (r :: Ty) ->
    Maybe (AltsOk sig g alts cs ts r)
checkAlts _ _ _ [] [] _ _ = Just AltsNil
checkAlts sig cr g (alt : alts) (con : cs) ts r = case con of
    MkCon slots ->
        bindMaybeDep2
            (check sig cr g alt (galtTy slots (revTys ts) r))
            (checkAlts sig cr g alts cs ts r)
            (\d ds -> Just (AltsCons d ds))
checkAlts _ _ _ _ _ _ _ = Nothing

-- | Check the alternatives of a retained match, from constructor @j@ on.
checkAltsR ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) ->
    foreach (i :: Ty) (d :: Nat) (j :: Nat) (r :: Ty) ->
    Maybe (AltsROk sig g alts cs ts i d j r)
checkAltsR _ _ _ [] [] _ _ _ _ _ = Just AltsRNil
checkAltsR sig cr g (alt : alts) (con : cs) ts i d j r = case con of
    MkCon slots ->
        fieldsOfCheck slots >>=? \(ConFields fs fo) ->
            bindMaybeDep2
                (check sig cr g alt (altTy fs i d j ts r []))
                (checkAltsR sig cr g alts cs ts i d (Succ j) r)
                (\da ds -> Just (AltsRCons fo da ds))
checkAltsR _ _ _ _ _ _ _ _ _ _ = Nothing

-- | Check that the slots of a telescope are well formed.
wfSlots :: foreach (sig :: Sig) (ps :: List Entry) (slots :: List Slot) -> Maybe (WfSlots sig ps slots)
wfSlots _ _ [] = Just WfSlotsNil
wfSlots sig ps (SEx k : slots) =
    bindMaybeDep2 (wfKind sig NoRoles ps k) (noTmKindDec k) $ \wk nk ->
        wfSlots sig (EType k : ps) slots >>=? \ws ->
            Just (WfSlotsEx wk nk ws)
wfSlots sig ps (SEq (MkEqn l rt) : slots) =
    synthKind sig NoRoles ps l >>=? \(SynthKind k kl) ->
        bindMaybeDep2 (checkKind sig NoRoles ps rt k) (noTmDec l) $ \kr nl ->
            bindMaybeDep2 (noTmDec rt) (wfSlots sig ps slots) $ \nr ws ->
                Just (WfSlotsEq kl kr nl nr ws)
wfSlots sig ps (SField f : slots) =
    bindMaybeDep2 (checkKind sig NoRoles ps f KType) (noTmDec f) $ \k nf ->
        wfSlots sig ps slots >>=? \ws ->
            Just (WfSlotsField k nf ws)
wfSlots sig ps (SRField f : slots) =
    bindMaybeDep2 (checkKind sig NoRoles ps f KType) (noTmDec f) $ \k nf ->
        wfSlots sig (ERet f : ps) slots >>=? \ws ->
            Just (WfSlotsFieldR k nf ws)

-- | Check the parameter telescope kinds of a declaration.
wfKinds :: foreach (sig :: Sig) (ps :: List Entry) (ks :: List Kind) -> Maybe (WfKinds sig ps ks)
wfKinds _ _ [] = Just WfKindsNil
wfKinds sig ps (k : ks) =
    bindMaybeDep2 (wfKind sig NoRoles ps k) (noTmKindDec k) $ \wk nk ->
        wfKinds sig (EType k : ps) ks >>=? \wks -> Just (WfKindsCons wk nk wks)

-- | Check the arguments of a construction at a telescope.
checkSlots ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (slots :: List Slot) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (env :: List Ty) ->
    Maybe (SlotsOk sig g slots xs kos es env)
checkSlots _ _ _ [] [] [] [] _ = Just SlotsNil
checkSlots sig cr g (SEx k : slots) (x : xs) kos es env =
    bindMaybeDep2
        (checkKind sig cr g x (substParamsKind env k))
        (checkSlots sig cr g slots xs kos es (x : env))
        (\kx rest -> Just (SlotsEx kx rest))
checkSlots sig cr g (SEq (MkEqn l rt) : slots) xs (k : kos) es env =
    coSynth sig cr g k >>=? \(CoSynth u1 u2 dk) ->
        eqTy u1 (substParams env l) >>=? \Refl ->
            eqTy u2 (substParams env rt) >>=? \Refl ->
                checkSlots sig cr g slots xs kos es env >>=? \rest ->
                    Just (SlotsEq dk rest)
checkSlots sig cr g (SField f : slots) xs kos (e : es) env =
    bindMaybeDep2
        (check sig cr g e (substParams env f))
        (checkSlots sig cr g slots xs kos es env)
        (\d rest -> Just (SlotsField d rest))
checkSlots sig cr g (SRField f : slots) xs kos (e : es) env =
    bindMaybeDep2
        (check sig cr g e (substParams env f))
        (checkSlots sig cr g slots xs kos es (reflect e : env))
        (\de rest -> Just (SlotsFieldR de rest))
checkSlots _ _ _ _ _ _ _ _ = Nothing

-- | Outer head tag witness for a type.
data TyHeadOf (t :: Ty) where
    TyHeadOf :: foreach (h :: Nat) -> TyHead t h -> TyHeadOf t

-- | Compute the outer head tag of a type, if it is not a variable or expression.
tyHeadOf :: foreach (t :: Ty) -> Maybe (TyHeadOf t)
tyHeadOf (TArr _ _) = Just (TyHeadOf Zero THArr)
tyHeadOf (TAll _ _) = Just (TyHeadOf (Succ Zero) THAll)
tyHeadOf (TPi _ _) = Just (TyHeadOf (Succ (Succ Zero)) THPi)
tyHeadOf (TCoArr _ _ _) = Just (TyHeadOf (Succ (Succ (Succ Zero))) THCoArr)
tyHeadOf (TCon _ _) = Just (TyHeadOf (Succ (Succ (Succ (Succ Zero)))) THCon)
tyHeadOf (TPro _ _ _ _) = Just (TyHeadOf (Succ (Succ (Succ (Succ (Succ Zero))))) THPro)
tyHeadOf (TVar _) = Nothing
tyHeadOf (TTm _) = Nothing

-- | Decide that two types have distinct outer heads.
apartDec :: foreach (t1 :: Ty) (t2 :: Ty) -> Maybe (Apart t1 t2)
apartDec (TPro _ i _ _) (TPro _ j _ _) = neqDec i j >>=? \n -> Just (ApartPro n)
apartDec (TCon d1 _) (TCon d2 _) = neqDec d1 d2 >>=? \n -> Just (ApartCon n)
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
    MkNewDecl ks rep ->
        bindMaybeDep2 (wfKinds sig [] ks) (checkKind sig NoRoles (paramCtx ks) rep KType) $ \wks krep ->
            bindMaybeDep2 (noTmDec rep) (wfDecls sig ds) $ \nt wd ->
                Just (WfDeclsNew (WfNew wks krep nt) wd)

-- | Check that a signature is well formed.
wfSig :: foreach (sig :: Sig) -> Maybe (WfSig sig)
wfSig sig = wfDecls sig sig

-- | A closed expression with its type, in a well-formed signature.
data Checked (sig :: Sig) (e :: Expr) where
    Checked :: WfSig sig -> foreach (a :: Ty) -> HasType sig [] e a -> Checked sig e

-- | Check a signature and a closed expression.
checkClosed :: foreach (sig :: Sig) (e :: Expr) -> Maybe (Checked sig e)
checkClosed sig e =
    wfSig sig >>=? \ws ->
        synth sig (checkRolesOf sig ws) [] e >>=? \(Synth a d) ->
            Just (Checked ws a d)

-- | A representational coercion with its two types.
data RCoSynth (sig :: Sig) (g :: List Entry) (rco :: RCo) where
    RCoSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> RCoHas sig g rco t1 t2 -> RCoSynth sig g rco

-- | Synthesize the two types of a representational coercion.
rcoSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (rco :: RCo) ->
    Maybe (RCoSynth sig g rco)
rcoSynth _ _ _ (RCoRefl t) = Just (RCoSynth t t RCRefl)
rcoSynth sig cr g (RCoSym rco) = rcoSynth sig cr g rco >>=? \(RCoSynth t1 t2 d) -> Just (RCoSynth t2 t1 (RCSym d))
rcoSynth sig cr g (RCoTrans r1 r2) =
    bindMaybeDep2
        (rcoSynth sig cr g r1)
        (rcoSynth sig cr g r2)
        (\(RCoSynth t1 t2 d1) (RCoSynth u1 u2 d2) -> eqTy t2 u1 >>=? \Refl -> Just (RCoSynth t1 u2 (RCTrans d1 d2)))
rcoSynth sig cr g (RCoSub co) = coSynth sig cr g co >>=? \(CoSynth t1 t2 d) -> Just (RCoSynth t1 t2 (RCSub d))
rcoSynth sig cr g (RCoNew d ts) =
    lookupAt sig d >>=? \(Found decl ld) ->
        case decl of
            MkNewDecl ks rep ->
                checkKArgs sig cr g ts ks [] >>=? \kargs ->
                    Just (RCoSynth (TCon d ts) (substParams (revTys ts) rep) (RCNew ld kargs))
            MkDecl _ _ -> Nothing
rcoSynth sig cr g (RCoArr r1 r2) =
    bindMaybeDep2
        (rcoSynth sig cr g r1)
        (rcoSynth sig cr g r2)
        (\(RCoSynth a1 a2 d1) (RCoSynth b1 b2 d2) -> Just (RCoSynth (TArr a1 b1) (TArr a2 b2) (RCArr d1 d2)))
rcoSynth sig cr g (RCoAll k r) =
    bindMaybeDep2
        (wfKind sig cr g k)
        (rcoSynth sig cr (EType k : g) r)
        (\wk (RCoSynth b1 b2 d) -> Just (RCoSynth (TAll k b1) (TAll k b2) (RCAll wk d)))
rcoSynth sig cr g (RCoPi a r) =
    bindMaybeDep2
        (checkKind sig cr g a KType)
        (rcoSynth sig cr (ERet a : g) r)
        (\ka (RCoSynth b1 b2 d) -> Just (RCoSynth (TPi a b1) (TPi a b2) (RCPi ka d)))
rcoSynth sig cr g (RCoCon d rargs) = case cr of
    NoRoles -> Nothing
    WithRoles rt rsig ->
        lookupAt rt d >>=? \(Found rs lrs) ->
            rcoArgsSynth sig cr g rargs rs >>=? \(RCoArgsSynth ts1 ts2 args) ->
                Just (RCoSynth (TCon d ts1) (TCon d ts2) (RCCon rsig lrs args))
rcoSynth sig cr g (RCoDom rco) = rcoSynth sig cr g rco >>=? \(RCoSynth t1 t2 d) -> rcoDomSynth t1 t2 d
rcoSynth sig cr g (RCoCod rco) = rcoSynth sig cr g rco >>=? \(RCoSynth t1 t2 d) -> rcoCodSynth t1 t2 d
rcoSynth sig cr g (RCoInst rco t) = rcoSynth sig cr g rco >>=? \(RCoSynth t1 t2 d) -> rcoInstSynth sig cr g t t1 t2 d
rcoSynth sig cr g (RCoInstK rco t) = rcoSynth sig cr g rco >>=? \(RCoSynth t1 t2 d) -> rcoInstKSynth sig cr g rco t t1 t2 d
rcoSynth sig cr g (RCoPiDom rco) = rcoSynth sig cr g rco >>=? \(RCoSynth t1 t2 d) -> rcoPiDomSynth t1 t2 d
rcoSynth sig cr g (RCoInstR rco e) = rcoSynth sig cr g rco >>=? \(RCoSynth t1 t2 d) -> rcoInstRSynth sig cr g rco e t1 t2 d
rcoSynth sig cr g (RCoCoInst rco co) = rcoSynth sig cr g rco >>=? \(RCoSynth t1 t2 d) -> rcoCoInstSynth sig cr g rco co t1 t2 d
rcoSynth sig cr g (RCoField j k xs kos es rco) =
    rcoSynth sig cr g rco >>=? \(RCoSynth t1 t2 d) -> rcoFieldSynth sig cr j k xs kos es rco g t1 t2 d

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
    foreach (g :: List Entry) (rargs :: List RArg) (rs :: List Role) ->
    Maybe (RCoArgsSynth sig g rargs rs)
rcoArgsSynth _ _ _ [] [] = Just (RCoArgsSynth [] [] RCoArgsNil)
rcoArgsSynth sig cr g (RANom co : rargs) (RNom : rs) =
    bindMaybeDep2
        (coSynth sig cr g co)
        (rcoArgsSynth sig cr g rargs rs)
        (\(CoSynth t1 t2 c) (RCoArgsSynth ts1 ts2 rest) -> Just (RCoArgsSynth (t1 : ts1) (t2 : ts2) (RCoArgsNom c rest)))
rcoArgsSynth sig cr g (RARep rco : rargs) (RRep : rs) =
    bindMaybeDep2
        (rcoSynth sig cr g rco)
        (rcoArgsSynth sig cr g rargs rs)
        (\(RCoSynth t1 t2 r) (RCoArgsSynth ts1 ts2 rest) -> Just (RCoArgsSynth (t1 : ts1) (t2 : ts2) (RCoArgsRep r rest)))
rcoArgsSynth sig cr g (RAPhant t1 t2 : rargs) (RPhant : rs) =
    rcoArgsSynth sig cr g rargs rs >>=? \(RCoArgsSynth ts1 ts2 rest) ->
        Just (RCoArgsSynth (t1 : ts1) (t2 : ts2) (RCoArgsPhant rest))
rcoArgsSynth _ _ _ _ _ = Nothing

-- | Domain decomposition of an arrow representational coercion.
rcoDomSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> RCoHas sig g rco t1 t2 -> Maybe (RCoSynth sig g (RCoDom rco))
rcoDomSynth (TArr a1 _) (TArr a2 _) d = Just (RCoSynth a1 a2 (RCDom d))
rcoDomSynth _ _ _ = Nothing

-- | Codomain decomposition of an arrow representational coercion.
rcoCodSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> RCoHas sig g rco t1 t2 -> Maybe (RCoSynth sig g (RCoCod rco))
rcoCodSynth (TArr _ b1) (TArr _ b2) d = Just (RCoSynth b1 b2 (RCCod d))
rcoCodSynth _ _ _ = Nothing

-- | Instantiation of a universal representational coercion.
rcoInstSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (t :: Ty) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (RCoSynth sig g (RCoInst rco t))
rcoInstSynth sig cr g t (TAll k1 b1) (TAll k2 b2) d =
    eqKind k1 k2 >>=? \Refl ->
        checkKind sig cr g t k1 >>=? \kt ->
            Just (RCoSynth (instTy b1 t) (instTy b2 t) (RCInst d kt))
rcoInstSynth _ _ _ _ _ _ _ = Nothing

-- | Term-kinded instantiation of a universal representational coercion.
rcoInstKSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (rco :: RCo) (t :: Ty) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (RCoSynth sig g (RCoInstK rco t))
rcoInstKSynth sig cr g rco t (TAll (KTy _) b1) (TAll (KTy a2) b2) d =
    checkKind sig cr g t (KTy a2) >>=? \kt ->
        Just (RCoSynth (instTy b1 (TTm (ECast (unreflect t) (CoSym (CoAllDom rco))))) (instTy b2 t) (RCInstK d kt))
rcoInstKSynth _ _ _ _ _ _ _ _ = Nothing

-- | Domain decomposition of a dependent function representational coercion.
rcoPiDomSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> RCoHas sig g rco t1 t2 -> Maybe (RCoSynth sig g (RCoPiDom rco))
rcoPiDomSynth (TPi a1 _) (TPi a2 _) d = Just (RCoSynth a1 a2 (RCPiDom d))
rcoPiDomSynth _ _ _ = Nothing

-- | Instantiation of a dependent function representational coercion.
rcoInstRSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (rco :: RCo) (e :: Expr) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (RCoSynth sig g (RCoInstR rco e))
rcoInstRSynth sig cr g rco e (TPi _ b1) (TPi a2 b2) d =
    check sig cr g e a2 >>=? \de ->
        Just (RCoSynth (instTm b1 (ECastR e (RCoSym (RCoPiDom rco)))) (instTm b2 e) (RCInstR d de))
rcoInstRSynth _ _ _ _ _ _ _ _ = Nothing

-- | Instantiation of a coercion-arrow representational coercion.
rcoCoInstSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (rco :: RCo) (co :: Co) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (RCoSynth sig g (RCoCoInst rco co))
rcoCoInstSynth sig cr g rco co (TCoArr _ _ b1) (TCoArr u1 u2 b2) d =
    coSynth sig cr g co >>=? \(CoSynth v1 v2 dco) ->
        eqTy u1 v1 >>=? \Refl ->
            eqTy u2 v2 >>=? \Refl ->
                Just
                    ( RCoSynth
                        (instCo b1 (CoTrans (CoCoArrL rco) (CoTrans co (CoSym (CoCoArrR rco)))))
                        (instCo b2 co)
                        (RCCoInst d dco)
                    )
rcoCoInstSynth _ _ _ _ _ _ _ _ = Nothing

-- | The types of a representational field coercion.
rcoFieldSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (j :: Nat) (k :: Nat) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (rco :: RCo) (g :: List Entry) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (RCoSynth sig g (RCoField j k xs kos es rco))
rcoFieldSynth sig cr j k xs kos es rco g (TCon d1 ts1) (TCon d2 ts2) drco =
    bindDecMaybe (decEqNat d1 d2) $ \Refl ->
        lookupAt sig d1 >>=? \(Found decl ld) ->
            case decl of
                MkDecl _ cs ->
                    lookupAt cs j >>=? \(Found con lc) ->
                        case con of
                            MkCon slots ->
                                findSlot slots k >>=? \(FoundSlot f _ sa) ->
                                    noTmDec f >>=? \nt ->
                                        checkSlots sig cr g slots xs kos es (revTys ts1) >>=? \ok ->
                                            isJust (instSlotAt slots k (revTys ts1) xs es) >>=? \(IsJust u1 eq1) ->
                                                isJust
                                                    ( instSlotAt
                                                        slots
                                                        k
                                                        (revTys ts2)
                                                        (pushXsOrdR (slotOrder slots) j rco xs Zero xs kos es)
                                                        (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es)
                                                    )
                                                    >>=? \(IsJust u2 eq2) ->
                                                        Just (RCoSynth u1 u2 (RCField drco ld lc sa nt ok eq1 eq2))
                MkNewDecl _ _ -> Nothing
rcoFieldSynth _ _ _ _ _ _ _ _ _ _ _ _ = Nothing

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
        case inferLeastRoles sig ws of
            HasLeastRoles rt lr@(MkLeastRoles rsig _) ->
                rcoSynth sig (WithRoles rt rsig) [] rco >>=? \(RCoSynth t1 t2 d) ->
                    Just (RCoChecked ws rt lr t1 t2 d)
