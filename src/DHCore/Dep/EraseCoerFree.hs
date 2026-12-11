{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Erasure of any well-kinded type or well-typed expression never references a
coercion variable.

See Note [Coercion variables are absent from erased terms].
-}
module DHCore.Dep.EraseCoerFree (
    CoerAt (..),
    NoVarU (..),
    NoVarUs (..),
    substShiftSuccNoVar,
    coerNoVarWfKind,
    coerNoVarKind,
    coerNoVarTy,
    coerUnusedWfKind,
    coerUnusedKind,
    coerUnusedTy,
) where

import DHCore.Arith (LE (..), invNeqSucc, ltZeroSucc, neqShiftBelow, neqSucc, neqThickBelow, neqThickShiftSucc)
import DHCore.Dep.Context (Is (..), lookupVal)
import DHCore.Dep.Erase (conArgsUOrd (..), eraseE (..), eraseEs (..), eraseKind (..), eraseTy (..), eraseTys (..))
import DHCore.Dep.Fresh (Neq (..), neqIrrefl)
import DHCore.Dep.Sig (AlgDecl (..), Con (..), Decl (..), LookupAlg (..), Sig, Slot (..), slotOrder (..))
import DHCore.Dep.Syntax (Kind (..), Ty)
import DHCore.Dep.Typing (
    AltsOk (..),
    AltsROk (..),
    Entry (..),
    HasKind (..),
    HasType (..),
    KArgs (..),
    KFields (..),
    LitBranches (..),
    LookupEntry (..),
    SlotsOk (..),
    WfKind (..),
    relCtx (..),
    shiftEntry (..),
 )
import DHCore.Dep.Untyped (U (..), VisibilityClass (..), shiftU (..), shiftUs (..), substU (..), substUs (..), substVarU (..))
import DHCore.Type (shiftVar (..), thick (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Coercion variables are absent from erased terms]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In 'CCoArr' (Pico's rule @Co_PiCo@, Eisenberg's thesis, Figure 5.9, page 109),
the right-hand side body is @instCo (shiftTy (Succ Zero) b2) eta@. Coercion
erasure turns 'instCo' into @substU Zero uBullet (shiftU (Succ Zero) (eraseTy
b2))@. To join that body with @eraseTy b1@ in "DHCore.Dep.Complete", we must
know that @substU Zero uBullet (shiftU (Succ Zero) (eraseTy b2)) :~: eraseTy
b2@.

Because every variable rule of 'HasKind' and 'HasType' looks up a non-coercion
entry ('EType', 'ETypeR', 'ERet', or 'ETerm'), no coercion variable index can
appear as a free 'UVar' in @eraseTy t@ or @eraseE e@ (coercion occurrences in
'TCApp', 'ECoApp', 'ECoAppR', 'ECast', 'ECastR', and 'TCast' are all erased).
We capture that fact with the syntactic predicate 'NoVarU', prove it closed
under 'shiftU' and 'substU' (needed for the package-opening erasure equations
of 'EUnpack', 'EObservedCase', 'EUnpackNested', 'EUnpackCase', and
'EUnpackPack'), and deduce @substU c u (shiftU (Succ c) t) :~: t@ in
'substShiftSuccNoVar'.
-}

-- | Witness that de Bruijn index @c@ does not occur free in an erased term.
type NoVarU :: Nat -> U -> Type
data NoVarU c t where
    NVVar :: Is x -> Neq c x -> NoVarU c (UVar x)
    NVVisibility :: NoVarU c (UVisibility vis)
    NVLit :: NoVarU c (ULit l)
    NVLam :: NoVarU (Succ c) b -> NoVarU c (ULam b)
    NVPack :: NoVarU c w -> NoVarU c e -> NoVarU c (UPack w e)
    NVOpen :: NoVarU c p -> NoVarU (Succ (Succ c)) b -> NoVarU c (UOpen p b)
    NVApp :: NoVarU c f -> NoVarU c a -> NoVarU c (UApp f a)
    NVCon :: NoVarUs c us -> NoVarU c (UCon d i us)
    NVNode :: NoVarUs c us -> NoVarU c (UNode tg d us)
    NVTyApp :: NoVarU c f -> NoVarU c a -> NoVarU c (UTyApp f a)
    NVBind :: NoVarU (Succ c) b -> NoVarU c (UBind b)
    NVNom :: NoVarU c u -> NoVarU c (UNom u)
    NVCase :: NoVarU c e -> NoVarUs c alts -> NoVarU c (UCase e alts)
    NVIntAdd :: NoVarU c a -> NoVarU c b -> NoVarU c (UIntAdd w a b)
    NVCaseLit :: NoVarU c e -> NoVarUs (Succ c) alts -> NoVarU (Succ c) def -> NoVarU c (UCaseLit e ks alts def)
    NVCaseR :: NoVarU c e -> NoVarUs c alts -> NoVarU c (UCaseR e alts)
    NVFam :: NoVarUs c us -> NoVarU c (UFam f us)
    NVFix :: NoVarU (Succ c) b -> NoVarU c (UFix b)

-- | 'NoVarU' on each term of a list.
type NoVarUs :: Nat -> List U -> Type
data NoVarUs c us where
    NVNil :: NoVarUs c []
    NVCons :: NoVarU c u -> NoVarUs c us -> NoVarUs c (u : us)

-- | The closed bullet term has no free variables.
noVarBullet ::
    foreach (c :: Nat) ->
    NoVarU
        c
        ( UNode
            (Succ (Succ Zero))
            Zero
            [ UNom (UCon Zero (Succ Zero) [])
            , UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) Zero []
            , UBind
                ( UNode
                    (Succ Zero)
                    Zero
                    [ UVisibility VisibleClass
                    , UNom (UCon Zero (Succ Zero) [])
                    , UNom (UNode (Succ (Succ (Succ Zero))) Zero [])
                    , UVar Zero
                    , UBind (UVar (Succ Zero))
                    ]
                )
            ]
        )
noVarBullet _ =
    NVNode
        ( NVCons
            (NVNom (NVCon NVNil))
            ( NVCons
                (NVNode NVNil)
                ( NVCons
                    ( NVBind
                        ( NVNode
                            ( NVCons
                                NVVisibility
                                ( NVCons
                                    (NVNom (NVCon NVNil))
                                    ( NVCons
                                        (NVNom (NVNode NVNil))
                                        ( NVCons
                                            (NVVar (Is Zero) (NeqGt ltZeroSucc))
                                            (NVCons (NVBind (NVVar (Is (Succ Zero)) (NeqGt (LESucc ltZeroSucc)))) NVNil)
                                        )
                                    )
                                )
                            )
                        )
                    )
                    NVNil
                )
            )
        )

-- | Shifting at @i <= c@ preserves 'NoVarU' at @Succ c@.
noVarShift :: foreach (i :: Nat) (c :: Nat) -> LE i c -> NoVarU c t -> NoVarU (Succ c) (shiftU i t)
noVarShift i c le (NVVar (Is x) p) = NVVar (Is (shiftVar i x)) (neqShiftBelow i c x le p)
noVarShift _ _ _ NVVisibility = NVVisibility
noVarShift _ _ _ NVLit = NVLit
noVarShift i c le (NVLam nb) = NVLam (noVarShift (Succ i) (Succ c) (LESucc le) nb)
noVarShift i c le (NVPack nw ne) = NVPack (noVarShift i c le nw) (noVarShift i c le ne)
noVarShift i c le (NVOpen np nb) = NVOpen (noVarShift i c le np) (noVarShift (Succ (Succ i)) (Succ (Succ c)) (LESucc (LESucc le)) nb)
noVarShift i c le (NVIntAdd nf na) = NVIntAdd (noVarShift i c le nf) (noVarShift i c le na)
noVarShift i c le (NVApp nf na) = NVApp (noVarShift i c le nf) (noVarShift i c le na)
noVarShift i c le (NVCon nus) = NVCon (noVarShifts i c le nus)
noVarShift i c le (NVNode nus) = NVNode (noVarShifts i c le nus)
noVarShift i c le (NVTyApp nf na) = NVTyApp (noVarShift i c le nf) (noVarShift i c le na)
noVarShift i c le (NVBind nb) = NVBind (noVarShift (Succ i) (Succ c) (LESucc le) nb)
noVarShift i c le (NVNom nu) = NVNom (noVarShift i c le nu)
noVarShift i c le (NVCase ne nalts) = NVCase (noVarShift i c le ne) (noVarShifts i c le nalts)
noVarShift i c le (NVCaseLit ne nalts ndef) =
    NVCaseLit
        (noVarShift i c le ne)
        (noVarShifts (Succ i) (Succ c) (LESucc le) nalts)
        (noVarShift (Succ i) (Succ c) (LESucc le) ndef)
noVarShift i c le (NVCaseR ne nalts) = NVCaseR (noVarShift i c le ne) (noVarShifts i c le nalts)
noVarShift i c le (NVFam nus) = NVFam (noVarShifts i c le nus)
noVarShift i c le (NVFix nb) = NVFix (noVarShift (Succ i) (Succ c) (LESucc le) nb)

-- | 'noVarShift' on a list of erased terms.
noVarShifts :: foreach (i :: Nat) (c :: Nat) -> LE i c -> NoVarUs c us -> NoVarUs (Succ c) (shiftUs i us)
noVarShifts _ _ _ NVNil = NVNil
noVarShifts i c le (NVCons nu nus) = NVCons (noVarShift i c le nu) (noVarShifts i c le nus)

-- | Helper for 'noVarSubst' at a variable occurrence.
noVarSubstVarAux ::
    foreach (i :: Nat) (c :: Nat) (x :: Nat) (m :: Maybe Nat) ->
    LE i c ->
    NoVarU c s ->
    Neq (Succ c) x ->
    thick i x :~: m ->
    NoVarU c (substVarU s m)
noVarSubstVarAux _ _ _ Nothing _ ns _ _ = ns
noVarSubstVarAux i c x (Just y) le _ p eq = NVVar (Is y) (neqThickBelow i c x y le p eq)

-- | Substituting at @i <= c@ preserves 'NoVarU' at @c@.
noVarSubst :: foreach (i :: Nat) (c :: Nat) -> LE i c -> NoVarU c s -> NoVarU (Succ c) t -> NoVarU c (substU i s t)
noVarSubst i c le ns (NVVar (Is x) p) = noVarSubstVarAux i c x (thick i x) le ns p Refl
noVarSubst _ _ _ _ NVVisibility = NVVisibility
noVarSubst _ _ _ _ NVLit = NVLit
noVarSubst i c le ns (NVLam nb) = NVLam (noVarSubst (Succ i) (Succ c) (LESucc le) (noVarShift Zero c LEZero ns) nb)
noVarSubst i c le ns (NVPack nw ne) = NVPack (noVarSubst i c le ns nw) (noVarSubst i c le ns ne)
noVarSubst i c le ns (NVOpen np nb) =
    NVOpen
        (noVarSubst i c le ns np)
        (noVarSubst (Succ (Succ i)) (Succ (Succ c)) (LESucc (LESucc le)) (noVarShift Zero (Succ c) LEZero (noVarShift Zero c LEZero ns)) nb)
noVarSubst i c le ns (NVIntAdd nf na) = NVIntAdd (noVarSubst i c le ns nf) (noVarSubst i c le ns na)
noVarSubst i c le ns (NVApp nf na) = NVApp (noVarSubst i c le ns nf) (noVarSubst i c le ns na)
noVarSubst i c le ns (NVCon nus) = NVCon (noVarSubsts i c le ns nus)
noVarSubst i c le ns (NVNode nus) = NVNode (noVarSubsts i c le ns nus)
noVarSubst i c le ns (NVTyApp nf na) = NVTyApp (noVarSubst i c le ns nf) (noVarSubst i c le ns na)
noVarSubst i c le ns (NVBind nb) = NVBind (noVarSubst (Succ i) (Succ c) (LESucc le) (noVarShift Zero c LEZero ns) nb)
noVarSubst i c le ns (NVNom nu) = NVNom (noVarSubst i c le ns nu)
noVarSubst i c le ns (NVCase ne nalts) = NVCase (noVarSubst i c le ns ne) (noVarSubsts i c le ns nalts)
noVarSubst i c le ns (NVCaseLit ne nalts ndef) =
    NVCaseLit
        (noVarSubst i c le ns ne)
        (noVarSubsts (Succ i) (Succ c) (LESucc le) (noVarShift Zero c LEZero ns) nalts)
        (noVarSubst (Succ i) (Succ c) (LESucc le) (noVarShift Zero c LEZero ns) ndef)
noVarSubst i c le ns (NVCaseR ne nalts) = NVCaseR (noVarSubst i c le ns ne) (noVarSubsts i c le ns nalts)
noVarSubst i c le ns (NVFam nus) = NVFam (noVarSubsts i c le ns nus)
noVarSubst i c le ns (NVFix nb) = NVFix (noVarSubst (Succ i) (Succ c) (LESucc le) (noVarShift Zero c LEZero ns) nb)

-- | 'noVarSubst' on a list of erased terms.
noVarSubsts :: foreach (i :: Nat) (c :: Nat) -> LE i c -> NoVarU c s -> NoVarUs (Succ c) us -> NoVarUs c (substUs i s us)
noVarSubsts _ _ _ _ NVNil = NVNil
noVarSubsts i c le ns (NVCons nu nus) = NVCons (noVarSubst i c le ns nu) (noVarSubsts i c le ns nus)

-- | Substituting any term at @c@ into a term shifted at @Succ c@ is the identity when @c@ does not occur free.
substShiftSuccNoVar ::
    forall u t.
    foreach (c :: Nat) ->
    NoVarU c t ->
    substU c u (shiftU (Succ c) t) :~: t
substShiftSuccNoVar c (NVVar (Is x) p) = case neqThickShiftSucc c x p of Refl -> Refl
substShiftSuccNoVar _ NVVisibility = Refl
substShiftSuccNoVar _ NVLit = Refl
substShiftSuccNoVar c (NVLam nb) = case substShiftSuccNoVar @(shiftU Zero u) (Succ c) nb of Refl -> Refl
substShiftSuccNoVar c (NVPack nw ne) = case substShiftSuccNoVar @u c nw of
    Refl -> case substShiftSuccNoVar @u c ne of Refl -> Refl
substShiftSuccNoVar c (NVOpen np nb) = case substShiftSuccNoVar @u c np of
    Refl -> case substShiftSuccNoVar @(shiftU Zero (shiftU Zero u)) (Succ (Succ c)) nb of Refl -> Refl
substShiftSuccNoVar c (NVIntAdd nf na) = case substShiftSuccNoVar @u c nf of
    Refl -> case substShiftSuccNoVar @u c na of Refl -> Refl
substShiftSuccNoVar c (NVApp nf na) = case substShiftSuccNoVar @u c nf of
    Refl -> case substShiftSuccNoVar @u c na of Refl -> Refl
substShiftSuccNoVar c (NVCon nus) = case substShiftSuccNoVars @u c nus of Refl -> Refl
substShiftSuccNoVar c (NVNode nus) = case substShiftSuccNoVars @u c nus of Refl -> Refl
substShiftSuccNoVar c (NVTyApp nf na) = case substShiftSuccNoVar @u c nf of
    Refl -> case substShiftSuccNoVar @u c na of Refl -> Refl
substShiftSuccNoVar c (NVBind nb) = case substShiftSuccNoVar @(shiftU Zero u) (Succ c) nb of Refl -> Refl
substShiftSuccNoVar c (NVNom nu) = case substShiftSuccNoVar @u c nu of Refl -> Refl
substShiftSuccNoVar c (NVCase ne nalts) = case substShiftSuccNoVar @u c ne of
    Refl -> case substShiftSuccNoVars @u c nalts of Refl -> Refl
substShiftSuccNoVar c (NVCaseLit ne nalts ndef) = case substShiftSuccNoVar @u c ne of
    Refl -> case substShiftSuccNoVars @(shiftU Zero u) (Succ c) nalts of
        Refl -> case substShiftSuccNoVar @(shiftU Zero u) (Succ c) ndef of Refl -> Refl
substShiftSuccNoVar c (NVCaseR ne nalts) = case substShiftSuccNoVar @u c ne of
    Refl -> case substShiftSuccNoVars @u c nalts of Refl -> Refl
substShiftSuccNoVar c (NVFam nus) = case substShiftSuccNoVars @u c nus of Refl -> Refl
substShiftSuccNoVar c (NVFix nb) = case substShiftSuccNoVar @(shiftU Zero u) (Succ c) nb of Refl -> Refl

-- | 'substShiftSuccNoVar' on a list of erased terms.
substShiftSuccNoVars ::
    forall u us.
    foreach (c :: Nat) ->
    NoVarUs c us ->
    substUs c u (shiftUs (Succ c) us) :~: us
substShiftSuccNoVars _ NVNil = Refl
substShiftSuccNoVars c (NVCons nu nus) = case substShiftSuccNoVar @u c nu of
    Refl -> case substShiftSuccNoVars @u c nus of Refl -> Refl

-- | Witness that context @g@ binds a nominal coercion variable at position @c@.
type CoerAt :: List Entry -> Nat -> Type
data CoerAt g c where
    CAHere :: CoerAt (ECoer t1 s1 : g) Zero
    CAThere :: CoerAt g c -> CoerAt (b : g) (Succ c)

-- | Recover the de Bruijn index of a 'CoerAt' witness.
coerAtIdx :: CoerAt g c -> Is c
coerAtIdx CAHere = Is Zero
coerAtIdx (CAThere ca) = case coerAtIdx ca of Is c -> Is (Succ c)

-- | Recover the de Bruijn index of a 'LookupEntry' witness.
lookupEntryIdx :: LookupEntry g x en -> Is x
lookupEntryIdx EHere = Is Zero
lookupEntryIdx (EThere l) = case lookupEntryIdx l of Is x -> Is (Succ x)

-- | 'relCtx' preserves nominal coercion variable positions.
relCoerAt :: CoerAt g c -> CoerAt (relCtx g) c
relCoerAt CAHere = CAHere
relCoerAt (CAThere ca) = CAThere (relCoerAt ca)

-- | Witness that an entry is not a nominal coercion entry.
type NotCoerEntry :: Entry -> Type
data NotCoerEntry en where
    NCEType :: NotCoerEntry (EType k)
    NCETerm :: NotCoerEntry (ETerm a)
    NCERet :: NotCoerEntry (ERet a)
    NCETypeR :: NotCoerEntry (ETypeR a)

-- | Witness that an entry is a nominal coercion entry.
type IsCoerEntry :: Entry -> Type
data IsCoerEntry en where
    ICE :: IsCoerEntry (ECoer t1 s1)

-- | Iterate 'shiftEntry' at position @Zero@ @n@ times.
shiftN :: Nat -> Entry -> Entry
shiftN Zero en = en
shiftN (Succ n) en = shiftN n (shiftEntry Zero en)

-- | Iterated shifting preserves 'ECoer'.
shiftNCoer :: forall en. foreach (n :: Nat) -> IsCoerEntry en -> IsCoerEntry (shiftN n en)
shiftNCoer Zero ICE = ICE
shiftNCoer (Succ n) ICE = shiftNCoer @(shiftEntry Zero en) n ICE

-- | An entry cannot be both 'IsCoerEntry' and 'NotCoerEntry'.
coerNotNonCoer :: IsCoerEntry e -> NotCoerEntry e -> a
coerNotNonCoer ICE nce = case nce of {}

-- | A coercion entry and a non-coercion entry cannot inhabit the same context index.
coerNeqLookupAux ::
    forall g c x en.
    foreach (n :: Nat) ->
    CoerAt g c ->
    LookupEntry g x en ->
    NotCoerEntry (shiftN n en) ->
    Neq c x
coerNeqLookupAux n CAHere EHere nce = coerNotNonCoer (shiftNCoer @en n ICE) nce
coerNeqLookupAux _ CAHere (EThere _) _ = NeqLt ltZeroSucc
coerNeqLookupAux _ (CAThere _) EHere _ = NeqGt ltZeroSucc
coerNeqLookupAux n (CAThere ca) (EThere l) nce = neqSucc (coerNeqLookupAux (Succ n) ca l nce)

-- | A nominal coercion variable index differs from any non-coercion variable lookup.
coerNeqLookup :: CoerAt g c -> LookupEntry g x en -> NotCoerEntry en -> Neq c x
coerNeqLookup = coerNeqLookupAux Zero

-- | The erasure of any well-formed kind does not mention a coercion variable.
coerNoVarWfKind :: foreach (sig :: Sig) (c :: Nat) -> CoerAt g c -> WfKind sig g k -> NoVarU c (eraseKind k)
coerNoVarWfKind _ _ _ WfKType = NVNode NVNil
coerNoVarWfKind _ _ _ WfKPrimIndex = NVNode (NVCons (NVNom (NVNode NVNil)) NVNil)
coerNoVarWfKind sig c ca (WfKTy ka) = NVNode (NVCons (NVNom (coerNoVarKind sig c ca ka)) NVNil)
coerNoVarWfKind sig c ca (WfKFun km wk1 wk2 _) =
    NVNode
        ( NVCons
            (NVNom (coerNoVarKind sig c ca km))
            (NVCons (coerNoVarWfKind sig c ca wk1) (NVCons (NVBind (coerNoVarWfKind sig (Succ c) (CAThere ca) wk2)) NVNil))
        )
coerNoVarWfKind sig c ca (WfKCoFun kt1 kt2 wk2 _) =
    NVNode
        ( NVCons
            (NVNom (coerNoVarKind sig c ca kt1))
            (NVCons (NVNom (coerNoVarKind sig c ca kt2)) (NVCons (NVBind (coerNoVarWfKind sig (Succ c) (CAThere ca) wk2)) NVNil))
        )

-- | The erasure of any well-kinded type does not mention a coercion variable.
coerNoVarKind :: foreach (sig :: Sig) (c :: Nat) -> CoerAt g c -> HasKind sig g t k -> NoVarU c (eraseTy t)
coerNoVarKind _ _ ca (KVarT l) = NVVar (lookupEntryIdx l) (coerNeqLookup ca l NCEType)
coerNoVarKind _ _ ca (KVarTR l) = NVVar (lookupEntryIdx l) (coerNeqLookup ca l NCETypeR)
coerNoVarKind _ _ ca (KVarR l) = NVVar (lookupEntryIdx l) (coerNeqLookup ca l NCERet)
coerNoVarKind _ _ ca (KVarO l) = NVVar (lookupEntryIdx l) (coerNeqLookup ca l NCETerm)
coerNoVarKind sig c ca (KHidden _ dp) =
    NVOpen (coerNoVarTy sig c (relCoerAt ca) dp) (NVVar (Is (Succ Zero)) (NeqGt (LESucc ltZeroSucc)))
coerNoVarKind sig c ca (KFamily _ kargs) = NVFam (coerNoVarKArgs sig c ca kargs)
coerNoVarKind sig c ca (KSolo ka) = NVNode (NVCons (coerNoVarKind sig c ca ka) NVNil)
coerNoVarKind sig c ca (KArrSolo km kmp ka kb) =
    NVNode
        ( NVCons
            NVVisibility
            ( NVCons
                (NVNom (coerNoVarKind sig c ca km))
                ( NVCons
                    (NVNom (coerNoVarKind sig c ca kmp))
                    (NVCons (coerNoVarKind sig c ca ka) (NVCons (NVBind (noVarShift Zero c LEZero (NVNode (NVCons (coerNoVarKind sig c ca kb) NVNil)))) NVNil))
                )
            )
        )
coerNoVarKind _ _ _ KPrim = NVNode NVNil
coerNoVarKind sig c ca (KArrPrim km kmp ka) =
    NVNode
        ( NVCons
            NVVisibility
            ( NVCons
                (NVNom (coerNoVarKind sig c ca km))
                (NVCons (NVNom (coerNoVarKind sig c ca kmp)) (NVCons (coerNoVarKind sig c ca ka) (NVCons (NVBind (NVNode NVNil)) NVNil)))
            )
        )
coerNoVarKind _ _ _ KMatchability = NVNode NVNil
coerNoVarKind _ _ _ KMultiplicity = NVNode NVNil
coerNoVarKind _ _ _ KMultOne = NVNode NVNil
coerNoVarKind _ _ _ KMultMany = NVNode NVNil
coerNoVarKind sig c ca (KMultMul kp kq) =
    NVNode (NVCons (NVNom (coerNoVarKind sig c ca kp)) (NVCons (NVNom (coerNoVarKind sig c ca kq)) NVNil))
coerNoVarKind _ _ _ KSize = NVNode NVNil
coerNoVarKind _ _ _ KExtSize = NVNode NVNil
coerNoVarKind _ _ _ KSize0 = NVNode NVNil
coerNoVarKind sig c ca (KSizeUp ki) = NVNode (NVCons (NVNom (coerNoVarKind sig c ca ki)) NVNil)
coerNoVarKind sig c ca (KSizeMax ki kj) =
    NVNode (NVCons (NVNom (coerNoVarKind sig c ca ki)) (NVCons (NVNom (coerNoVarKind sig c ca kj)) NVNil))
coerNoVarKind sig c ca (KSizeFin ki) = NVNode (NVCons (NVNom (coerNoVarKind sig c ca ki)) NVNil)
coerNoVarKind _ _ _ KSizeInfty = NVNode NVNil
coerNoVarKind sig c ca (KSizeLt ki kj) =
    NVNode (NVCons (NVNom (coerNoVarKind sig c ca ki)) (NVCons (NVNom (coerNoVarKind sig c ca kj)) NVNil))
coerNoVarKind sig c ca (KSizeLe ki kj) =
    NVNode (NVCons (NVNom (coerNoVarKind sig c ca ki)) (NVCons (NVNom (coerNoVarKind sig c ca kj)) NVNil))
coerNoVarKind sig c ca (KSizeSub ka kb) =
    NVNode (NVCons (NVNom (coerNoVarKind sig c ca ka)) (NVCons (NVNom (coerNoVarKind sig c ca kb)) NVNil))
coerNoVarKind sig c ca (KDelayed ki kf) =
    NVNode (NVCons (NVNom (coerNoVarKind sig c ca ki)) (NVCons (NVNom (coerNoVarKind sig c ca kf)) NVNil))
coerNoVarKind sig c ca (KSizeArr kp kb) =
    NVNode (NVCons (NVNom (coerNoVarKind sig c ca kp)) (NVCons (coerNoVarKind sig c ca kb) NVNil))
coerNoVarKind sig c ca (KArr km kmp ka kb) =
    NVNode
        ( NVCons
            NVVisibility
            ( NVCons
                (NVNom (coerNoVarKind sig c ca km))
                ( NVCons
                    (NVNom (coerNoVarKind sig c ca kmp))
                    (NVCons (coerNoVarKind sig c ca ka) (NVCons (NVBind (noVarShift Zero c LEZero (coerNoVarKind sig c ca kb))) NVNil))
                )
            )
        )
coerNoVarKind sig c ca (KAll km wk kb) =
    NVNode
        ( NVCons
            (NVNom (coerNoVarKind sig c ca km))
            (NVCons (coerNoVarWfKind sig c ca wk) (NVCons (NVBind (coerNoVarKind sig (Succ c) (CAThere ca) kb)) NVNil))
        )
coerNoVarKind sig c ca (KExists wk kb) =
    NVNode (NVCons (coerNoVarWfKind sig c ca wk) (NVCons (NVBind (coerNoVarKind sig (Succ c) (CAThere ca) kb)) NVNil))
coerNoVarKind sig c ca (KPi _ kmp ka kb) =
    NVNode
        ( NVCons
            NVVisibility
            ( NVCons
                (NVNom (NVCon NVNil))
                (NVCons (NVNom (coerNoVarKind sig c ca kmp)) (NVCons (coerNoVarKind sig c ca ka) (NVCons (NVBind (coerNoVarKind sig (Succ c) (CAThere ca) kb)) NVNil)))
            )
        )
coerNoVarKind sig c ca (KCoArr kt1 kt2 kb) =
    NVNode
        ( NVCons
            (NVNom (coerNoVarKind sig c ca kt1))
            (NVCons (NVNom (coerNoVarKind sig c ca kt2)) (NVCons (NVBind (coerNoVarKind sig (Succ c) (CAThere ca) kb)) NVNil))
        )
coerNoVarKind sig c ca (KCoArrR kt1 kt2 kb) =
    NVNode
        ( NVCons
            (coerNoVarKind sig c ca kt1)
            (NVCons (coerNoVarKind sig c ca kt2) (NVCons (NVBind (coerNoVarKind sig (Succ c) (CAThere ca) kb)) NVNil))
        )
coerNoVarKind _ _ _ (KCon _) = NVNode NVNil
coerNoVarKind sig c ca (KApp kf ka _) = NVTyApp (coerNoVarKind sig c ca kf) (coerNoVarKind sig c ca ka)
coerNoVarKind sig c ca (KCApp kf _ _) = NVTyApp (coerNoVarKind sig c ca kf) (noVarBullet c)
coerNoVarKind sig c ca (KCast _ kt _) = coerNoVarKind sig c ca kt
coerNoVarKind sig c ca (KPro _ _ _ _ kfs) = NVCon (coerNoVarKFields sig c ca kfs)
coerNoVarKind sig c ca (KTm de _) = coerNoVarTy sig c (relCoerAt ca) de

-- | 'coerNoVarKind' on a list of parameter arguments.
coerNoVarKArgs :: foreach (sig :: Sig) (c :: Nat) -> CoerAt g c -> KArgs sig g ts ks env -> NoVarUs c (eraseTys ts)
coerNoVarKArgs _ _ _ KArgsNil = NVNil
coerNoVarKArgs sig c ca (KArgsCons kt rest) = NVCons (coerNoVarKind sig c ca kt) (coerNoVarKArgs sig c ca rest)

-- | 'coerNoVarKind' on promoted constructor fields.
coerNoVarKFields :: foreach (sig :: Sig) (c :: Nat) -> CoerAt g c -> KFields sig g fs fts env -> NoVarUs c (eraseTys fs)
coerNoVarKFields _ _ _ KFieldsNil = NVNil
coerNoVarKFields sig c ca (KFieldsCons kt rest) = NVCons (coerNoVarKind sig c ca kt) (coerNoVarKFields sig c ca rest)

-- | The erasure of any well-typed expression does not mention a coercion variable.
coerNoVarTy :: foreach (sig :: Sig) (c :: Nat) -> CoerAt g c -> HasType sig g e a -> NoVarU c (eraseE e)
coerNoVarTy _ _ ca (TyVar l) = NVVar (lookupEntryIdx l) (coerNeqLookup ca l NCETerm)
coerNoVarTy _ _ ca (TyVarR l) = NVVar (lookupEntryIdx l) (coerNeqLookup ca l NCERet)
coerNoVarTy _ _ ca (TyVarTR l) = NVVar (lookupEntryIdx l) (coerNeqLookup ca l NCETypeR)
coerNoVarTy _ _ _ TyMatch = NVCon NVNil
coerNoVarTy _ _ _ TyMultOne = NVNode NVNil
coerNoVarTy _ _ _ TyMultMany = NVNode NVNil
coerNoVarTy sig c ca (TyMultMul dp dq) =
    NVNode (NVCons (NVNom (coerNoVarTy sig c ca dp)) (NVCons (NVNom (coerNoVarTy sig c ca dq)) NVNil))
coerNoVarTy _ _ _ TySize0 = NVNode NVNil
coerNoVarTy sig c ca (TySizeUp di) = NVNode (NVCons (NVNom (coerNoVarTy sig c ca di)) NVNil)
coerNoVarTy sig c ca (TySizeMax di dj) =
    NVNode (NVCons (NVNom (coerNoVarTy sig c ca di)) (NVCons (NVNom (coerNoVarTy sig c ca dj)) NVNil))
coerNoVarTy sig c ca (TySizeFin di) = NVNode (NVCons (NVNom (coerNoVarTy sig c ca di)) NVNil)
coerNoVarTy _ _ _ TySizeInfty = NVNode NVNil
coerNoVarTy _ _ _ TyLit = NVLit
coerNoVarTy sig c ca (TyLam _ _ de _) = NVLam (coerNoVarTy sig (Succ c) (CAThere ca) de)
coerNoVarTy sig c ca (TyLamR _ _ _ de) = NVLam (coerNoVarTy sig (Succ c) (CAThere ca) de)
coerNoVarTy sig c ca (TySolo _ de) =
    NVLam (NVApp (NVVar (Is Zero) (NeqGt ltZeroSucc)) (noVarShift Zero c LEZero (coerNoVarTy sig c ca de)))
coerNoVarTy sig c ca (TyCaseSolo _ d da _) = NVApp (coerNoVarTy sig c ca d) (coerNoVarTy sig c ca da)
coerNoVarTy sig c ca (TyIntAdd df de) = NVIntAdd (coerNoVarTy sig c ca df) (coerNoVarTy sig c ca de)
coerNoVarTy sig c ca (TyApp df de) = NVApp (coerNoVarTy sig c ca df) (coerNoVarTy sig c ca de)
coerNoVarTy sig c ca (TyAppR df de) = NVApp (coerNoVarTy sig c ca df) (coerNoVarTy sig c ca de)
coerNoVarTy sig c ca (TyTLam _ _ de) = NVLam (coerNoVarTy sig (Succ c) (CAThere ca) de)
coerNoVarTy sig c ca (TyTApp de kt) = NVApp (coerNoVarTy sig c ca de) (coerNoVarKind sig c ca kt)
coerNoVarTy sig c ca (TyCoLam _ _ _ de) = NVLam (coerNoVarTy sig (Succ c) (CAThere ca) de)
coerNoVarTy sig c ca (TyCoLamR _ _ _ de) = NVLam (coerNoVarTy sig (Succ c) (CAThere ca) de)
coerNoVarTy sig c ca (TyPack _ kw de) = NVPack (coerNoVarKind sig c ca kw) (coerNoVarTy sig c ca de)
coerNoVarTy sig c ca (TyUnpack _ _ _ dp dbody) =
    let np = coerNoVarTy sig c ca dp
        nopen0 = NVOpen np (NVVar (Is Zero) (NeqGt ltZeroSucc))
        nopen1 = NVOpen np (NVVar (Is (Succ Zero)) (NeqGt (LESucc ltZeroSucc)))
        nbody = coerNoVarTy sig (Succ (Succ c)) (CAThere (CAThere ca)) dbody
     in NVApp (NVLam (noVarSubst (Succ Zero) (Succ c) (LESucc LEZero) (noVarShift Zero c LEZero nopen1) nbody)) nopen0
coerNoVarTy sig c ca (TyPrivateField _ _ _ dcur _) =
    NVOpen (coerNoVarTy sig c ca dcur) (NVVar (Is Zero) (NeqGt ltZeroSucc))
coerNoVarTy sig c ca (TyObservedCase _ _ _ dorig dcur _ _ _ _ dalts) =
    let norig = coerNoVarTy sig c ca dorig
        ncur = coerNoVarTy sig c ca dcur
        norig0 = NVOpen norig (NVVar (Is Zero) (NeqGt ltZeroSucc))
        ncur0 = NVOpen ncur (NVVar (Is Zero) (NeqGt ltZeroSucc))
        ncur1 = NVOpen ncur (NVVar (Is (Succ Zero)) (NeqGt (LESucc ltZeroSucc)))
        narms = coerNoVarAlts sig (Succ (Succ c)) (CAThere (CAThere ca)) dalts
        step1 = noVarSubsts (Succ Zero) (Succ c) (LESucc LEZero) (noVarShift Zero c LEZero ncur1) narms
     in NVCase ncur0 (noVarSubsts Zero c LEZero norig0 step1)
coerNoVarTy sig c ca (TyObservedField _ dcur _ _) =
    NVOpen (coerNoVarTy sig c ca dcur) (NVVar (Is Zero) (NeqGt ltZeroSucc))
coerNoVarTy sig c ca (TyUnpackNested _ _ _ dpkg _ _ _ dalts) =
    let np = coerNoVarTy sig c ca dpkg
        narms = coerNoVarAlts sig (Succ (Succ c)) (CAThere (CAThere ca)) dalts
        s1 = noVarShifts (Succ Zero) (Succ (Succ c)) (LESucc LEZero) narms
        s2 = noVarShifts Zero (Succ (Succ (Succ c))) LEZero s1
     in NVOpen
            np
            ( NVOpen
                (NVVar (Is Zero) (NeqGt ltZeroSucc))
                (NVCase (NVVar (Is Zero) (NeqGt ltZeroSucc)) s2)
            )
coerNoVarTy sig c ca (TyUnpackCase _ _ _ dpkg _ _ _ dalts) =
    let np = coerNoVarTy sig c ca dpkg
        narms = coerNoVarAlts sig (Succ c) (CAThere ca) dalts
        s1 = noVarShifts Zero (Succ c) LEZero narms
     in NVOpen np (NVCase (NVVar (Is Zero) (NeqGt ltZeroSucc)) s1)
coerNoVarTy sig c ca (TyUnpackPack _ _ (TyPack _ kw de) dbody) =
    let nw = coerNoVarKind sig c ca kw
        ne = coerNoVarTy sig c ca de
        nbody = coerNoVarTy sig (Succ (Succ c)) (CAThere (CAThere ca)) dbody
     in NVApp (NVLam (noVarSubst (Succ Zero) (Succ c) (LESucc LEZero) (noVarShift Zero c LEZero nw) nbody)) ne
coerNoVarTy sig c ca (TyCoApp df _) = NVApp (coerNoVarTy sig c ca df) (noVarBullet c)
coerNoVarTy sig c ca (TyCoAppR df _) = NVApp (coerNoVarTy sig c ca df) (noVarBullet c)
coerNoVarTy sig c ca (TyCastSolo de _ _) = coerNoVarTy sig c ca de
coerNoVarTy sig c ca (TyCastRSolo de _ _) = coerNoVarTy sig c ca de
coerNoVarTy sig c ca (TyCastPrim de _) = coerNoVarTy sig c ca de
coerNoVarTy sig c ca (TyCast de _ _) = coerNoVarTy sig c ca de
coerNoVarTy sig c ca (TyCastRPrim de _) = coerNoVarTy sig c ca de
coerNoVarTy sig c ca (TyCastR de _ _) = coerNoVarTy sig c ca de
coerNoVarTy sig c ca (TySubMult de _) = coerNoVarTy sig c ca de
coerNoVarTy sig c ca (TyCon (LookupAlg ld alg) lc _ dslots) = case lookupVal sig ld of
    Is decl -> case alg of
        AlgInd -> case decl of
            MkDecl _ cs -> case lookupVal cs lc of
                Is (MkCon slots) -> NVCon (coerNoVarSlots sig c slots ca dslots)
        AlgCo -> case decl of
            MkCoDecl _ cs -> case lookupVal cs lc of
                Is (MkCon slots) -> NVCon (coerNoVarSlots sig c slots ca dslots)
coerNoVarTy sig c ca (TyCaseMatch de _ dm du) =
    NVCase (coerNoVarTy sig c ca de) (NVCons (coerNoVarTy sig c ca dm) (NVCons (coerNoVarTy sig c ca du) NVNil))
coerNoVarTy sig c ca (TyCaseLit de _ _ dbs ddef) =
    NVCaseLit
        (coerNoVarTy sig c ca de)
        (coerNoVarLitBranches sig (Succ c) (CAThere ca) dbs)
        (coerNoVarTy sig (Succ c) (CAThere ca) ddef)
coerNoVarTy sig c ca (TyCase _ de _ _ _ dalts) = NVCase (coerNoVarTy sig c ca de) (coerNoVarAlts sig c ca dalts)
coerNoVarTy sig c ca (TyCaseR _ de _ _ _ _ _ dalts) = NVCaseR (coerNoVarTy sig c ca de) (coerNoVarAltsR sig c ca dalts)
coerNoVarTy sig c ca (TyLet _ _ da db _ _) = NVApp (NVLam (coerNoVarTy sig (Succ c) (CAThere ca) db)) (coerNoVarTy sig c ca da)
coerNoVarTy sig c ca (TyFix _ de) = NVFix (coerNoVarTy sig (Succ c) (CAThere ca) de)
coerNoVarTy _ _ _ (TyAbsurd _ _ _) = NVNode NVNil
coerNoVarTy sig c ca (TySizeOrdLam _ _ _ _ de) = NVLam (coerNoVarTy sig (Succ c) (CAThere ca) de)
coerNoVarTy sig c ca (TySizeSubLam _ _ _ _ de) = NVLam (coerNoVarTy sig (Succ c) (CAThere ca) de)
coerNoVarTy sig c ca (TySizeOrdApp df _) = NVApp (coerNoVarTy sig c ca df) (noVarBullet c)
coerNoVarTy sig c ca (TySizeSubApp df _) = NVApp (coerNoVarTy sig c ca df) (noVarBullet c)
coerNoVarTy sig c ca (TyDelay _ _ dbody) = coerNoVarTy sig c ca dbody
coerNoVarTy sig c ca (TyForce dd kj _) = NVApp (NVApp (coerNoVarTy sig c ca dd) (coerNoVarKind sig c ca kj)) (noVarBullet c)
coerNoVarTy sig c ca (TyCoerceSize de _) = coerNoVarTy sig c ca de

-- | 'coerNoVarKind' and 'coerNoVarTy' on constructor telescope arguments.
coerNoVarSlots ::
    foreach (sig :: Sig) (c :: Nat) (slots :: List Slot) ->
    CoerAt g c ->
    SlotsOk sig g slots xs kos es env ->
    NoVarUs c (conArgsUOrd (slotOrder slots) xs kos es)
coerNoVarSlots _ _ [] _ SlotsNil = NVNil
coerNoVarSlots sig c (SEx k : slots) ca (SlotsEx kx rest) = case k of
    KType -> NVCons (coerNoVarKind sig c ca kx) (coerNoVarSlots sig c slots ca rest)
    KUnboxed _ -> NVCons (coerNoVarKind sig c ca kx) (coerNoVarSlots sig c slots ca rest)
    KTy _ -> NVCons (coerNoVarKind sig c ca kx) (coerNoVarSlots sig c slots ca rest)
    KFun _ _ _ -> NVCons (coerNoVarKind sig c ca kx) (coerNoVarSlots sig c slots ca rest)
    KCoFun _ _ _ -> NVCons (coerNoVarKind sig c ca kx) (coerNoVarSlots sig c slots ca rest)
coerNoVarSlots sig c (SEq _ : slots) ca (SlotsEq _ rest) = NVCons (noVarBullet c) (coerNoVarSlots sig c slots ca rest)
coerNoVarSlots sig c (SEqR _ : slots) ca (SlotsEqR _ rest) = NVCons (noVarBullet c) (coerNoVarSlots sig c slots ca rest)
coerNoVarSlots sig c (SPrimField _ : slots) ca (SlotsPrim de rest) =
    NVCons (NVLam (noVarShift Zero c LEZero (coerNoVarTy sig c ca de))) (coerNoVarSlots sig c slots ca rest)
coerNoVarSlots sig c (SSizeOrd _ _ _ _ : slots) ca (SlotsSizeOrd _ rest) = NVCons (noVarBullet c) (coerNoVarSlots sig c slots ca rest)
coerNoVarSlots sig c (SField _ _ : slots) ca (SlotsField de rest) = NVCons (coerNoVarTy sig c ca de) (coerNoVarSlots sig c slots ca rest)

-- | 'coerNoVarTy' on ordinary case alternatives.
coerNoVarAlts :: foreach (sig :: Sig) (c :: Nat) -> CoerAt g c -> AltsOk sig g q alts cs ts r -> NoVarUs c (eraseEs alts)
coerNoVarAlts _ _ _ AltsNil = NVNil
coerNoVarAlts sig c ca (AltsCons _ dalt rest) = NVCons (coerNoVarTy sig c ca dalt) (coerNoVarAlts sig c ca rest)

-- | 'coerNoVarTy' on retained case alternatives.
coerNoVarAltsR :: foreach (sig :: Sig) (c :: Nat) -> CoerAt g c -> AltsROk sig g q alts cs ts i d j r -> NoVarUs c (eraseEs alts)
coerNoVarAltsR _ _ _ AltsRNil = NVNil
coerNoVarAltsR sig c ca (AltsRCons _ _ dalt rest) = NVCons (coerNoVarTy sig c ca dalt) (coerNoVarAltsR sig c ca rest)

-- | 'coerNoVarTy' on literal case branches.
coerNoVarLitBranches :: foreach (sig :: Sig) (c :: Nat) -> CoerAt g c -> LitBranches sig g ks es t -> NoVarUs c (eraseEs es)
coerNoVarLitBranches _ _ _ LBNil = NVNil
coerNoVarLitBranches sig c ca (LBCons de rest) = NVCons (coerNoVarTy sig c ca de) (coerNoVarLitBranches sig c ca rest)

{- | Substituting any erased term at a coercion variable index @c@ into a
well-formed kind shifted at @Succ c@ leaves the erasure unchanged.
-}
coerUnusedWfKind ::
    forall g k u.
    foreach (sig :: Sig) (c :: Nat) ->
    CoerAt g c ->
    WfKind sig g k ->
    substU c u (shiftU (Succ c) (eraseKind k)) :~: eraseKind k
coerUnusedWfKind sig c ca wk = substShiftSuccNoVar @u c (coerNoVarWfKind sig c ca wk)

{- | Substituting any erased term at a coercion variable index @c@ into a
well-kinded type shifted at @Succ c@ leaves the erasure unchanged.
-}
coerUnusedKind ::
    forall g k t u.
    foreach (sig :: Sig) (c :: Nat) ->
    CoerAt g c ->
    HasKind sig g t k ->
    substU c u (shiftU (Succ c) (eraseTy t)) :~: eraseTy t
coerUnusedKind sig c ca hk = substShiftSuccNoVar @u c (coerNoVarKind sig c ca hk)

{- | Substituting any erased term at a coercion variable index @c@ into a
well-typed expression shifted at @Succ c@ leaves the erasure unchanged.
-}
coerUnusedTy ::
    forall g e a u.
    foreach (sig :: Sig) (c :: Nat) ->
    CoerAt g c ->
    HasType sig g e a ->
    substU c u (shiftU (Succ c) (eraseE e)) :~: eraseE e
coerUnusedTy sig c ca de = substShiftSuccNoVar @u c (coerNoVarTy sig c ca de)
