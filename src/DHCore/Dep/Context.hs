{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Context operations for the metatheory of the second kernel: retained
copies of erased values, lemmas on entries, the insertion of an entry,
lookups in the signature, and type reconstruction from a derivation.

See Note [Type reconstruction].
-}
module DHCore.Dep.Context (
    IsTy (..),
    IsTys (..),
    IsEntry (..),
    IsTy2 (..),
    IsCo (..),
    IsExpr (..),
    Got (..),
    NoCoer (..),
    noCoerLookup (..),
    lookupVal (..),
    lookupTyVal (..),
    entryAt (..),
    shiftShiftEntry (..),
    substShiftEntry (..),
    shiftSubstEntry (..),
    Insert (..),
    lookupWk (..),
    relShiftEntry (..),
    relSubstEntry (..),
    lookupRel (..),
    insertRel (..),
    Relax (..),
    relaxAll (..),
    relaxRel (..),
    RelaxLookup (..),
    lookupRelax (..),
    typeOfD (..),
    coEnds (..),
    coEndsArgs (..),
    rcoEnds (..),
    rcoArgsEnds (..),
    eqSlotLookup (..),
    fieldVal (..),
    SlotVal (..),
    slotVal (..),
    IsTys2 (..),
    ArrParts (..),
    arrParts (..),
    PiParts (..),
    piParts (..),
    AllParts (..),
    allParts (..),
    CoArrParts (..),
    coArrParts (..),
    ConParts (..),
    conParts (..),
    ProParts (..),
    proParts (..),
    arrDom (..),
    arrResult (..),
    piDom (..),
    piBody (..),
    allBody (..),
    coArrL (..),
    coArrR (..),
    coArrBody (..),
    conArgs (..),
    proArgs (..),
    wfDeclAt (..),
    wfConAt (..),
    RolesDeclAt (..),
    rolesDeclAt (..),
    RolesNewAt (..),
    rolesNewAt (..),
    IdxConsOf (..),
    idxConsOf (..),
    IdxFieldsOf (..),
    idxFieldsOfAt (..),
    reflectFieldsOk (..),
    entryKindAt (..),
    entryKindsParamCtx (..),
    entryKindsSnoc (..),
) where

import DHCore.Arith (Le (..))
import DHCore.Dep.Ends (pushEsOrd (..), pushEsOrdR (..))
import DHCore.Dep.Lemmas
import DHCore.Dep.Sig (appendKinds (..), conSlots (..), envTys (..), slotOrder (..), slotsTys (..))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import DHCore.Type (shiftVar (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Type reconstruction]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The lemmas of "DHCore.Dep.Lemmas" recurse on types, so they take types as
retained arguments, but the types in a derivation are erased indices.
'typeOfD' computes the type of an expression from its derivation, with the
context and the expression as retained arguments, and 'coEnds' computes the
two types of a coercion. Each rule gives its result from the types of its
premises.
-}

-- | A retained copy of an erased type.
type IsTy :: Ty -> Type
data IsTy t where
    IsTy :: foreach (u :: Ty) -> IsTy u

-- | A retained copy of an erased list of types.
type IsTys :: List Ty -> Type
data IsTys ts where
    IsTys :: foreach (us :: List Ty) -> IsTys us

-- | A retained copy of an erased entry.
type IsEntry :: Entry -> Type
data IsEntry en where
    IsEntry :: foreach (en' :: Entry) -> IsEntry en'

-- | A retained copy of two erased types.
type IsTy2 :: Ty -> Ty -> Type
data IsTy2 t1 t2 where
    IsTy2 :: foreach (u1 :: Ty) (u2 :: Ty) -> IsTy2 u1 u2

-- | A retained copy of an erased coercion.
type IsCo :: Co -> Type
data IsCo k where
    IsCo :: foreach (k' :: Co) -> IsCo k'

-- | A retained copy of an erased expression.
type IsExpr :: Expr -> Type
data IsExpr e where
    IsExpr :: foreach (e' :: Expr) -> IsExpr e'

-- | A context with no coercion variable entries ('ECoer').
type NoCoer :: List Entry -> Type
data NoCoer g where
    NCNil :: NoCoer []
    NCType :: NoCoer g -> NoCoer (EType k : g)
    NCTerm :: NoCoer g -> NoCoer (ETerm a : g)
    NCRet :: NoCoer g -> NoCoer (ERet a : g)
    NCTypeR :: NoCoer g -> NoCoer (ETypeR d : g)

-- | A context with no 'ECoer' entries cannot satisfy a coercion lookup.
noCoerLookup ::
    foreach (g :: List Entry) ->
    NoCoer g ->
    LookupEntry g x (ECoer t1 t2) ->
    a
noCoerLookup [] NCNil l = case l of {}
noCoerLookup (_ : g') (NCType nc) (EThere l') = case entryAt g' l' of
    IsEntry (ECoer _ _) -> noCoerLookup g' nc l'
noCoerLookup (_ : g') (NCTerm nc) (EThere l') = case entryAt g' l' of
    IsEntry (ECoer _ _) -> noCoerLookup g' nc l'
noCoerLookup (_ : g') (NCRet nc) (EThere l') = case entryAt g' l' of
    IsEntry (ECoer _ _) -> noCoerLookup g' nc l'
noCoerLookup (_ : g') (NCTypeR nc) (EThere l') = case entryAt g' l' of
    IsEntry (ECoer _ _) -> noCoerLookup g' nc l'

-- | A retained copy of an erased value of any type.
type Got :: forall a. a -> Type
data Got x where
    Got :: foreach (y :: a) -> x :~: y -> Got x

-- | The element at a position of a list, as a retained value.
lookupVal :: forall a i (x :: a). foreach (xs :: List a) -> Lookup xs i x -> Got x
lookupVal (y : _) Here = Got y Refl
lookupVal (_ : ys) (There l) = lookupVal ys l
lookupVal [] l = case l of {}

-- | The type at a position of a list of types, as a retained value.
lookupTyVal :: foreach (ts :: List Ty) -> Lookup ts k t -> IsTy t
lookupTyVal (u : _) Here = IsTy u
lookupTyVal (_ : us) (There l) = lookupTyVal us l
lookupTyVal [] l = case l of {}

-- | The entry of a lookup, as a retained value.
entryAt :: foreach (g :: List Entry) -> LookupEntry g x en -> IsEntry en
entryAt (b : _) EHere = IsEntry (shiftEntry Zero b)
entryAt (_ : g) (EThere l) = case entryAt g l of
    IsEntry en -> IsEntry (shiftEntry Zero en)
entryAt [] l = case l of {}

-- | 'shiftShiftTy' on an entry.
shiftShiftEntry ::
    forall (i :: Nat) (c :: Nat).
    Le i c ->
    foreach (en :: Entry) ->
    shiftEntry (Succ c) (shiftEntry i en) :~: shiftEntry i (shiftEntry c en)
shiftShiftEntry _ (EType _) = Refl
shiftShiftEntry le (ETerm a) = case shiftShiftTy le a of
    Refl -> Refl
shiftShiftEntry le (ERet a) = case shiftShiftTy le a of
    Refl -> Refl
shiftShiftEntry le (ECoer t1 t2) = case shiftShiftTy le t1 of
    Refl -> case shiftShiftTy le t2 of
        Refl -> Refl
shiftShiftEntry _ (ETypeR _) = Refl

-- | 'substShiftTy' on an entry.
substShiftEntry ::
    foreach (c :: Nat) (s :: Repl) (en :: Entry) ->
    substEntry c s (shiftEntry c en) :~: en
substShiftEntry _ _ (EType _) = Refl
substShiftEntry c s (ETerm a) = case substShiftTy c s a of
    Refl -> Refl
substShiftEntry c s (ERet a) = case substShiftTy c s a of
    Refl -> Refl
substShiftEntry c s (ECoer t1 t2) = case substShiftTy c s t1 of
    Refl -> case substShiftTy c s t2 of
        Refl -> Refl
substShiftEntry _ _ (ETypeR _) = Refl

-- | 'shiftSubstTy' on an entry.
shiftSubstEntry ::
    foreach (i :: Nat) (c :: Nat) ->
    Le i c ->
    foreach (s :: Repl) (en :: Entry) ->
    substEntry (Succ c) (shiftRepl i s) (shiftEntry i en) :~: shiftEntry i (substEntry c s en)
shiftSubstEntry _ _ _ _ (EType _) = Refl
shiftSubstEntry i c le s (ETerm a) = case shiftSubstTy i c le s a of
    Refl -> Refl
shiftSubstEntry i c le s (ERet a) = case shiftSubstTy i c le s a of
    Refl -> Refl
shiftSubstEntry i c le s (ECoer t1 t2) = case shiftSubstTy i c le s t1 of
    Refl -> case shiftSubstTy i c le s t2 of
        Refl -> Refl
shiftSubstEntry _ _ _ _ (ETypeR _) = Refl

{- | @Insert c en g g'@: @g'@ is @g@ with the entry @en@ at position @c@. The
types of @en@ are relative to the entries of @g@ below position @c@; the
entries above it get a gap at their position. See Note [Contexts are
telescopes] in "DHCore.Dep.Typing".
-}
type Insert :: Nat -> Entry -> List Entry -> List Entry -> Type
data Insert c en g g' where
    InsZ :: Insert Zero en g (en : g)
    InsS :: Insert c en g g' -> Insert (Succ c) en (b : g) (shiftEntry c b : g')

-- | A lookup moves past an inserted entry.
lookupWk ::
    forall c en g' x e.
    foreach (g :: List Entry) ->
    Insert c en g g' ->
    LookupEntry g x e ->
    LookupEntry g' (shiftVar c x) (shiftEntry c e)
lookupWk g ins l = case ins of
    InsZ -> EThere l
    InsS (ins' :: Insert c0 en g0 g0') -> case g of
        b : g1 -> case l of
            EHere -> case shiftShiftEntry (LeZero :: Le Zero c0) b of
                Refl -> EHere
            EThere l' -> case entryAt g1 l' of
                IsEntry e0 -> case shiftShiftEntry (LeZero :: Le Zero c0) e0 of
                    Refl -> EThere (lookupWk g1 ins' l')

-- | 'relEntry' commutes with a shift. See Note [Relevance in types] in "DHCore.Dep.Typing".
relShiftEntry :: forall (c :: Nat). foreach (en :: Entry) -> relEntry (shiftEntry c en) :~: shiftEntry c (relEntry en)
relShiftEntry (EType KType) = Refl
relShiftEntry (EType (KIdx _)) = Refl
relShiftEntry (ETerm _) = Refl
relShiftEntry (ERet _) = Refl
relShiftEntry (ECoer _ _) = Refl
relShiftEntry (ETypeR _) = Refl

-- | 'relEntry' commutes with a substitution.
relSubstEntry :: foreach (c :: Nat) (s :: Repl) (en :: Entry) -> relEntry (substEntry c s en) :~: substEntry c s (relEntry en)
relSubstEntry _ _ (EType KType) = Refl
relSubstEntry _ _ (EType (KIdx _)) = Refl
relSubstEntry _ _ (ETerm _) = Refl
relSubstEntry _ _ (ERet _) = Refl
relSubstEntry _ _ (ECoer _ _) = Refl
relSubstEntry _ _ (ETypeR _) = Refl

-- | A lookup in @Rel(Γ)@ finds the relevant form of the entry.
lookupRel :: foreach (g :: List Entry) -> LookupEntry g x en -> LookupEntry (relCtx g) x (relEntry en)
lookupRel (b : _) EHere = case relShiftEntry @Zero b of
    Refl -> EHere
lookupRel (_ : g) (EThere l) = case entryAt g l of
    IsEntry en -> case relShiftEntry @Zero en of
        Refl -> EThere (lookupRel g l)
lookupRel [] l = case l of {}

-- | An insertion in @Rel(Γ)@ inserts the relevant form of the entry.
insertRel :: forall c en g'. foreach (g :: List Entry) -> Insert c en g g' -> Insert c (relEntry en) (relCtx g) (relCtx g')
insertRel g ins = case ins of
    InsZ -> InsZ
    InsS (ins' :: Insert c0 en g0 g0') -> case g of
        b : g1 -> case relShiftEntry @c0 b of
            Refl -> InsS (insertRel g1 ins')

{- | @Relax g g'@: @g'@ is @g@ with some type variables of index kinds in
their relevant form. A derivation in @g@ holds in @g'@ ('relWk' in
"DHCore.Dep.Rel"). The relation is more general than @g' = relCtx g@,
because the binders of the derivation stay irrelevant.
-}
type Relax :: List Entry -> List Entry -> Type
data Relax g g' where
    RNil :: Relax [] []
    RSame :: Relax g g' -> Relax (en : g) (en : g')
    RRel :: Relax g g' -> Relax (EType (KIdx d) : g) (ETypeR d : g')

-- | A context relaxes to its relevant form.
relaxAll :: foreach (g :: List Entry) -> Relax g (relCtx g)
relaxAll [] = RNil
relaxAll (EType KType : g) = RSame (relaxAll g)
relaxAll (EType (KIdx _) : g) = RRel (relaxAll g)
relaxAll (ETerm _ : g) = RSame (relaxAll g)
relaxAll (ERet _ : g) = RSame (relaxAll g)
relaxAll (ECoer _ _ : g) = RSame (relaxAll g)
relaxAll (ETypeR _ : g) = RSame (relaxAll g)

-- | Two related contexts have the same relevant form.
relaxRel :: Relax g g' -> relCtx g :~: relCtx g'
relaxRel RNil = Refl
relaxRel (RSame r) = case relaxRel r of
    Refl -> Refl
relaxRel (RRel r) = case relaxRel r of
    Refl -> Refl

-- | A lookup in a relaxed context: the same entry, or its relevant form.
type RelaxLookup :: List Entry -> Nat -> Entry -> Type
data RelaxLookup g' x en where
    RLSame :: LookupEntry g' x en -> RelaxLookup g' x en
    RLRel :: LookupEntry g' x (ETypeR d) -> RelaxLookup g' x (EType (KIdx d))

-- | A lookup moves to a relaxed context.
lookupRelax :: Relax g g' -> LookupEntry g x en -> RelaxLookup g' x en
lookupRelax (RSame _) EHere = RLSame EHere
lookupRelax (RRel _) EHere = RLRel EHere
lookupRelax (RSame r) (EThere l) = there (lookupRelax r l)
lookupRelax (RRel r) (EThere l) = there (lookupRelax r l)
lookupRelax RNil l = case l of {}

-- | 'lookupRelax' past one more entry.
there :: RelaxLookup g' x en -> RelaxLookup (b : g') (Succ x) (shiftEntry Zero en)
there (RLSame l) = RLSame (EThere l)
there (RLRel l) = RLRel (EThere l)

-- | The type of a term variable, as a retained value.
termTypeAt :: forall x a. foreach (g :: List Entry) -> LookupEntry g x (ETerm a) -> IsTy a
termTypeAt g l = case entryAt g l of
    IsEntry (ETerm a') -> IsTy a'

-- | The type of a retained variable, as a retained value.
retTypeAt :: forall x a. foreach (g :: List Entry) -> LookupEntry g x (ERet a) -> IsTy a
retTypeAt g l = case entryAt g l of
    IsEntry (ERet a') -> IsTy a'

-- | The two types of a coercion variable, as retained values.
coVarEnds :: forall x t1 t2. foreach (g :: List Entry) -> LookupEntry g x (ECoer t1 t2) -> IsTy2 t1 t2
coVarEnds g l = case entryAt g l of
    IsEntry (ECoer u1 u2) -> IsTy2 u1 u2

-- | The datatype of a relevant type variable, as a retained value.
relTypeAt :: forall x d. foreach (g :: List Entry) -> LookupEntry g x (ETypeR d) -> IsTy (TCon d [])
relTypeAt g l = case entryAt g l of
    IsEntry (ETypeR d') -> IsTy (TCon d' [])

{- | The type of an expression, from its derivation. See Note [Type
reconstruction].
-}
typeOfD :: foreach (sig :: Sig) (g :: List Entry) (e :: Expr) -> HasType sig g e a -> IsTy a
typeOfD _ g (EVar _) (TyVar l) = termTypeAt g l
typeOfD _ g (EVar _) (TyVarR l) = retTypeAt g l
typeOfD _ g (EVar _) (TyVarTR l) = relTypeAt g l
typeOfD sig g (ELam a body) (TyLam _ d _) = case typeOfD sig (ETerm a : g) body d of
    IsTy b -> IsTy (TArr a (lowerTy b))
typeOfD sig g (ELamR a body) (TyLamR _ d) = case typeOfD sig (ERet a : g) body d of
    IsTy b -> IsTy (TPi a b)
typeOfD sig g (EApp f _) (TyApp df _) = arrResult (typeOfD sig g f df)
typeOfD sig g (EApp f e) (TyAppR df _) = case piBody (typeOfD sig g f df) of
    IsTy b -> IsTy (instTm b e)
typeOfD sig g (ETLam k body) (TyTLam _ d) = case typeOfD sig (EType k : g) body d of
    IsTy b -> IsTy (TAll k b)
typeOfD sig g (ETApp e t) (TyTApp de _) = case allBody (typeOfD sig g e de) of
    IsTy b -> IsTy (instTy b t)
typeOfD sig g (ECoLam t1 t2 body) (TyCoLam _ _ d) = case typeOfD sig (ECoer t1 t2 : g) body d of
    IsTy b -> IsTy (TCoArr t1 t2 b)
typeOfD sig g (ECoApp f co) (TyCoApp df _) = case coArrBody (typeOfD sig g f df) of
    IsTy b -> IsTy (instCo b co)
typeOfD sig g (ECast _ co) (TyCast _ c _) = case coEnds sig g co c of
    IsTy2 _ t2 -> IsTy t2
typeOfD sig g (ECastR _ rco) (TyCastR _ r _) = case rcoEnds sig g rco r of
    IsTy2 _ t2 -> IsTy t2
typeOfD _ _ (ECon d _ ts _ _ _ _) TyCon{} = IsTy (TCon d ts)
typeOfD _ _ (ECase _ r _) TyCase{} = IsTy r
typeOfD _ _ (ECaseR _ _ _ r _) TyCaseR{} = IsTy r
typeOfD sig g (ELet a _ b) (TyLet _ _ db _) = case typeOfD sig (ETerm a : g) b db of
    IsTy r -> IsTy (lowerTy r)
typeOfD _ _ (EFix a _) TyFix{} = IsTy a
typeOfD _ _ (EAbsurd r _) TyAbsurd{} = IsTy r
typeOfD _ _ (ETy _) d = case d of {}

-- | An equation slot position is a slot-type lookup.
eqSlotLookup :: EqSlotAt slots k f -> Lookup (slotsTys slots) k f
eqSlotLookup EqSlotL = Here
eqSlotLookup EqSlotR = There Here
eqSlotLookup (EqSlotSkipEx e) = eqSlotLookup e
eqSlotLookup (EqSlotSkipEq e) = There (There (eqSlotLookup e))
eqSlotLookup (EqSlotSkipField e) = There (eqSlotLookup e)
eqSlotLookup (EqSlotSkipFieldR e) = There (eqSlotLookup e)

-- | The two types of a coercion, from its derivation.
coEnds :: foreach (sig :: Sig) (g :: List Entry) (co :: Co) -> CoHas sig g co t1 t2 -> IsTy2 t1 t2
coEnds _ _ (CoRefl t) CRefl = IsTy2 t t
coEnds sig g (CoSym co) (CSym c) = case coEnds sig g co c of
    IsTy2 t1 t2 -> IsTy2 t2 t1
coEnds sig g (CoTrans co1 co2) (CTrans c1 c2) = case coEnds sig g co1 c1 of
    IsTy2 t1 _ -> case coEnds sig g co2 c2 of
        IsTy2 _ t3 -> IsTy2 t1 t3
coEnds _ g (CoVar _) (CVar l) = coVarEnds g l
coEnds sig g (CoCon d kos) (CCon cs) = case coEndsArgs sig g kos cs of
    IsTys2 ts1 ts2 -> IsTy2 (TCon d ts1) (TCon d ts2)
coEnds sig g (CoPro d i kos) (CPro cs) = case coEndsArgs sig g kos cs of
    IsTys2 ts1 ts2 -> IsTy2 (TPro d i ts1) (TPro d i ts2)
coEnds _ _ (CoStep e e') (CStep _ _) = IsTy2 (TTm e) (reflect e')
coEnds sig g (CoCall f kos) (CCall cs) = case coEndsArgs sig g kos cs of
    IsTys2 ts1 ts2 -> IsTy2 (reflect (applyArgs f (unreflects ts1))) (reflect (applyArgs f (unreflects ts2)))
coEnds sig g (CoNth _ co) (CNthCon c l1 l2) = case coEnds sig g co c of
    IsTy2 (TCon _ ts1) (TCon _ ts2) -> case lookupTyVal ts1 l1 of
        IsTy t1 -> case lookupTyVal ts2 l2 of
            IsTy t2 -> IsTy2 t1 t2
coEnds sig g (CoNth _ co) (CNthPro c l1 l2) = case coEnds sig g co c of
    IsTy2 (TPro _ _ ts1) (TPro _ _ ts2) -> case lookupTyVal ts1 l1 of
        IsTy t1 -> case lookupTyVal ts2 l2 of
            IsTy t2 -> IsTy2 t1 t2
coEnds sig g (CoField j _ xs kos es co) (CField c ld lc lf _ _) = case coEnds sig g co c of
    IsTy2 (TCon _ ts1) (TCon _ ts2) -> case slotVal sig ld lc lf of
        SlotVal slots f ->
            IsTy2
                (substParams (appendTys ts1 (envTys slots xs es)) f)
                (substParams (appendTys ts2 (envTys slots xs (pushEsOrd (slotOrder slots) j co xs Zero kos es kos es))) f)
coEnds sig g (CoFieldR j _ xs kos es rco) (CFieldR r ld lc eqs _ _ _ _) = case rcoEnds sig g rco r of
    IsTy2 (TCon _ ts1) (TCon _ ts2) -> case slotVal sig ld lc (eqSlotLookup eqs) of
        SlotVal slots f ->
            IsTy2
                (substParams (appendTys ts1 (envTys slots xs es)) f)
                (substParams (appendTys ts2 (envTys slots xs (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es))) f)
coEnds sig g (CoCoArrL rco) (CCoArrL r _ _) = case rcoEnds sig g rco r of
    IsTy2 (TCoArr t1 _ _) (TCoArr t2 _ _) -> IsTy2 t1 t2
coEnds sig g (CoCoArrR rco) (CCoArrR r _ _) = case rcoEnds sig g rco r of
    IsTy2 (TCoArr _ t1 _) (TCoArr _ t2 _) -> IsTy2 t1 t2

-- | A retained copy of two erased lists of types.
type IsTys2 :: List Ty -> List Ty -> Type
data IsTys2 ts1 ts2 where
    IsTys2 :: foreach (us1 :: List Ty) (us2 :: List Ty) -> IsTys2 us1 us2

-- | 'coEnds' on each coercion of a list.
coEndsArgs :: foreach (sig :: Sig) (g :: List Entry) (kos :: List Co) -> CoArgs sig g kos ts1 ts2 -> IsTys2 ts1 ts2
coEndsArgs _ _ [] CoArgsNil = IsTys2 [] []
coEndsArgs sig g (co : kos) (CoArgsCons c cs) = case coEnds sig g co c of
    IsTy2 t1 t2 -> case coEndsArgs sig g kos cs of
        IsTys2 ts1 ts2 -> IsTys2 (t1 : ts1) (t2 : ts2)

-- | The two types of a representational coercion, from its derivation.
rcoEnds :: foreach (sig :: Sig) (g :: List Entry) (rco :: RCo) -> RCoHas sig g rco t1 t2 -> IsTy2 t1 t2
rcoEnds _ _ (RCoRefl t) RCRefl = IsTy2 t t
rcoEnds sig g (RCoSym r) (RCSym d) = case rcoEnds sig g r d of
    IsTy2 t1 t2 -> IsTy2 t2 t1
rcoEnds sig g (RCoTrans r1 r2) (RCTrans d1 d2) = case rcoEnds sig g r1 d1 of
    IsTy2 t1 _ -> case rcoEnds sig g r2 d2 of
        IsTy2 _ t3 -> IsTy2 t1 t3
rcoEnds sig g (RCoSub co) (RCSub d) = coEnds sig g co d
rcoEnds sig _ (RCoNew d ts) (RCNew ld _) = case lookupVal sig ld of
    Got decl Refl -> case decl of
        MkNewDecl _ rep -> IsTy2 (TCon d ts) (substParams ts rep)
rcoEnds sig g (RCoArr r1 r2) (RCArr d1 d2) = case rcoEnds sig g r1 d1 of
    IsTy2 a1 a2 -> case rcoEnds sig g r2 d2 of
        IsTy2 b1 b2 -> IsTy2 (TArr a1 b1) (TArr a2 b2)
rcoEnds sig g (RCoAll k r) (RCAll _ d) = case rcoEnds sig (EType k : g) r d of
    IsTy2 b1 b2 -> IsTy2 (TAll k b1) (TAll k b2)
rcoEnds sig g (RCoPi a r) (RCPi _ d) = case rcoEnds sig (ERet a : g) r d of
    IsTy2 b1 b2 -> IsTy2 (TPi a b1) (TPi a b2)
rcoEnds sig g (RCoCon d rargs) (RCCon _ _ drs) = case rcoArgsEnds sig g rargs drs of
    IsTys2 ts1 ts2 -> IsTy2 (TCon d ts1) (TCon d ts2)
rcoEnds sig g (RCoDom r) (RCDom d) = case rcoEnds sig g r d of
    IsTy2 (TArr a1 _) (TArr a2 _) -> IsTy2 a1 a2
rcoEnds sig g (RCoCod r) (RCCod d) = case rcoEnds sig g r d of
    IsTy2 (TArr _ b1) (TArr _ b2) -> IsTy2 b1 b2
rcoEnds sig g (RCoInst r t) (RCInst d _) = case rcoEnds sig g r d of
    IsTy2 (TAll _ b1) (TAll _ b2) -> IsTy2 (instTy b1 t) (instTy b2 t)
rcoEnds sig g (RCoPiDom r) (RCPiDom d) = case rcoEnds sig g r d of
    IsTy2 (TPi a1 _) (TPi a2 _) -> IsTy2 a1 a2
rcoEnds sig g (RCoInstR r e) (RCInstR d _) = case rcoEnds sig g r d of
    IsTy2 (TPi _ b1) (TPi _ b2) -> IsTy2 (instTm b1 (ECastR e (RCoSym (RCoPiDom r)))) (instTm b2 e)
rcoEnds sig g (RCoCoInst r co) (RCCoInst d _) = case rcoEnds sig g r d of
    IsTy2 (TCoArr _ _ b1) (TCoArr _ _ b2) ->
        IsTy2
            (instCo b1 (CoTrans (CoCoArrL r) (CoTrans co (CoSym (CoCoArrR r)))))
            (instCo b2 co)
rcoEnds sig g (RCoField j _ xs kos es r) (RCField d ld lc lf _ _) = case rcoEnds sig g r d of
    IsTy2 (TCon _ ts1) (TCon _ ts2) -> case slotVal sig ld lc lf of
        SlotVal slots f ->
            IsTy2
                (substParams (appendTys ts1 (envTys slots xs es)) f)
                (substParams (appendTys ts2 (envTys slots xs (pushEsOrdR (slotOrder slots) j r xs Zero kos es kos es))) f)

-- | 'rcoEnds' on the arguments of 'RCoCon'.
rcoArgsEnds :: foreach (sig :: Sig) (g :: List Entry) (rargs :: List RArg) -> RCoArgs sig g rargs rs ts1 ts2 -> IsTys2 ts1 ts2
rcoArgsEnds _ _ [] RCoArgsNil = IsTys2 [] []
rcoArgsEnds sig g (RANom co : rargs) (RCoArgsNom c rest) = case coEnds sig g co c of
    IsTy2 t1 t2 -> case rcoArgsEnds sig g rargs rest of
        IsTys2 ts1 ts2 -> IsTys2 (t1 : ts1) (t2 : ts2)
rcoArgsEnds sig g (RARep r : rargs) (RCoArgsRep d rest) = case rcoEnds sig g r d of
    IsTy2 t1 t2 -> case rcoArgsEnds sig g rargs rest of
        IsTys2 ts1 ts2 -> IsTys2 (t1 : ts1) (t2 : ts2)
rcoArgsEnds sig g (RAPhant t1 t2 : rargs) (RCoArgsPhant rest) = case rcoArgsEnds sig g rargs rest of
    IsTys2 ts1 ts2 -> IsTys2 (t1 : ts1) (t2 : ts2)

-- | A constructor telescope and one of its slot types, as retained values.
type SlotVal :: List Slot -> Ty -> Type
data SlotVal slots f where
    SlotVal :: foreach (ss :: List Slot) (u :: Ty) -> SlotVal ss u

-- | Look up a constructor telescope and one slot type from the signature.
slotVal ::
    forall d ks cs j slots k f.
    foreach (sig :: Sig) ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon slots) ->
    Lookup (slotsTys slots) k f ->
    SlotVal slots f
slotVal sig ld lc lf = case lookupVal sig ld of
    Got decl Refl -> case decl of
        MkDecl _ cs' -> case lookupVal cs' lc of
            Got con Refl -> case con of
                MkCon ss -> case lookupTyVal (slotsTys ss) lf of
                    IsTy u -> SlotVal ss u

-- | A slot type from the signature, as a retained value.
fieldVal ::
    forall d ks cs j con k f.
    foreach (sig :: Sig) ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j con ->
    Lookup (conSlots con) k f ->
    IsTy f
fieldVal sig ld lc lf = case lookupVal sig ld of
    Got decl Refl -> case decl of
        MkDecl _ cs' -> case lookupVal cs' lc of
            Got con Refl -> lookupTyVal (conSlots con) lf

-- | Retained parts of @TArr a b@.
type ArrParts :: Ty -> Type
data ArrParts t where
    ArrParts :: foreach (a :: Ty) (b :: Ty) -> ArrParts (TArr a b)

-- | Extract @a@ and @b@ of @TArr a b@.
arrParts :: IsTy (TArr a b) -> ArrParts (TArr a b)
arrParts (IsTy (TArr a b)) = ArrParts a b

-- | Retained parts of @TPi a b@.
type PiParts :: Ty -> Type
data PiParts t where
    PiParts :: foreach (a :: Ty) (b :: Ty) -> PiParts (TPi a b)

-- | Extract @a@ and @b@ of @TPi a b@.
piParts :: IsTy (TPi a b) -> PiParts (TPi a b)
piParts (IsTy (TPi a b)) = PiParts a b

-- | Retained parts of @TAll k b@.
type AllParts :: Ty -> Type
data AllParts t where
    AllParts :: foreach (k :: Kind) (b :: Ty) -> AllParts (TAll k b)

-- | Extract @k@ and @b@ of @TAll k b@.
allParts :: IsTy (TAll k b) -> AllParts (TAll k b)
allParts (IsTy (TAll k b)) = AllParts k b

-- | Retained parts of @TCoArr t1 t2 b@.
type CoArrParts :: Ty -> Type
data CoArrParts t where
    CoArrParts :: foreach (t1 :: Ty) (t2 :: Ty) (b :: Ty) -> CoArrParts (TCoArr t1 t2 b)

-- | Extract @t1@, @t2@ and @b@ of @TCoArr t1 t2 b@.
coArrParts :: IsTy (TCoArr t1 t2 b) -> CoArrParts (TCoArr t1 t2 b)
coArrParts (IsTy (TCoArr t1 t2 b)) = CoArrParts t1 t2 b

-- | Retained parts of @TCon d ts@.
type ConParts :: Ty -> Type
data ConParts t where
    ConParts :: foreach (d :: Nat) (ts :: List Ty) -> ConParts (TCon d ts)

-- | Extract @d@ and @ts@ of @TCon d ts@.
conParts :: IsTy (TCon d ts) -> ConParts (TCon d ts)
conParts (IsTy (TCon d ts)) = ConParts d ts

-- | Retained parts of @TPro d i ts@.
type ProParts :: Ty -> Type
data ProParts t where
    ProParts :: foreach (d :: Nat) (i :: Nat) (ts :: List Ty) -> ProParts (TPro d i ts)

-- | Extract @d@, @i@ and @ts@ of @TPro d i ts@.
proParts :: IsTy (TPro d i ts) -> ProParts (TPro d i ts)
proParts (IsTy (TPro d i ts)) = ProParts d i ts

-- | The domain of a function type, as a retained value.
arrDom :: IsTy (TArr a b) -> IsTy a
arrDom (IsTy (TArr a _)) = IsTy a

-- | The result of a function type, as a retained value.
arrResult :: IsTy (TArr a b) -> IsTy b
arrResult (IsTy (TArr _ b)) = IsTy b

-- | The domain of a dependent function type, as a retained value.
piDom :: IsTy (TPi a b) -> IsTy a
piDom (IsTy (TPi a _)) = IsTy a

-- | The body of a dependent function type, as a retained value.
piBody :: IsTy (TPi a b) -> IsTy b
piBody (IsTy (TPi _ b)) = IsTy b

-- | The body of a universal type, as a retained value.
allBody :: IsTy (TAll k b) -> IsTy b
allBody (IsTy (TAll _ b)) = IsTy b

-- | The left index type of a coercion function type, as a retained value.
coArrL :: IsTy (TCoArr t1 t2 b) -> IsTy t1
coArrL (IsTy (TCoArr t1 _ _)) = IsTy t1

-- | The right index type of a coercion function type, as a retained value.
coArrR :: IsTy (TCoArr t1 t2 b) -> IsTy t2
coArrR (IsTy (TCoArr _ t2 _)) = IsTy t2

-- | The body of a coercion function type, as a retained value.
coArrBody :: IsTy (TCoArr t1 t2 b) -> IsTy b
coArrBody (IsTy (TCoArr _ _ b)) = IsTy b

-- | The arguments of a datatype type, as a retained value.
conArgs :: IsTy (TCon d ts) -> IsTys ts
conArgs (IsTy (TCon _ ts)) = IsTys ts

-- | The arguments of a promoted constructor, as a retained value.
proArgs :: IsTy (TPro d i ts) -> IsTys ts
proArgs (IsTy (TPro _ _ ts)) = IsTys ts

-- | The well-formedness of a datatype declaration of a well-formed signature.
wfDeclAt :: WfDecls sig ds -> Lookup ds d (MkDecl ks cs) -> WfCons sig ks cs
wfDeclAt WfDeclsNil l = case l of {}
wfDeclAt (WfDeclsCons _ wc _) Here = wc
wfDeclAt (WfDeclsCons _ _ wd) (There l) = wfDeclAt wd l
wfDeclAt (WfDeclsNew _ wd) (There l) = wfDeclAt wd l

-- | Role evidence for an algebraic datatype declaration in a role-checked signature.
type RolesDeclAt :: RoleTable -> RoleTable -> Nat -> List Kind -> List Con -> Type
data RolesDeclAt rt rts d ks cs where
    RolesDeclAt :: Lookup rts d rs -> RoleLen ks rs -> RoleCons rt rs cs -> RolesDeclAt rt rts d ks cs

-- | Extract role evidence for a datatype declaration.
rolesDeclAt :: RolesOk sig rt ds rts -> Lookup ds d (MkDecl ks cs) -> RolesDeclAt rt rts d ks cs
rolesDeclAt RolesNil l = case l of {}
rolesDeclAt (RolesDecl rl rc _) Here = RolesDeclAt Here rl rc
rolesDeclAt (RolesDecl _ _ rest) (There l) = case rolesDeclAt rest l of
    RolesDeclAt lr rl rc -> RolesDeclAt (There lr) rl rc
rolesDeclAt (RolesNew _ _ rest) (There l) = case rolesDeclAt rest l of
    RolesDeclAt lr rl rc -> RolesDeclAt (There lr) rl rc

-- | Role evidence for a newtype declaration in a role-checked signature.
type RolesNewAt :: RoleTable -> RoleTable -> Nat -> List Kind -> Ty -> Type
data RolesNewAt rt rts d ks rep where
    RolesNewAt :: Lookup rts d rs -> RoleLen ks rs -> RoleTy rt rs rep RRep -> RolesNewAt rt rts d ks rep

-- | Extract role evidence for a newtype declaration.
rolesNewAt :: RolesOk sig rt ds rts -> Lookup ds d (MkNewDecl ks rep) -> RolesNewAt rt rts d ks rep
rolesNewAt RolesNil l = case l of {}
rolesNewAt (RolesDecl _ _ rest) (There l) = case rolesNewAt rest l of
    RolesNewAt lr rl rrep -> RolesNewAt (There lr) rl rrep
rolesNewAt (RolesNew rl rrep _) Here = RolesNewAt Here rl rrep
rolesNewAt (RolesNew _ _ rest) (There l) = case rolesNewAt rest l of
    RolesNewAt lr rl rrep -> RolesNewAt (There lr) rl rrep

-- | The well-formedness of the fields of a constructor.
wfConAt :: WfCons sig ks cs -> Lookup cs i con -> WfCon sig ks con
wfConAt WfConsNil l = case l of {}
wfConAt (WfConsCons wf _) Here = wf
wfConAt (WfConsCons _ wc) (There l) = wfConAt wc l

-- | The constructors of an index datatype, with the flags of the signature.
type IdxConsOf :: Sig -> List Con -> Type
data IdxConsOf sig cs where
    IdxConsOf :: IdxFlags sig fl sig fl -> IdxCons sig fl cs -> IdxConsOf sig cs

-- | The constructors of an index datatype are index constructors.
idxConsOf :: IdxDecl sig d -> Lookup sig d (MkDecl ks cs) -> IdxConsOf sig cs
idxConsOf (MkIdxDecl flags lf) ld = case flagsAt flags ld lf of
    FlagIdx ic -> IdxConsOf flags ic

-- | The declaration at a marked position.
type FlagAt :: Sig -> List Bool -> Decl -> Type
data FlagAt sig fl decl where
    FlagIdx :: IdxCons sig fl cs -> FlagAt sig fl (MkDecl [] cs)

-- | A marked declaration is an index declaration.
flagsAt :: IdxFlags sig fl ds fs -> Lookup ds d decl -> Lookup fs d True -> FlagAt sig fl decl
flagsAt IFNil ld _ = case ld of {}
flagsAt (IFIdx ic _) Here Here = FlagIdx ic
flagsAt (IFNot _) Here lf = case lf of {}
flagsAt (IFIdx _ rest) (There ld) (There lf) = flagsAt rest ld lf
flagsAt (IFNot rest) (There ld) (There lf) = flagsAt rest ld lf

-- | The fields of a constructor of an index datatype, with their telescope.
type IdxFieldsOf :: Sig -> List Bool -> List Slot -> Type
data IdxFieldsOf sig fl slots where
    IdxFieldsOf :: FieldsOf slots fs -> IdxFields sig fl fs -> IdxFieldsOf sig fl slots

-- | The fields of a constructor of an index datatype. See 'IdxFieldsOf'.
idxFieldsOfAt :: IdxCons sig fl cs -> Lookup cs j (MkCon slots) -> IdxFieldsOf sig fl slots
idxFieldsOfAt IdxConsNil lc = case lc of {}
idxFieldsOfAt (IdxConsCons fo fs _) Here = IdxFieldsOf fo fs
idxFieldsOfAt (IdxConsCons _ _ ic) (There lc) = idxFieldsOfAt ic lc

-- | A shift keeps the entry kind of a type.
tyEntryKindShift :: forall (c :: Nat). foreach (t :: Ty) -> tyEntryKind (shiftTy c t) :~: tyEntryKind t
tyEntryKindShift (TCon _ []) = Refl
tyEntryKindShift (TCon _ (_ : _)) = Refl
tyEntryKindShift (TVar _) = Refl
tyEntryKindShift (TArr _ _) = Refl
tyEntryKindShift (TAll _ _) = Refl
tyEntryKindShift (TPi _ _) = Refl
tyEntryKindShift (TCoArr _ _ _) = Refl
tyEntryKindShift (TPro _ _ _) = Refl
tyEntryKindShift (TTm _) = Refl

-- | A shift keeps the kind of an entry.
entryKindShift :: forall (c :: Nat). foreach (en :: Entry) -> entryKind (shiftEntry c en) :~: entryKind en
entryKindShift (EType _) = Refl
entryKindShift (ETypeR _) = Refl
entryKindShift (ETerm t) = tyEntryKindShift @c t
entryKindShift (ERet t) = tyEntryKindShift @c t
entryKindShift (ECoer _ _) = Refl

-- | The kind of the entry at a position is at that position of the entry kinds.
entryKindAt :: foreach (ps :: List Entry) -> LookupEntry ps x en -> Lookup (entryKinds ps) x (entryKind en)
entryKindAt (en : _) EHere = case entryKindShift @Zero en of
    Refl -> Here
entryKindAt (_ : g) (EThere l) = case entryAt g l of
    IsEntry en' -> case entryKindShift @Zero en' of
        Refl -> There (entryKindAt g l)
entryKindAt [] l = case l of {}

-- | The entry kinds of a parameter context are its kinds.
entryKindsParamCtx :: foreach (ks :: List Kind) -> entryKinds (paramCtx ks) :~: ks
entryKindsParamCtx [] = Refl
entryKindsParamCtx (_ : ks) = case entryKindsParamCtx ks of
    Refl -> Refl

-- | The entry kinds of a context with one more entry at the end.
entryKindsSnoc ::
    foreach (ps :: List Entry) (en :: Entry) ->
    entryKinds (snocEntry ps en) :~: appendKinds (entryKinds ps) [entryKind en]
entryKindsSnoc [] _ = Refl
entryKindsSnoc (_ : ps) en = case entryKindsSnoc ps en of
    Refl -> Refl

{- | At a construction with no existential types and no coercions, the forms
at its tags are the forms of its fields.
-}
reflectFieldsOk ::
    SlotsOk sig g slots [] [] es env ->
    reflectFields (slotOrder slots) es :~: reflects es
reflectFieldsOk SlotsNil = Refl
reflectFieldsOk (SlotsField _ rest) = case reflectFieldsOk rest of
    Refl -> Refl
reflectFieldsOk (SlotsFieldR _ rest) = case reflectFieldsOk rest of
    Refl -> Refl
