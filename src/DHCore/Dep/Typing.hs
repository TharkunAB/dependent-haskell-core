{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The judgments of the second kernel: kinding, coercions, index terms and
typing for the Dependent Core of the fork, with expressions in types (slice
1b of PLAN.md). This module is the specification. See Note [Contexts are
telescopes], Note [Expressions in types and their kinds], Note [Index
datatypes] and Note [Retained matches].
-}
module DHCore.Dep.Typing (
    Eqn (..),
    Slot (..),
    Con (..),
    Decl (..),
    Sig,
    Lookup (..),
    LE (..),
    LTNat,
    NoTmTy (..),
    NoTmTys (..),
    Role (..),
    RoleTable,
    composeRole (..),
    rolesOf (..),
    snocRole (..),
    FieldsOf (..),
    Is (..),
    Is2 (..),
    lookupVal (..),
    Entry (..),
    shiftEntry (..),
    substEntry (..),
    relEntry (..),
    relCtx (..),
    LookupEntry (..),
    IdxFlags (..),
    IdxDecl (..),
    IdxCons (..),
    IdxFields (..),
    WfKind (..),
    HasKind (..),
    KArgs (..),
    KFields (..),
    CoHas (..),
    CoArgs (..),
    EqSlotAt (..),
    RoleGe (..),
    RoleTy (..),
    RoleTys (..),
    RoleArgs (..),
    RoleLen (..),
    RoleSlots (..),
    RoleCons (..),
    RolesOk (..),
    RolesSig,
    RCoHas (..),
    RCoArgs (..),
    HasType (..),
    SlotsOk (..),
    AltsOk (..),
    AltsROk (..),
    paramCtx (..),
    snocEntry (..),
    entryKind (..),
    tyEntryKind (..),
    entryKinds (..),
    WfSig,
    WfDecls (..),
    WfNew (..),
    WfCons (..),
    WfCon (..),
    WfKinds (..),
    WfSlots (..),
    TyHead (..),
    Apart (..),
) where

import DHCore.Dep.Fresh (FreshTy, Neq)
import DHCore.Dep.Sig
import DHCore.Dep.Step (Step, pushEsOrd, pushEsOrdR)
import DHCore.Dep.Syntax
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:))
import GHC.List (List)

{- Note [Contexts are telescopes]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A context is a list of entries; index 0 is the most recent entry. The types
of an entry are relative to the entries after it in the list (the entries
that were in scope when it was bound). A binder conses its entry without a
change to the rest. A lookup at position @x@ shifts the entry @x + 1@ times
('LookupEntry'), so that its types are relative to the whole context.
-}

{- Note [Expressions in types and their kinds]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
As in Pico (Eisenberg's thesis, chapter 5), any expression of an index
datatype can occur in a type (Note [Expressions in types] in
"DHCore.Dep.Syntax"). A variable of an index datatype type has the kind of
its datatype ('KVarR' for a retained variable, 'KVarO' for an ordinary one),
and 'TTm' @e@ has the kind @KIdx d@ when @e@ has the type @TCon d []@
and 'TTm' @e@ is its canonical form ('KTm'), with @e@ checked in @Rel(Γ)@
(Note [Relevance in types]). So kinding and typing depend
on each other, and a kinded type is canonical (Note [Type variables in
expressions] in "DHCore.Dep.Syntax").

The type form of an expression is 'reflect': a variable, a constructor tree,
or 'TTm' of the expression. A retained function binds a term of any type
of kind 'KType' ('KPi', 'TyLamR'). Only an expression used as an index
needs an index datatype type ('KTm', 'KVarR', 'KVarO'). The argument of a
dependent application has the domain type, and the rule gives the body
type with the argument ('instTm'). A retained match types its alternatives
against an index and a coercion from that index to the form of its
scrutinee.

The rules for an ordinary lambda and a @let@ remove the binder from the
body type ('lowerTy'), so they check that the binder does not occur in it
('FreshTy'). The rule for a coercion application substitutes the coercion
('instCo'), because an expression in a type can mention a coercion
variable.

Equality of types stays syntactic; a cast needs a coercion. The coercion
'CoStep' relates an expression in a type to its reduct, as in Pico, where
equality includes beta reduction (section 5.8.7); only the reduction makes
it.
-}

{- Note [Retained matches]
~~~~~~~~~~~~~~~~~~~~~~~~~~
In the fork's Core, an alternative of a match on a retained index binds the
fields and a coercion @scrut ~# C fields@. Here an alternative of 'ECaseR'
is a retained function of the fields and then a function of that coercion;
'altTy' gives its type, against the index @i@ of the match. The match
carries @i@ and a coercion from @i@ to the form of its scrutinee. A match on
a constructor tree gives this coercion to the alternative, and a step of
the scrutinee extends it with 'CoStep'. The importer gives @i = reflect
scrut@ and the reflexive coercion. See PLAN.md (slice 1b) for why the index
is not the scrutinee itself, as in Pico.
-}

-- | An entry of a context.
data Entry
    = -- | A type variable of a kind.
      EType Kind
    | -- | An ordinary term variable of a type.
      ETerm Ty
    | -- | A retained term variable of a type.
      ERet Ty
    | -- | A coercion variable for @t1 ~ t2@.
      ECoer Ty Ty
    | {- | A type variable of the kind @KIdx d@, relevant: the variable can
      occur in expressions. Only 'relCtx' makes it. See Note [Relevance in
      types].
      -}
      ETypeR Nat
    deriving (Eq, Show)

-- | Make a gap at position @c@ in the types of an entry.
shiftEntry :: Nat -> Entry -> Entry
shiftEntry _ (EType k) = EType k
shiftEntry c (ETerm a) = ETerm (shiftTy c a)
shiftEntry c (ERet a) = ERet (shiftTy c a)
shiftEntry c (ECoer t1 t2) = ECoer (shiftTy c t1) (shiftTy c t2)
shiftEntry _ (ETypeR d) = ETypeR d

-- | Substitute at position @c@ in the types of an entry.
substEntry :: Nat -> Repl -> Entry -> Entry
substEntry _ _ (EType k) = EType k
substEntry c s (ETerm a) = ETerm (substTy c s a)
substEntry c s (ERet a) = ERet (substTy c s a)
substEntry c s (ECoer t1 t2) = ECoer (substTy c s t1) (substTy c s t2)
substEntry _ _ (ETypeR d) = ETypeR d

{- Note [Relevance in types]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~
As in Pico (Eisenberg's thesis, section 5.3), only a relevant variable can
occur in an expression ('Ty_Var' needs "a:Rel κ ∈ Γ"). A type variable is
irrelevant: it does not exist at run time. A type and the premises of a
coercion do not exist at run time either, so Pico checks them in @Rel(Γ)@,
"marking all variables relevant": "all premises involving coercions use
Rel(Γ), as all coercions are erased and are thus irrelevant".

The kernel checks the expression of a type ('KTm') and the reduct of a
reduction coercion ('CStep') in 'relCtx' @g@, where a type variable of the
kind @KIdx d@ becomes 'ETypeR' @d@. Such a variable has the kind @KIdx d@
('KVarTR') and, as an expression, the type @TCon d []@ ('TyVarTR'). Other
entries do not change: a type variable of kind 'Type' has no expression,
and a coercion premise mentions expressions only through types and
'CStep'. So @forall n m. Tag (plus n m)@ is well kinded, but the body of
@forall n. ...@ cannot use @n@ as an expression.

'ETypeR' carries no evidence that @d@ is an index datatype. Its variable
rules do not need it: a substitution for an 'ETypeR' variable gives a kinded
type and its typed canonical expression ('HitTypeR' in "DHCore.Dep.Subst"),
so the substitution lemma needs no 'reflectKind' for it. NOTES.md records
why the kernel has this entry form and not a well-formedness invariant of
the context.
-}

-- | The relevant form of an entry. See Note [Relevance in types].
relEntry :: Entry -> Entry
relEntry (EType KType) = EType KType
relEntry (EType (KIdx d)) = ETypeR d
relEntry (ETerm a) = ETerm a
relEntry (ERet a) = ERet a
relEntry (ECoer t1 t2) = ECoer t1 t2
relEntry (ETypeR d) = ETypeR d

-- | @Rel(Γ)@: every entry in its relevant form. See Note [Relevance in types].
relCtx :: List Entry -> List Entry
relCtx [] = []
relCtx (en : g) = relEntry en : relCtx g

{- | @LookupEntry g x en@: the entry at position @x@ of the context @g@ is
@en@, with its types relative to the whole context. See Note [Contexts are
telescopes].
-}
type LookupEntry :: List Entry -> Nat -> Entry -> Type
data LookupEntry g x en where
    EHere :: LookupEntry (en : g) Zero (shiftEntry Zero en)
    EThere :: LookupEntry g x en -> LookupEntry (b : g) (Succ x) (shiftEntry Zero en)

{- Note [Index datatypes]
~~~~~~~~~~~~~~~~~~~~~~~~
An index datatype has no parameters, and each field of each constructor is
an index datatype. The definition is recursive (@Nat@ has a field of type
@Nat@), so the signature gets flags: 'IdxFlags' checks, once, that each
marked declaration has no parameters and that its fields are marked
datatypes. 'IdxDecl' is this check and the mark of one datatype. A
substitution can put any expression of an index datatype into a type, and
its type form must be well kinded: for a constructor tree this needs the
index evidence of the datatypes of its fields, at every depth, which the
flags give.
-}

{- | @IdxFlags sig fl ds fs@: the flags @fs@ for the declarations @ds@ are
correct for the flags @fl@ of the whole signature @sig@. See Note [Index
datatypes].
-}
type IdxFlags :: Sig -> List Bool -> List Decl -> List Bool -> Type
data IdxFlags sig fl ds fs where
    IFNil :: IdxFlags sig fl [] []
    IFIdx :: IdxCons sig fl cs -> IdxFlags sig fl ds rest -> IdxFlags sig fl (MkDecl [] cs : ds) (True : rest)
    IFNot :: IdxFlags sig fl ds rest -> IdxFlags sig fl (decl : ds) (False : rest)

-- | @IdxDecl sig d@: datatype @d@ is an index datatype. See Note [Index datatypes].
type IdxDecl :: Sig -> Nat -> Type
data IdxDecl sig d where
    MkIdxDecl :: IdxFlags sig fl sig fl -> Lookup fl d True -> IdxDecl sig d

-- | The constructors of an index datatype.
type IdxCons :: Sig -> List Bool -> List Con -> Type
data IdxCons sig fl cs where
    IdxConsNil :: IdxCons sig fl []
    IdxConsCons :: FieldsOf slots fs -> IdxFields sig fl fs -> IdxCons sig fl cs -> IdxCons sig fl (MkCon slots : cs)

-- | The fields of a constructor of an index datatype: marked datatypes.
type IdxFields :: Sig -> List Bool -> List Ty -> Type
data IdxFields sig fl fs where
    IdxFieldsNil :: IdxFields sig fl []
    IdxFieldsCons ::
        Lookup sig d (MkDecl [] cs) ->
        Lookup fl d True ->
        IdxFields sig fl fs ->
        IdxFields sig fl (TCon d [] : fs)

-- | A well-formed kind.
type WfKind :: Sig -> Kind -> Type
data WfKind sig k where
    WfKType :: WfKind sig KType
    WfKIdx :: IdxDecl sig d -> WfKind sig (KIdx d)

{- | Kinding. See Note [Expressions in types and their kinds]. The domain of
a dependent function type has kind 'KType'.
-}
type HasKind :: Sig -> List Entry -> Ty -> Kind -> Type
data HasKind sig g t k where
    KVarT :: LookupEntry g x (EType k) -> HasKind sig g (TVar x) k
    KVarTR :: LookupEntry g x (ETypeR d) -> HasKind sig g (TVar x) (KIdx d)
    KVarR :: LookupEntry g x (ERet (TCon d [])) -> IdxDecl sig d -> HasKind sig g (TVar x) (KIdx d)
    KVarO :: LookupEntry g x (ETerm (TCon d [])) -> IdxDecl sig d -> HasKind sig g (TVar x) (KIdx d)
    KArr :: HasKind sig g a KType -> HasKind sig g b KType -> HasKind sig g (TArr a b) KType
    KAll :: WfKind sig k -> HasKind sig (EType k : g) b KType -> HasKind sig g (TAll k b) KType
    KPi :: HasKind sig g a KType -> HasKind sig (ERet a : g) b KType -> HasKind sig g (TPi a b) KType
    KCoArr ::
        HasKind sig g t1 k ->
        HasKind sig g t2 k ->
        HasKind sig (ECoer t1 t2 : g) b KType ->
        HasKind sig g (TCoArr t1 t2 b) KType
    KCon :: Lookup sig d (MkDecl ks cs) -> KArgs sig g ts ks -> HasKind sig g (TCon d ts) KType
    KNew :: Lookup sig d (MkNewDecl ks rep) -> KArgs sig g ts ks -> HasKind sig g (TCon d ts) KType
    KPro ::
        IdxDecl sig d ->
        Lookup sig d (MkDecl [] cs) ->
        Lookup cs i (MkCon slots) ->
        FieldsOf slots fs ->
        KFields sig g ts fs ->
        HasKind sig g (TPro d i ts) (KIdx d)
    KTm :: HasType sig (relCtx g) e (TCon d []) -> IdxDecl sig d -> reflect e :~: TTm e -> HasKind sig g (TTm e) (KIdx d)

-- | The arguments of a datatype at its parameter kinds.
type KArgs :: Sig -> List Entry -> List Ty -> List Kind -> Type
data KArgs sig g ts ks where
    KArgsNil :: KArgs sig g [] []
    KArgsCons :: HasKind sig g t k -> KArgs sig g ts ks -> KArgs sig g (t : ts) (k : ks)

-- | The index terms of a promoted constructor at its field types.
type KFields :: Sig -> List Entry -> List Ty -> List Ty -> Type
data KFields sig g ts fs where
    KFieldsNil :: KFields sig g [] []
    KFieldsCons :: HasKind sig g t (KIdx d) -> KFields sig g ts fs -> KFields sig g (t : ts) (TCon d [] : fs)

{- | Coercions: @CoHas sig g co t1 t2@ says that @co@ shows @t1 ~ t2@. The
rule for reflexivity does not check the kind of its type; the typing rules
that use a coercion do. 'CoStep', 'CoNth' and 'CoField' come from the
reduction (Note [Reduction with expressions in types] in
"DHCore.Dep.Step").
-}
type CoHas :: Sig -> List Entry -> Co -> Ty -> Ty -> Type
data CoHas sig g co t1 t2 where
    CRefl :: CoHas sig g (CoRefl t) t t
    CSym :: CoHas sig g co t1 t2 -> CoHas sig g (CoSym co) t2 t1
    CTrans :: CoHas sig g c1 t1 t2 -> CoHas sig g c2 t2 t3 -> CoHas sig g (CoTrans c1 c2) t1 t3
    CVar :: LookupEntry g x (ECoer t1 t2) -> CoHas sig g (CoVar x) t1 t2
    CCon :: CoArgs sig g kos ts1 ts2 -> CoHas sig g (CoCon d kos) (TCon d ts1) (TCon d ts2)
    CPro :: CoArgs sig g kos ts1 ts2 -> CoHas sig g (CoPro d i kos) (TPro d i ts1) (TPro d i ts2)
    CStep :: Step sig e e' -> HasType sig (relCtx g) e' (TCon d []) -> CoHas sig g (CoStep e e') (TTm e) (reflect e')
    CNthCon ::
        CoHas sig g co (TCon d1 ts1) (TCon d2 ts2) ->
        Lookup ts1 k t1 ->
        Lookup ts2 k t2 ->
        CoHas sig g (CoNth k co) t1 t2
    CNthPro ::
        CoHas sig g co (TPro d1 i1 ts1) (TPro d2 i2 ts2) ->
        Lookup ts1 k t1 ->
        Lookup ts2 k t2 ->
        CoHas sig g (CoNth k co) t1 t2
    CField ::
        CoHas sig g co (TCon d ts1) (TCon d ts2) ->
        Lookup sig d (MkDecl ks cs) ->
        Lookup cs j (MkCon slots) ->
        Lookup (slotsTys slots) k f ->
        NoTmTy f ->
        SlotsOk sig g slots xs kos es ts1 ->
        CoHas
            sig
            g
            (CoField j k xs kos es co)
            (substParams (appendTys ts1 (envTys slots xs es)) f)
            (substParams (appendTys ts2 (envTys slots xs (pushEsOrd (slotOrder slots) j co xs Zero kos es kos es))) f)
    CCall :: CoArgs sig g kos ts1 ts2 -> CoHas sig g (CoCall f kos) (reflect (applyArgs f (unreflects ts1))) (reflect (applyArgs f (unreflects ts2)))
    CArr ::
        CoHas sig g c1 a1 a2 ->
        CoHas sig g c2 b1 b2 ->
        CoHas sig g (CoArr c1 c2) (TArr a1 b1) (TArr a2 b2)
    CAll ::
        WfKind sig k ->
        CoHas sig (EType k : g) c b1 b2 ->
        CoHas sig g (CoAll k c) (TAll k b1) (TAll k b2)
    CPi ::
        HasKind sig g a KType ->
        CoHas sig (ERet a : g) c b1 b2 ->
        CoHas sig g (CoPi a c) (TPi a b1) (TPi a b2)
    CDom ::
        CoHas sig g co (TArr a1 b1) (TArr a2 b2) ->
        CoHas sig g (CoDom co) a1 a2
    CCod ::
        CoHas sig g co (TArr a1 b1) (TArr a2 b2) ->
        CoHas sig g (CoCod co) b1 b2
    CInst ::
        CoHas sig g co (TAll k b1) (TAll k b2) ->
        HasKind sig g t k ->
        CoHas sig g (CoInst co t) (instTy b1 t) (instTy b2 t)
    CFieldR ::
        RCoHas sig g rco (TCon d ts1) (TCon d ts2) ->
        Lookup sig d (MkDecl ks cs) ->
        Lookup cs j (MkCon slots) ->
        EqSlotAt slots k f ->
        NoTmTy f ->
        SlotsOk sig g slots xs kos es ts1 ->
        CoHas
            sig
            g
            (CoFieldR j k xs kos es rco)
            (substParams (appendTys ts1 (envTys slots xs es)) f)
            (substParams (appendTys ts2 (envTys slots xs (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es))) f)
    CCoArrL ::
        RCoHas sig g rco (TCoArr t1 t2 b1) (TCoArr u1 u2 b2) ->
        CoHas sig g (CoCoArrL rco) t1 u1
    CCoArrR ::
        RCoHas sig g rco (TCoArr t1 t2 b1) (TCoArr u1 u2 b2) ->
        CoHas sig g (CoCoArrR rco) t2 u2

-- | Witness that slot position @k@ of @slotsTys slots@ is one side of an equation slot.
type EqSlotAt :: List Slot -> Nat -> Ty -> Type
data EqSlotAt slots k f where
    EqSlotL :: EqSlotAt (SEq (MkEqn l r) : slots) Zero l
    EqSlotR :: EqSlotAt (SEq (MkEqn l r) : slots) (Succ Zero) r
    EqSlotSkipEx :: EqSlotAt slots k f -> EqSlotAt (SEx kd : slots) k f
    EqSlotSkipEq :: EqSlotAt slots k f -> EqSlotAt (SEq (MkEqn l r) : slots) (Succ (Succ k)) f
    EqSlotSkipField :: EqSlotAt slots k f -> EqSlotAt (SField t : slots) (Succ k) f
    EqSlotSkipFieldR :: EqSlotAt slots k f -> EqSlotAt (SRField t : slots) (Succ k) f

-- | 'CoHas' on each coercion of a list.
type CoArgs :: Sig -> List Entry -> List Co -> List Ty -> List Ty -> Type
data CoArgs sig g kos ts1 ts2 where
    CoArgsNil :: CoArgs sig g [] [] []
    CoArgsCons :: CoHas sig g co t1 t2 -> CoArgs sig g kos ts1 ts2 -> CoArgs sig g (co : kos) (t1 : ts1) (t2 : ts2)

{- Note [Representational coercions]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Representational coercions ('RCoHas') form a second judgment, separate from
nominal coercions ('CoHas'). No nominal consumer ('CoNth' on promoted
constructors, 'Apart', 'TyCaseR') accepts a representational coercion.

Each declaration in the signature has a list of parameter roles ('Role':
phantom, representational, or nominal). 'RolesSig' checks that a role table
is sound for the whole signature: every equation slot demands 'RNom', every
field slot and every newtype representation type demands 'RRep', and type
constructor arguments compose the outer demand with their declared roles
('composeRole'). Under 'RCoHas', 'RCCon' requires nominal coercions at
'RNom' parameters, representational coercions at 'RRep' parameters, and any
two types at 'RPhant' parameters.
-}

-- | @RoleGe r req@: a parameter of role @r@ satisfies a demand @req@.
type RoleGe :: Role -> Role -> Type
data RoleGe r req where
    RGPhant :: RoleGe r RPhant
    RGRep :: RoleGe RRep RRep
    RGNom :: RoleGe RNom req

-- | @RoleTy rt rs t req@: @t@ respects role demand @req@ in parameter roles @rs@.
type RoleTy :: RoleTable -> List Role -> Ty -> Role -> Type
data RoleTy rt rs t req where
    RTPhant :: RoleTy rt rs t RPhant
    RTVar :: Lookup rs x r -> RoleGe r req -> RoleTy rt rs (TVar x) req
    RTArr :: RoleTy rt rs a req -> RoleTy rt rs b req -> RoleTy rt rs (TArr a b) req
    RTAll :: RoleTy rt (RNom : rs) b req -> RoleTy rt rs (TAll k b) req
    RTPi :: RoleTy rt rs a RNom -> RoleTy rt (RNom : rs) b req -> RoleTy rt rs (TPi a b) req
    RTCoArr ::
        RoleTy rt rs t1 RNom ->
        RoleTy rt rs t2 RNom ->
        RoleTy rt (RNom : rs) b req ->
        RoleTy rt rs (TCoArr t1 t2 b) req
    RTCon ::
        Lookup rt d drs ->
        RoleArgs rt rs us drs req ->
        RoleTy rt rs (TCon d us) req
    RTPro :: RoleTys rt rs us RNom -> RoleTy rt rs (TPro d i us) req

-- | 'RoleTy' on each argument of a type constructor against its declared roles.
type RoleArgs :: RoleTable -> List Role -> List Ty -> List Role -> Role -> Type
data RoleArgs rt rs us drs req where
    RANil :: RoleArgs rt rs [] [] req
    RACons ::
        RoleTy rt rs u (composeRole req r) ->
        RoleArgs rt rs us drs req ->
        RoleArgs rt rs (u : us) (r : drs) req

-- | 'RoleTy' on each type of a list at one demand.
type RoleTys :: RoleTable -> List Role -> List Ty -> Role -> Type
data RoleTys rt rs us req where
    RTysNil :: RoleTys rt rs [] req
    RTysCons :: RoleTy rt rs u req -> RoleTys rt rs us req -> RoleTys rt rs (u : us) req

-- | A role list has the same length as a parameter kind list.
type RoleLen :: List Kind -> List Role -> Type
data RoleLen ks rs where
    RLNil :: RoleLen [] []
    RLCons :: RoleLen ks rs -> RoleLen (k : ks) (r : rs)

-- | Role checking on the slots of a constructor telescope.
type RoleSlots :: RoleTable -> List Role -> List Slot -> Type
data RoleSlots rt rs slots where
    RSNil :: RoleSlots rt rs []
    RSEx :: RoleSlots rt (snocRole rs RNom) slots -> RoleSlots rt rs (SEx k : slots)
    RSEq ::
        RoleTy rt rs l RNom ->
        RoleTy rt rs r RNom ->
        RoleSlots rt rs slots ->
        RoleSlots rt rs (SEq (MkEqn l r) : slots)
    RSField ::
        RoleTy rt rs f RRep ->
        RoleSlots rt rs slots ->
        RoleSlots rt rs (SField f : slots)
    RSFieldR ::
        RoleSlots rt (snocRole rs RNom) slots ->
        RoleSlots rt rs (SRField (TCon d []) : slots)

-- | Role checking on each constructor of a datatype.
type RoleCons :: RoleTable -> List Role -> List Con -> Type
data RoleCons rt rs cs where
    RCNil :: RoleCons rt rs []
    RCCons :: RoleSlots rt rs slots -> RoleCons rt rs cs -> RoleCons rt rs (MkCon slots : cs)

-- | Role checking on a list of declarations against the role table @rt@.
type RolesOk :: Sig -> RoleTable -> List Decl -> RoleTable -> Type
data RolesOk sig rt ds rts where
    RolesNil :: RolesOk sig rt [] []
    RolesDecl ::
        RoleLen ks rs ->
        RoleCons rt rs cs ->
        RolesOk sig rt ds rts ->
        RolesOk sig rt (MkDecl ks cs : ds) (rs : rts)
    RolesNew ::
        RoleLen ks rs ->
        RoleTy rt rs rep RRep ->
        RolesOk sig rt ds rts ->
        RolesOk sig rt (MkNewDecl ks rep : ds) (rs : rts)

-- | A sound role table for the whole signature. See Note [Representational coercions].
type RolesSig :: Sig -> RoleTable -> Type
type RolesSig sig rt = RolesOk sig rt sig rt

{- | Representational coercions: @RCoHas sig g rco t1 t2@ says that @rco@
shows @t1 ~R t2@. See Note [Representational coercions].
-}
type RCoHas :: Sig -> List Entry -> RCo -> Ty -> Ty -> Type
data RCoHas sig g rco t1 t2 where
    RCRefl :: RCoHas sig g (RCoRefl t) t t
    RCSym :: RCoHas sig g rco t1 t2 -> RCoHas sig g (RCoSym rco) t2 t1
    RCTrans :: RCoHas sig g r1 t1 t2 -> RCoHas sig g r2 t2 t3 -> RCoHas sig g (RCoTrans r1 r2) t1 t3
    RCSub :: CoHas sig g co t1 t2 -> RCoHas sig g (RCoSub co) t1 t2
    RCNew ::
        Lookup sig d (MkNewDecl ks rep) ->
        KArgs sig g ts ks ->
        RCoHas sig g (RCoNew d ts) (TCon d ts) (substParams ts rep)
    RCArr ::
        RCoHas sig g r1 a1 a2 ->
        RCoHas sig g r2 b1 b2 ->
        RCoHas sig g (RCoArr r1 r2) (TArr a1 b1) (TArr a2 b2)
    RCAll ::
        WfKind sig k ->
        RCoHas sig (EType k : g) r b1 b2 ->
        RCoHas sig g (RCoAll k r) (TAll k b1) (TAll k b2)
    RCPi ::
        HasKind sig g a KType ->
        RCoHas sig (ERet a : g) r b1 b2 ->
        RCoHas sig g (RCoPi a r) (TPi a b1) (TPi a b2)
    RCCon ::
        RolesSig sig rt ->
        Lookup rt d rs ->
        RCoArgs sig g rargs rs ts1 ts2 ->
        RCoHas sig g (RCoCon d rargs) (TCon d ts1) (TCon d ts2)
    RCDom ::
        RCoHas sig g rco (TArr a1 b1) (TArr a2 b2) ->
        RCoHas sig g (RCoDom rco) a1 a2
    RCCod ::
        RCoHas sig g rco (TArr a1 b1) (TArr a2 b2) ->
        RCoHas sig g (RCoCod rco) b1 b2
    RCInst ::
        RCoHas sig g rco (TAll k b1) (TAll k b2) ->
        HasKind sig g t k ->
        RCoHas sig g (RCoInst rco t) (instTy b1 t) (instTy b2 t)
    RCPiDom ::
        RCoHas sig g rco (TPi a1 b1) (TPi a2 b2) ->
        RCoHas sig g (RCoPiDom rco) a1 a2
    RCInstR ::
        RCoHas sig g rco (TPi a1 b1) (TPi a2 b2) ->
        HasType sig g e a2 ->
        RCoHas sig g (RCoInstR rco e) (instTm b1 (ECastR e (RCoSym (RCoPiDom rco)))) (instTm b2 e)
    RCCoInst ::
        RCoHas sig g rco (TCoArr t1 t2 b1) (TCoArr u1 u2 b2) ->
        CoHas sig g co u1 u2 ->
        RCoHas
            sig
            g
            (RCoCoInst rco co)
            (instCo b1 (CoTrans (CoCoArrL rco) (CoTrans co (CoSym (CoCoArrR rco)))))
            (instCo b2 co)
    RCField ::
        RCoHas sig g rco (TCon d ts1) (TCon d ts2) ->
        Lookup sig d (MkDecl ks cs) ->
        Lookup cs j (MkCon slots) ->
        Lookup (slotsTys slots) k f ->
        NoTmTy f ->
        SlotsOk sig g slots xs kos es ts1 ->
        RCoHas
            sig
            g
            (RCoField j k xs kos es rco)
            (substParams (appendTys ts1 (envTys slots xs es)) f)
            (substParams (appendTys ts2 (envTys slots xs (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es))) f)

-- | 'RCoHas' on the role-tagged arguments of 'RCoCon'.
type RCoArgs :: Sig -> List Entry -> List RArg -> List Role -> List Ty -> List Ty -> Type
data RCoArgs sig g rargs rs ts1 ts2 where
    RCoArgsNil :: RCoArgs sig g [] [] [] []
    RCoArgsNom ::
        CoHas sig g co t1 t2 ->
        RCoArgs sig g rargs rs ts1 ts2 ->
        RCoArgs sig g (RANom co : rargs) (RNom : rs) (t1 : ts1) (t2 : ts2)
    RCoArgsRep ::
        RCoHas sig g rco t1 t2 ->
        RCoArgs sig g rargs rs ts1 ts2 ->
        RCoArgs sig g (RARep rco : rargs) (RRep : rs) (t1 : ts1) (t2 : ts2)
    RCoArgsPhant ::
        RCoArgs sig g rargs rs ts1 ts2 ->
        RCoArgs sig g (RAPhant t1 t2 : rargs) (RPhant : rs) (t1 : ts1) (t2 : ts2)

{- | The arguments of a construction at a telescope: the existential types
@xs@, the equation coercions @kos@ and the fields @es@, checked in
telescope order. The environment @env@ holds the types of the parameters,
of the existential slots and of the retained fields before the current
slot: a retained field gives the form 'reflect' of its value. See Note
[Constructor telescopes] in "DHCore.Dep.Sig".
-}
type SlotsOk :: Sig -> List Entry -> List Slot -> List Ty -> List Co -> List Expr -> List Ty -> Type
data SlotsOk sig g slots xs kos es env where
    SlotsNil :: SlotsOk sig g [] [] [] [] env
    SlotsEx ::
        HasKind sig g x k ->
        SlotsOk sig g slots xs kos es (snocTy env x) ->
        SlotsOk sig g (SEx k : slots) (x : xs) kos es env
    SlotsEq ::
        CoHas sig g ko (substParams env l) (substParams env rt) ->
        SlotsOk sig g slots xs kos es env ->
        SlotsOk sig g (SEq (MkEqn l rt) : slots) xs (ko : kos) es env
    SlotsField ::
        HasType sig g e (substParams env f) ->
        SlotsOk sig g slots xs kos es env ->
        SlotsOk sig g (SField f : slots) xs kos (e : es) env
    SlotsFieldR ::
        HasType sig g e (TCon d []) ->
        SlotsOk sig g slots xs kos es (snocTy env (reflect e)) ->
        SlotsOk sig g (SRField (TCon d []) : slots) xs kos (e : es) env

{- Note [Congruence into calls]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
GHC Core rewrites an argument of a call in a type with a coercion, for
example @T:plus co <m>@ with @co : n ~ Z@ from a GADT match. The coercion
'CoCall' @f cos@ relates the call of @f@ at the canonical expressions of
the left types of @cos@ to the call at their right types ('CCall'). It is
Pico's application congruence (@Co_AppRel@, @Co_AppIrrel@, section 5.8)
iterated over the arguments, with a reflexive function. Pico also has a
congruence for matches (@Co_Case@) and congruences under binders; Core does
not produce them, and each is a strict extension for later. The rule needs
no kinds, as 'CCon'; the rules that use a coercion check them.
-}

{- Note [Omitted alternatives]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
GHC Core omits the alternatives of a match that the equations of a GADT
make impossible. The kernel types such an alternative with 'EAbsurd':
@EAbsurd r co@ has the type @r@ when @co@ relates two types with distinct
outer heads ('Apart'): distinct promoted constructors ('ApartPro'),
distinct type constructors ('ApartCon'), or distinct type-former heads
('ApartHead'). A closed 'EAbsurd' is not well typed: by nominal
consistency, a closed nominal coercion relates two 'ParNom'-joinable
types, and 'ParNom' keeps every outer head (including newtypes). So
'EAbsurd' needs no step. NOTES.md has the argument.
-}

-- | The outer head tag of a type that is not a variable or an expression.
type TyHead :: Ty -> Nat -> Type
data TyHead t h where
    THArr :: TyHead (TArr a b) Zero
    THAll :: TyHead (TAll k b) (Succ Zero)
    THPi :: TyHead (TPi a b) (Succ (Succ Zero))
    THCoArr :: TyHead (TCoArr t1 t2 b) (Succ (Succ (Succ Zero)))
    THCon :: TyHead (TCon d ts) (Succ (Succ (Succ (Succ Zero))))
    THPro :: TyHead (TPro d i ts) (Succ (Succ (Succ (Succ (Succ Zero)))))

-- | Two types with different outer heads. See Note [Omitted alternatives].
type Apart :: Ty -> Ty -> Type
data Apart t1 t2 where
    ApartPro :: Neq i j -> Apart (TPro d1 i ts1) (TPro d2 j ts2)
    ApartCon :: Neq d1 d2 -> Apart (TCon d1 ts1) (TCon d2 ts2)
    ApartHead :: TyHead t1 h1 -> TyHead t2 h2 -> Neq h1 h2 -> Apart t1 t2

-- | The typing judgment. See Note [Expressions in types and their kinds].
type HasType :: Sig -> List Entry -> Expr -> Ty -> Type
data HasType sig g e a where
    TyVar :: LookupEntry g x (ETerm a) -> HasType sig g (EVar x) a
    TyVarR :: LookupEntry g x (ERet a) -> HasType sig g (EVar x) a
    TyVarTR :: LookupEntry g x (ETypeR d) -> HasType sig g (EVar x) (TCon d [])
    TyLam ::
        HasKind sig g a KType ->
        HasType sig (ETerm a : g) e b ->
        FreshTy Zero b ->
        HasType sig g (ELam a e) (TArr a (lowerTy b))
    TyLamR :: HasKind sig g a KType -> HasType sig (ERet a : g) e b -> HasType sig g (ELamR a e) (TPi a b)
    TyApp :: HasType sig g f (TArr a b) -> HasType sig g e a -> HasType sig g (EApp f e) b
    TyAppR :: HasType sig g f (TPi a b) -> HasType sig g e a -> HasType sig g (EApp f e) (instTm b e)
    TyTLam :: WfKind sig k -> HasType sig (EType k : g) e b -> HasType sig g (ETLam k e) (TAll k b)
    TyTApp :: HasType sig g e (TAll k b) -> HasKind sig g t k -> HasType sig g (ETApp e t) (instTy b t)
    TyCoLam ::
        HasKind sig g t1 k ->
        HasKind sig g t2 k ->
        HasType sig (ECoer t1 t2 : g) e b ->
        HasType sig g (ECoLam t1 t2 e) (TCoArr t1 t2 b)
    TyCoApp :: HasType sig g f (TCoArr t1 t2 b) -> CoHas sig g co t1 t2 -> HasType sig g (ECoApp f co) (instCo b co)
    TyCast :: HasType sig g e t1 -> CoHas sig g co t1 t2 -> HasKind sig g t2 KType -> HasType sig g (ECast e co) t2
    TyCastR :: HasType sig g e t1 -> RCoHas sig g rco t1 t2 -> HasKind sig g t2 KType -> HasType sig g (ECastR e rco) t2
    TyCon ::
        Lookup sig d (MkDecl ks cs) ->
        Lookup cs i (MkCon slots) ->
        KArgs sig g ts ks ->
        SlotsOk sig g slots xs kos es ts ->
        HasType sig g (ECon d i ts (slotOrder slots) xs kos es) (TCon d ts)
    TyCase ::
        HasType sig g e (TCon d ts) ->
        Lookup sig d (MkDecl ks cs) ->
        KArgs sig g ts ks ->
        HasKind sig g r KType ->
        AltsOk sig g alts cs ts r ->
        HasType sig g (ECase e r alts) r
    TyCaseR ::
        HasType sig g e (TCon d []) ->
        HasKind sig g i (KIdx d) ->
        CoHas sig g co i (reflect e) ->
        IdxDecl sig d ->
        Lookup sig d (MkDecl [] cs) ->
        HasKind sig g r KType ->
        AltsROk sig g alts cs i d Zero r ->
        HasType sig g (ECaseR i e co r alts) r
    TyLet ::
        HasKind sig g a KType ->
        HasType sig g e a ->
        HasType sig (ETerm a : g) b r ->
        FreshTy Zero r ->
        HasType sig g (ELet a e b) (lowerTy r)
    TyFix :: HasKind sig g a KType -> HasType sig (ETerm a : g) e (shiftTy Zero a) -> HasType sig g (EFix a e) a
    TyAbsurd :: CoHas sig g co t1 t2 -> Apart t1 t2 -> HasKind sig g r KType -> HasType sig g (EAbsurd r co) r

{- | The alternatives of an ordinary match: one for each constructor, as a
function of its telescope ('galtTy').
-}
type AltsOk :: Sig -> List Entry -> List Expr -> List Con -> List Ty -> Ty -> Type
data AltsOk sig g alts cs ts r where
    AltsNil :: AltsOk sig g [] [] ts r
    AltsCons ::
        HasType sig g alt (galtTy slots ts r) ->
        AltsOk sig g alts cs ts r ->
        AltsOk sig g (alt : alts) (MkCon slots : cs) ts r

{- | The alternatives of a retained match on the index @i@ of datatype @d@,
from constructor @j@ on. See Note [Retained matches].
-}
type AltsROk :: Sig -> List Entry -> List Expr -> List Con -> Ty -> Nat -> Nat -> Ty -> Type
data AltsROk sig g alts cs i d j r where
    AltsRNil :: AltsROk sig g [] [] i d j r
    AltsRCons ::
        FieldsOf slots fs ->
        HasType sig g alt (altTy fs i d j r []) ->
        AltsROk sig g alts cs i d (Succ j) r ->
        AltsROk sig g (alt : alts) (MkCon slots : cs) i d j r

{- | The context of the parameters of a declaration: parameter @j@ is a type
variable at position @j@.
-}
paramCtx :: List Kind -> List Entry
paramCtx [] = []
paramCtx (k : ks) = EType k : paramCtx ks

-- | Add an entry at the end of a context. The positions do not change.
snocEntry :: List Entry -> Entry -> List Entry
snocEntry [] en = [en]
snocEntry (e : ps) en = e : snocEntry ps en

{- | The kind of the type at an entry, for the entries that a slot type can
mention: a type variable entry gives its kind, a retained entry and an
ordinary entry of an index type give the index kind, and every other entry
gives 'KType' (no first-order slot type is kinded by such an entry).
-}
entryKind :: Entry -> Kind
entryKind (EType k) = k
entryKind (ETypeR d) = KIdx d
entryKind (ETerm t) = tyEntryKind t
entryKind (ERet t) = tyEntryKind t
entryKind (ECoer _ _) = KType

-- | The kind at a term entry of the given type. See 'entryKind'.
tyEntryKind :: Ty -> Kind
tyEntryKind (TCon d []) = KIdx d
tyEntryKind (TCon _ (_ : _)) = KType
tyEntryKind (TVar _) = KType
tyEntryKind (TArr _ _) = KType
tyEntryKind (TAll _ _) = KType
tyEntryKind (TPi _ _) = KType
tyEntryKind (TCoArr _ _ _) = KType
tyEntryKind (TPro _ _ _) = KType
tyEntryKind (TTm _) = KType

-- | The kinds of the entries of a context. See 'entryKind'.
entryKinds :: List Entry -> List Kind
entryKinds [] = []
entryKinds (en : ps) = entryKind en : entryKinds ps

-- | Each kind of a list is well formed.
type WfKinds :: Sig -> List Kind -> Type
data WfKinds sig ks where
    WfKindsNil :: WfKinds sig []
    WfKindsCons :: WfKind sig k -> WfKinds sig ks -> WfKinds sig (k : ks)

{- | @WfSlots sig ps slots@: each slot is well formed in @ps@. An 'SEx'
slot adds its variable at the end of @ps@, so a slot type mentions only
the parameters and the 'SEx' slots before it (Note [Constructor
telescopes] in "DHCore.Dep.Sig"). The sides of an equation and each field
type are 'TTm'-free ('NoTmTy'; Note [Slot and representation types] in
"DHCore.Dep.Sig").
-}
type WfSlots :: Sig -> List Entry -> List Slot -> Type
data WfSlots sig ps slots where
    WfSlotsNil :: WfSlots sig ps []
    WfSlotsEx ::
        WfKind sig k ->
        WfSlots sig (snocEntry ps (EType k)) slots ->
        WfSlots sig ps (SEx k : slots)
    WfSlotsEq ::
        HasKind sig ps l k ->
        HasKind sig ps rt k ->
        NoTmTy l ->
        NoTmTy rt ->
        WfSlots sig ps slots ->
        WfSlots sig ps (SEq (MkEqn l rt) : slots)
    WfSlotsField ::
        HasKind sig ps f KType ->
        NoTmTy f ->
        WfSlots sig ps slots ->
        WfSlots sig ps (SField f : slots)
    WfSlotsFieldR ::
        IdxDecl sig d ->
        HasKind sig ps (TCon d []) KType ->
        WfSlots sig (snocEntry ps (ERet (TCon d []))) slots ->
        WfSlots sig ps (SRField (TCon d []) : slots)

{- | A constructor is well formed for the parameter kinds @ks@: its
telescope is well formed in the parameters. See Note [Constructor
telescopes] in "DHCore.Dep.Sig".
-}
type WfCon :: Sig -> List Kind -> Con -> Type
data WfCon sig ks con where
    WfCon ::
        WfSlots sig (paramCtx ks) slots ->
        WfCon sig ks (MkCon slots)

-- | Each constructor is well formed for the parameter kinds @ks@.
type WfCons :: Sig -> List Kind -> List Con -> Type
data WfCons sig ks cs where
    WfConsNil :: WfCons sig ks []
    WfConsCons :: WfCon sig ks con -> WfCons sig ks cs -> WfCons sig ks (con : cs)

{- Note [Newtype declarations]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A newtype declaration @MkNewDecl ks rep@ introduces a type constructor of
parameter kinds @ks@ and representation type @rep@. Unlike an algebraic
datatype ('MkDecl'), it has no runtime constructors: 'TyCon', 'TyCase',
'TyCaseR', 'CField', 'KPro' and 'IdxFlags' all require 'MkDecl'. Only
'KNew' kinds an application of a newtype.

Well-formedness ('WfNew') checks that each parameter kind is well formed,
that @rep@ has kind 'KType' in @paramCtx ks@, and that @rep@ satisfies
'NoTmTy' (it contains no 'TTm'). Because 'substParams' drops 'TTm',
'NoTmTy' ensures that parameter instantiation preserves the representation
type. Recursive newtypes are well formed because @rep@ is checked against
the whole signature @sig@.
-}

{- | A newtype declaration is well formed for the parameter kinds @ks@. See
Note [Newtype declarations].
-}
type WfNew :: Sig -> List Kind -> Ty -> Type
data WfNew sig ks rep where
    WfNew ::
        WfKinds sig ks ->
        HasKind sig (paramCtx ks) rep KType ->
        NoTmTy rep ->
        WfNew sig ks rep

{- | Each declaration is well formed: each datatype checks its parameter
kinds and its constructors with its parameters as type variables, and each
newtype checks its parameter kinds and representation type.
-}
type WfDecls :: Sig -> List Decl -> Type
data WfDecls sig ds where
    WfDeclsNil :: WfDecls sig []
    WfDeclsCons :: WfKinds sig ks -> WfCons sig ks cs -> WfDecls sig ds -> WfDecls sig (MkDecl ks cs : ds)
    WfDeclsNew :: WfNew sig ks rep -> WfDecls sig ds -> WfDecls sig (MkNewDecl ks rep : ds)

-- | A well-formed signature.
type WfSig :: Sig -> Type
type WfSig sig = WfDecls sig sig
