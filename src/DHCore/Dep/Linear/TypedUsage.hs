{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Full polymorphic and multiplicity-polymorphic graded usage side-judgment
('TypedUsageOk') layered directly over "DHCore.Dep.Typing.HasType".

See Note [HasType-layered graded usage checking].
-}
module DHCore.Dep.Linear.TypedUsage (
    -- * Multiplicity reflection at binder depth
    MultOfTy (..),
    ParsedMult (..),
    parseMultAt,
    letIndexToTermVarOk,

    -- * HasType-layered graded usage judgments
    TypedSlotsUsageOk (..),
    TypedAltsUsageOk (..),
    TypedAltsRUsageOk (..),
    TypedLitAltsUsageOk (..),
    TypedUsageOk (..),

    -- * Length and BotFreeCtx invariants
    typedSlotsUsageLen,
    typedSlotsUsageBF,
    typedAltsUsageLen,
    typedAltsUsageBF,
    typedAltsRUsageLen,
    typedAltsRUsageBF,
    typedLitAltsUsageLen,
    typedLitAltsUsageBF,
    typedUsageLen,
    typedUsageBF,

    -- * Sound-by-construction checker over HasType
    CheckedTypedUsage (..),
    checkTypedUsage,
    checkTypedUsageClosed,
) where

import DHCore.Dep.Context (
    AllParts (..),
    ArrParts (..),
    CoArrParts (..),
    Is (..),
    Is2 (..),
    PiParts (..),
    RCoArrParts (..),
    allParts,
    arrParts,
    coArrParts,
    coEnds,
    entryAt,
    lookupVal,
    piParts,
    rcoArrParts,
    rcoEnds,
    subMultEnds,
    typeOfD,
 )
import DHCore.Dep.Fresh (LetIndexOk (..))
import DHCore.Dep.Linear.Bridge (subLevel (..))
import DHCore.Dep.Linear.Mult
import DHCore.Dep.Linear.Usage (
    BotFreeCtx (..),
    LetTermVarOk (..),
    SameLen (..),
    UsageCtx,
    addCtx,
    addCtxBF,
    addCtxLen,
    sameLenSym,
    sameLenTrans,
    scaleCtx,
    scaleCtxBF,
    scaleCtxLen,
    scaleUCtx,
    scaleUCtxBF,
    scaleUCtxLen,
    singleCtx,
    singleCtxBF,
    singleCtxLen,
    supCtx,
    supCtxBF,
    supCtxLen,
    zeroCtx,
    zeroCtxBF,
    zeroCtxLen,
 )
import DHCore.Dep.Prim (PrimLit, PrimTy (PInt), litType)
import DHCore.Dep.Retained (mkRetFun)
import DHCore.Dep.Sig (AlgDecl (..), Con (..), Decl (..), Eqn (..), Lookup (..), LookupAlg (..), Sig, Slot (..), galtTy, slotOrder)
import DHCore.Dep.Syntax (
    Arg (..),
    Expr (..),
    MatchFlag (..),
    RArg (..),
    TermMode (..),
    Ty (..),
    altTy,
    instCo (..),
    instRCo (..),
    instTm (..),
    instTy (..),
    lowerTy (..),
    reflect (..),
    revTys (..),
    shiftTy,
    shiftTys,
    substParamsD,
    tConApp (..),
    tyArgs,
 )
import DHCore.Dep.Typing (
    AltsOk (..),
    AltsROk (..),
    Apart,
    CoHas,
    Entry (..),
    FieldMultsOk,
    FieldsOf,
    HasType (..),
    LitBranches (..),
    LookupEntry,
    PackedWitness,
    RCoHas,
    SlotMultsOk,
    SlotsOk (..),
    SoloArmMult (..),
    SubMultHas,
    lenCtx,
 )
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)

{- Note [HasType-layered graded usage checking]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
"DHCore.Dep.Linear.Usage" proves graded substitution, call-by-name usage
preservation ("DHCore.Dep.Linear.Preserve"), and call-by-need single-use
heap preservation ("DHCore.Dep.Linear.CallByNeed") over a compact monomorphic
type skeleton 'LTy'. Because 'LTy' erases all type variables to 'LBase' and
omits datatype type arguments, 'UsageOk' cannot track concrete datatypes
stored inside polymorphic containers such as @(a, b)@, @LPair a b@, @Ur a@,
or @LVec n a@, nor multiplicity-polymorphic instantiations such as
@applyMult @One@.

'TypedUsageOk' layers the same GraD / @CORE.md@ graded usage rules directly
over full kernel 'HasType' derivations without changing "DHCore.Dep.Linear.Usage",
"DHCore.Dep.Linear.Preserve", or "DHCore.Dep.Linear.CallByNeed":

  1. Type, kind, coercion, and multiplicity substitution are already resolved
     inside 'HasType' ('TyTApp', 'TyApp', 'TyAppR', 'SlotsOk', 'AltsOk',
     'AltsROk', 'TySubMult').
  2. Every constructor carries its verified kernel witness ('CoHas', 'RCoHas',
     'SubMultHas', 'SlotMultsOk', 'FieldMultsOk', 'LetTermVarOk', 'Apart',
     'SubUsage', and 'MultOfTy (lenCtx g) mp m').
  3. Omitted GADT branches ('EAbsurd' wrapped in telescope binders) are
     tracked via first-order 'IsAbsurdBranch' witnesses and instantiated at
     the sibling branches' exact 'BotFreeCtx' usage, so linear variables in
     scope across GADT pattern matches (such as @lZip@) are never falsely
     widened to 'MMany' by @uSup UZero (UMult MOne) = UMult MMany@.
  4. 'checkTypedUsage' runs in one pass over 'HasType', reconstructing each
     expression's runtime 'Ty' bottom-up so 'TyApp' and 'TyAppR' inspect the
     function multiplicity in O(1) time.
-}

-- ---------------------------------------------------------------------------
-- 1. Multiplicity reflection at binder depth
-- ---------------------------------------------------------------------------

-- | Inductive relation parsing a kernel multiplicity 'Ty' into 'Mult' at binder depth @depth@.
type MultOfTy :: Nat -> Ty -> Mult -> Type
data MultOfTy depth mp m where
    MOOne :: MultOfTy depth TMultOne MOne
    MOMany :: MultOfTy depth TMultMany MMany
    MOVar :: MultOfTy depth (TVar x) (MVar (subLevel depth x))
    MOMul :: MultOfTy depth p mp -> MultOfTy depth q mq -> MultOfTy depth (TMultMul p q) (MMul mp mq)

-- | Retained multiplicity parsed from a kernel 'Ty' at binder depth @depth@.
data ParsedMult (depth :: Nat) (mp :: Ty) where
    ParsedMult :: foreach (m :: Mult) -> MultOfTy depth mp m -> ParsedMult depth mp

-- | Parse a kernel multiplicity type with its inductive witness.
parseMultAt :: foreach (depth :: Nat) (mp :: Ty) -> Maybe (ParsedMult depth mp)
parseMultAt _ TMultOne = Just (ParsedMult MOne MOOne)
parseMultAt _ TMultMany = Just (ParsedMult MMany MOMany)
parseMultAt depth (TVar x) = Just (ParsedMult (MVar (subLevel depth x)) MOVar)
parseMultAt depth (TMultMul p q) = case parseMultAt depth p of
    Just (ParsedMult mp dp) -> case parseMultAt depth q of
        Just (ParsedMult mq dq) -> Just (ParsedMult (MMul mp mq) (MOMul dp dq))
        Nothing -> Nothing
    Nothing -> Nothing
parseMultAt _ _ = Nothing

-- | Convert a kernel 'LetIndexOk' witness into a graded 'LetTermVarOk' witness.
letIndexToTermVarOk ::
    MultOfTy depth mp pm ->
    LetIndexOk mp b ->
    LetTermVarOk pm b
letIndexToTermVarOk MOMany LetIndexMany = LTVMany SMRefl
letIndexToTermVarOk _ (LetIndexFresh tu) = LTVUnused tu

-- ---------------------------------------------------------------------------
-- 2. HasType-layered graded usage judgments
-- ---------------------------------------------------------------------------

-- | Graded usage checking for constructor argument lists matching 'SlotsOk'.
type TypedSlotsUsageOk ::
    Sig -> List Entry -> List Slot -> List Ty -> List RArg -> List Expr -> List Arg -> UsageCtx -> Type
data TypedSlotsUsageOk sig g slots xs kos es env delta where
    TSUNil ::
        Is g ->
        TypedSlotsUsageOk sig g [] [] [] [] env (zeroCtx g)
    TSUEx ::
        TypedSlotsUsageOk sig g slots xs kos es (ArgTy x : env) delta ->
        TypedSlotsUsageOk sig g (SEx k : slots) (x : xs) kos es env delta
    TSUEq ::
        TypedSlotsUsageOk sig g slots xs kos es (ArgCo ko : env) delta ->
        TypedSlotsUsageOk sig g (SEq (MkEqn l rt) : slots) xs (RANom ko : kos) es env delta
    TSUEqR ::
        TypedSlotsUsageOk sig g slots xs kos es env delta ->
        TypedSlotsUsageOk sig g (SEqR (MkEqn l rt) : slots) xs (RARep ko : kos) es env delta
    TSUSizeOrd ::
        TypedSlotsUsageOk sig g slots xs kos es env delta ->
        TypedSlotsUsageOk sig g (SSizeOrd rel s l rt : slots) xs (RASizeOrd ev : kos) es env delta
    TSUPrim ::
        TypedUsageOk sig g e (TPrim p) deltaE ->
        TypedSlotsUsageOk sig g slots xs kos es env deltaRest ->
        TypedSlotsUsageOk sig g (SPrimField p : slots) xs kos (e : es) env (addCtx (scaleCtx MMany deltaE) deltaRest)
    TSUField ::
        Is m ->
        MultOfTy (lenCtx g) (substParamsD Zero env mp) m ->
        TypedUsageOk sig g e (substParamsD Zero env f) deltaE ->
        TypedSlotsUsageOk sig g slots xs kos es (ArgTy (reflect e) : env) deltaRest ->
        TypedSlotsUsageOk sig g (SField mp f : slots) xs kos (e : es) env (addCtx (scaleCtx m deltaE) deltaRest)

-- | Graded usage checking for ordinary case alternatives matching 'AltsOk'.
type TypedAltsUsageOk ::
    Sig -> List Entry -> Ty -> List Expr -> List Con -> List Ty -> Ty -> UsageCtx -> Type
data TypedAltsUsageOk sig g q alts cs ts r delta where
    TAUEmpty ::
        BotFreeCtx delta ->
        SameLen g delta ->
        TypedAltsUsageOk sig g q [] [] ts r delta
    TAUOne ::
        SlotMultsOk q slots (tyArgs (revTys ts)) pis ->
        TypedUsageOk sig g alt (galtTy slots pis (tyArgs (revTys ts)) r) delta ->
        TypedAltsUsageOk sig g q [alt] [MkCon slots] ts r delta
    TAUCons ::
        SlotMultsOk q slots (tyArgs (revTys ts)) pis ->
        TypedUsageOk sig g alt (galtTy slots pis (tyArgs (revTys ts)) r) deltaAlt ->
        TypedAltsUsageOk sig g q (a2 : alts) (c2 : cs) ts r deltaRest ->
        TypedAltsUsageOk sig g q (alt : a2 : alts) (MkCon slots : c2 : cs) ts r (supCtx deltaAlt deltaRest)

-- | Graded usage checking for retained case alternatives matching 'AltsROk'.
type TypedAltsRUsageOk ::
    Sig -> List Entry -> Ty -> List Expr -> List Con -> List Ty -> Ty -> Nat -> Nat -> Ty -> UsageCtx -> Type
data TypedAltsRUsageOk sig g q alts cs ts i d j r delta where
    TARUEmpty ::
        BotFreeCtx delta ->
        SameLen g delta ->
        TypedAltsRUsageOk sig g q [] [] ts i d j r delta
    TARUOne ::
        FieldsOf slots mpis fs ->
        FieldMultsOk q mpis (tyArgs (revTys ts)) pis ->
        TypedUsageOk sig g alt (altTy pis fs (tyArgs (revTys ts)) i d j ts r []) delta ->
        TypedAltsRUsageOk sig g q [alt] [MkCon slots] ts i d j r delta
    TARUCons ::
        FieldsOf slots mpis fs ->
        FieldMultsOk q mpis (tyArgs (revTys ts)) pis ->
        TypedUsageOk sig g alt (altTy pis fs (tyArgs (revTys ts)) i d j ts r []) deltaAlt ->
        TypedAltsRUsageOk sig g q (a2 : alts) (c2 : cs) ts i d (Succ j) r deltaRest ->
        TypedAltsRUsageOk sig g q (alt : a2 : alts) (MkCon slots : c2 : cs) ts i d j r (supCtx deltaAlt deltaRest)

-- | Graded usage checking for literal case branches matching 'LitBranches' and default arm.
type TypedLitAltsUsageOk ::
    Sig -> List Entry -> PrimTy -> Mult -> List PrimLit -> List Expr -> Expr -> Ty -> UsageCtx -> Type
data TypedLitAltsUsageOk sig g p q ks arms def r delta where
    TLUNil ::
        TypedUsageOk sig (ETerm (TPrim p) : g) def (shiftTy Zero r) (d0 : dd) ->
        SubUsage d0 (UMult q) ->
        TypedLitAltsUsageOk sig g p q [] [] def r dd
    TLUCons ::
        TypedUsageOk sig (ETerm (TPrim p) : g) arm (shiftTy Zero r) (d0 : da) ->
        SubUsage d0 (UMult q) ->
        TypedLitAltsUsageOk sig g p q ks arms def r dr ->
        TypedLitAltsUsageOk sig g p q (l : ks) (arm : arms) def r (supCtx da dr)

-- | Full polymorphic graded usage judgment @sig ; g ⊢ e : a | Δ@ layered over 'HasType'.
type TypedUsageOk :: Sig -> List Entry -> Expr -> Ty -> UsageCtx -> Type
data TypedUsageOk sig g e a delta where
    TUOVar ::
        Is g ->
        Is x ->
        LookupEntry g x (ETerm a) ->
        TypedUsageOk sig g (EVar x) a (singleCtx g x)
    TUOVarR ::
        Is g ->
        Is x ->
        LookupEntry g x (ERet a) ->
        TypedUsageOk sig g (EVar x) a (singleCtx g x)
    TUOVarTR ::
        Is g ->
        Is x ->
        LookupEntry g x (ETypeR a) ->
        TypedUsageOk sig g (EVar x) a (singleCtx g x)
    TUOMatch ::
        Is g ->
        TypedUsageOk sig g (EMatch m) TMatchability (zeroCtx g)
    TUOMultOne ::
        Is g ->
        TypedUsageOk sig g EMultOne TMultiplicity (zeroCtx g)
    TUOMultMany ::
        Is g ->
        TypedUsageOk sig g EMultMany TMultiplicity (zeroCtx g)
    TUOMultMul ::
        TypedUsageOk sig g p TMultiplicity dp ->
        TypedUsageOk sig g q TMultiplicity dq ->
        TypedUsageOk sig g (EMultMul p q) TMultiplicity (addCtx dp dq)
    -- See Note [Machine integer addition usage].
    TUOIntAdd ::
        TypedUsageOk sig g a (TPrim PInt) da ->
        TypedUsageOk sig g b (TPrim PInt) db ->
        TypedUsageOk sig g (EIntAdd w a b) (TPrim PInt) (addCtx (scaleCtx MMany da) (scaleCtx MMany db))
    TUOLit ::
        Is g ->
        TypedUsageOk sig g (ELit l) (TPrim (litType l)) (zeroCtx g)
    TUOLam ::
        Is pm ->
        MultOfTy (lenCtx g) mp pm ->
        TypedUsageOk sig (ETerm a : g) b r (d0 : delta) ->
        SubUsage d0 (UMult pm) ->
        TypedUsageOk sig g (ELam tm mp a b) (TArr tm (TTm (EMatch Unmatchable)) mp a (lowerTy r)) delta
    TUOLamR ::
        Is pm ->
        MultOfTy (lenCtx g) mp pm ->
        TypedUsageOk sig (ERet a : g) b r (d0 : delta) ->
        SubUsage d0 (UMult pm) ->
        TypedUsageOk sig g (ELamR tm vis mp a b) (mkRetFun tm vis mp a r) delta
    TUOApp ::
        Is pm ->
        MultOfTy (lenCtx g) mp pm ->
        TypedUsageOk sig g f (TArr tm mf mp a b) df ->
        TypedUsageOk sig g e a de ->
        TypedUsageOk sig g (EApp f e) b (addCtx df (scaleCtx pm de))
    TUOAppR ::
        Is pm ->
        MultOfTy (lenCtx g) mp pm ->
        TypedUsageOk sig g f (TPi tm vis mp a b) df ->
        TypedUsageOk sig g e a de ->
        TypedUsageOk sig g (EApp f e) (instTm b e) (addCtx df (scaleCtx pm de))
    TUOTLam ::
        TypedUsageOk sig (EType k : g) b r (d0 : delta) ->
        SubUsage d0 UZero ->
        TypedUsageOk sig g (ETLam tm k b) (TAll tm (TTm (EMatch Unmatchable)) k r) delta
    TUOTApp ::
        TypedUsageOk sig g e (TAll tm mf k b) delta ->
        TypedUsageOk sig g (ETApp e t) (instTy b t) delta
    TUOCoLam ::
        TypedUsageOk sig (ECoer t1 t2 : g) b r (d0 : delta) ->
        SubUsage d0 UZero ->
        TypedUsageOk sig g (ECoLam t1 t2 b) (TCoArr t1 t2 r) delta
    TUOCoLamR ::
        TypedUsageOk sig (ECoerR t1 t2 : g) b r (d0 : delta) ->
        SubUsage d0 UZero ->
        TypedUsageOk sig g (ECoLamR t1 t2 b) (TCoArrR t1 t2 r) delta
    TUOCoApp ::
        TypedUsageOk sig g f (TCoArr t1 t2 b) delta ->
        TypedUsageOk sig g (ECoApp f co) (instCo b co) delta
    TUOCoAppR ::
        TypedUsageOk sig g f (TCoArrR t1 t2 b) delta ->
        TypedUsageOk sig g (ECoAppR f co) (instRCo b co) delta
    TUOCast ::
        CoHas sig g co t1 t2 ->
        TypedUsageOk sig g e t1 delta ->
        TypedUsageOk sig g (ECast e co) t2 delta
    TUOCastR ::
        RCoHas sig g rco t1 t2 ->
        TypedUsageOk sig g e t1 delta ->
        TypedUsageOk sig g (ECastR e rco) t2 delta
    TUOSubMult ::
        SubMultHas sig g sc t1 t2 ->
        TypedUsageOk sig g e t1 delta ->
        TypedUsageOk sig g (ESubMult e sc) t2 delta
    TUOCon ::
        LookupAlg sig d ks cs ->
        Lookup cs i (MkCon slots) ->
        TypedSlotsUsageOk sig g slots xs kos es (tyArgs (revTys ts)) delta ->
        TypedUsageOk sig g (ECon d i ts (slotOrder slots) xs kos es) (tConApp d ts) delta
    TUOSolo ::
        TypedUsageOk sig g field a delta ->
        TypedUsageOk sig g (ESolo field) (TSolo a) delta
    TUOCaseSolo ::
        Is pm ->
        MultOfTy (lenCtx g) q pm ->
        TypedUsageOk sig g producer (TSolo a) dp ->
        TypedUsageOk sig g arm (TArr ModeP (TTm (EMatch Unmatchable)) q a r) da ->
        TypedUsageOk sig g (ECaseSolo producer arm) r (addCtx da (scaleCtx pm dp))
    TUOCaseMatch ::
        Is q ->
        TypedUsageOk sig g scrut TMatchability ds ->
        TypedUsageOk sig g m r dm ->
        TypedUsageOk sig g u r du ->
        TypedUsageOk sig g (ECaseMatch scrut r m u) r (addCtx (scaleCtx q ds) (supCtx dm du))
    TUOCaseLit ::
        Is q ->
        TypedUsageOk sig g scrut (TPrim p) ds ->
        TypedLitAltsUsageOk sig g p q ks arms def r da ->
        TypedUsageOk sig g (ECaseLit scrut r ks arms def) r (addCtx (scaleCtx q ds) da)
    TUOCase ::
        Is qm ->
        MultOfTy (lenCtx g) q qm ->
        LookupAlg sig d ks cs ->
        TypedUsageOk sig g scrut (tConApp d ts) ds ->
        TypedAltsUsageOk sig g q alts cs ts r da ->
        TypedUsageOk sig g (ECase q scrut r alts) r (addCtx (scaleCtx qm ds) da)
    TUOCaseR ::
        Is qm ->
        MultOfTy (lenCtx g) q qm ->
        LookupAlg sig d ks cs ->
        TypedUsageOk sig g scrut (tConApp d ts) ds ->
        TypedAltsRUsageOk sig g q alts cs ts idx d Zero r da ->
        TypedUsageOk sig g (ECaseR q idx scrut co r alts) r (addCtx (scaleCtx qm ds) da)
    TUOLet ::
        Is pm ->
        MultOfTy (lenCtx g) mp pm ->
        TypedUsageOk sig g e a de ->
        TypedUsageOk sig (ETerm a : g) b r (d0 : db) ->
        SubUsage d0 (UMult pm) ->
        LetTermVarOk pm b ->
        TypedUsageOk sig g (ELet mp a e b) (lowerTy r) (addCtx db (scaleCtx pm de))
    TUOFix ::
        TypedUsageOk sig (ETerm a : g) e (shiftTy Zero a) (d0 : de) ->
        TypedUsageOk sig g (EFix a e) a (scaleCtx MMany de)
    TUOPack ::
        TypedUsageOk sig g payload (instTy b w) delta ->
        TypedUsageOk sig g (EPack (TExists flag k b) w payload) (TExists flag k b) delta
    TUOUnpack ::
        Is q ->
        MultOfTy (lenCtx g) mp q ->
        TypedUsageOk sig g p (TExists f k b) dp ->
        TypedUsageOk sig (ETerm b : EType k : g) body (shiftTy Zero (shiftTy Zero r)) (d0 : d1 : db) ->
        SubUsage d0 (UMult q) ->
        SubUsage d1 UZero ->
        TypedUsageOk sig g (EUnpack mp (TExists f k b) p r body) r (addCtx db (scaleCtx q dp))
    TUOUnpackPack ::
        Is q ->
        MultOfTy (lenCtx g) mp q ->
        TypedUsageOk sig g (EPack (TExists flag k schema) w payload) (TExists flag k schema) dp ->
        TypedUsageOk sig (ETerm schema : EType k : g) body (shiftTy Zero (shiftTy Zero r)) (d0 : d1 : db) ->
        SubUsage d0 (UMult q) ->
        SubUsage d1 UZero ->
        TypedUsageOk sig g (EUnpackPack mp (TExists flag k schema) w payload body) r (addCtx db (scaleCtx q dp))
    TUOUnpackCase ::
        LookupAlg sig d ks cs ->
        TypedUsageOk sig g pkg (TExists f k (tConApp d ts)) dp ->
        TypedAltsUsageOk sig (EType k : g) TMultMany arms cs ts (shiftTy Zero r) (d0 : da) ->
        SubUsage d0 UZero ->
        TypedUsageOk sig g (EUnpackCase (TExists f k (tConApp d ts)) pkg r arms) r (addCtx (scaleCtx MMany dp) da)
    TUOUnpackNested ::
        LookupAlg sig d ks cs ->
        TypedUsageOk sig g pkg (TExists f k1 (TExists h k2 (tConApp d ts))) dp ->
        TypedAltsUsageOk sig (EType k2 : EType k1 : g) TMultMany arms cs ts (shiftTy Zero (shiftTy Zero r)) (d0 : d1 : da) ->
        SubUsage d0 UZero ->
        SubUsage d1 UZero ->
        TypedUsageOk sig g (EUnpackNested (TExists f k1 (TExists h k2 (tConApp d ts))) pkg r arms) r (addCtx (scaleCtx MMany dp) da)
    TUOPrivateField ::
        TypedUsageOk sig g cur (TExists f k b) delta ->
        TypedUsageOk sig g (EPrivateField (TExists f k b) orig cur) (instTy b (THidden orig)) delta
    TUOObservedField ::
        PackedWitness sig g terminal (TExists f k b) w ->
        TypedUsageOk sig g cur (TExists f k b) delta ->
        TypedUsageOk sig g (EObservedField (TExists f k b) cur terminal) (instTy b w) delta
    TUOObservedCase ::
        Is d0 ->
        Is ts ->
        LookupAlg sig d ks cs ->
        TypedUsageOk sig g orig (TExists f k (tConApp d ts)) dorig ->
        TypedUsageOk sig g cur (TExists f k (tConApp d ts)) dp ->
        TypedAltsUsageOk sig (ETerm (tConApp d ts) : EType k : g) TMultMany arms cs (shiftTys Zero ts) (shiftTy Zero (shiftTy Zero r)) (d0 : d1 : da) ->
        SubUsage d1 UZero ->
        TypedUsageOk sig g (EObservedCase (TExists f k (tConApp d ts)) orig cur r arms) r (addCtx (scaleCtx MMany dp) (addCtx da (scaleUCtx d0 dorig)))
    TUOAbsurd ::
        CoHas sig g co t1 t2 ->
        Apart t1 t2 ->
        BotFreeCtx delta ->
        SameLen g delta ->
        TypedUsageOk sig g (EAbsurd r co) r delta

-- ---------------------------------------------------------------------------
-- 3. Length and BotFreeCtx invariants
-- ---------------------------------------------------------------------------

-- | Length invariant of 'TypedSlotsUsageOk'.
typedSlotsUsageLen :: TypedSlotsUsageOk sig g slots xs kos es env delta -> SameLen g delta
typedSlotsUsageLen (TSUNil (Is g)) = zeroCtxLen g
typedSlotsUsageLen (TSUEx dr) = typedSlotsUsageLen dr
typedSlotsUsageLen (TSUEq dr) = typedSlotsUsageLen dr
typedSlotsUsageLen (TSUEqR dr) = typedSlotsUsageLen dr
typedSlotsUsageLen (TSUSizeOrd dr) = typedSlotsUsageLen dr
typedSlotsUsageLen (TSUPrim de dr) = addCtxLen (scaleCtxLen MMany (typedUsageLen de)) (typedSlotsUsageLen dr)
typedSlotsUsageLen (TSUField (Is m) _ de dr) = addCtxLen (scaleCtxLen m (typedUsageLen de)) (typedSlotsUsageLen dr)

-- | 'BotFreeCtx' invariant of 'TypedSlotsUsageOk'.
typedSlotsUsageBF :: TypedSlotsUsageOk sig g slots xs kos es env delta -> BotFreeCtx delta
typedSlotsUsageBF (TSUNil (Is g)) = zeroCtxBF g
typedSlotsUsageBF (TSUEx dr) = typedSlotsUsageBF dr
typedSlotsUsageBF (TSUEq dr) = typedSlotsUsageBF dr
typedSlotsUsageBF (TSUEqR dr) = typedSlotsUsageBF dr
typedSlotsUsageBF (TSUSizeOrd dr) = typedSlotsUsageBF dr
typedSlotsUsageBF (TSUPrim de dr) =
    addCtxBF
        (sameLenTrans (sameLenSym (scaleCtxLen MMany (typedUsageLen de))) (typedSlotsUsageLen dr))
        (scaleCtxBF MMany (typedUsageBF de))
        (typedSlotsUsageBF dr)
typedSlotsUsageBF (TSUField (Is m) _ de dr) =
    addCtxBF
        (sameLenTrans (sameLenSym (scaleCtxLen m (typedUsageLen de))) (typedSlotsUsageLen dr))
        (scaleCtxBF m (typedUsageBF de))
        (typedSlotsUsageBF dr)

-- | Length invariant of 'TypedAltsUsageOk'.
typedAltsUsageLen :: TypedAltsUsageOk sig g q alts cs ts r delta -> SameLen g delta
typedAltsUsageLen (TAUEmpty _ sl) = sl
typedAltsUsageLen (TAUOne _ d) = typedUsageLen d
typedAltsUsageLen (TAUCons _ d dr) = supCtxLen (typedUsageLen d) (typedAltsUsageLen dr)

-- | 'BotFreeCtx' invariant of 'TypedAltsUsageOk'.
typedAltsUsageBF :: TypedAltsUsageOk sig g q alts cs ts r delta -> BotFreeCtx delta
typedAltsUsageBF (TAUEmpty bf _) = bf
typedAltsUsageBF (TAUOne _ d) = typedUsageBF d
typedAltsUsageBF (TAUCons _ d dr) =
    supCtxBF
        (sameLenTrans (sameLenSym (typedUsageLen d)) (typedAltsUsageLen dr))
        (typedUsageBF d)
        (typedAltsUsageBF dr)

-- | Length invariant of 'TypedAltsRUsageOk'.
typedAltsRUsageLen :: TypedAltsRUsageOk sig g q alts cs ts i d j r delta -> SameLen g delta
typedAltsRUsageLen (TARUEmpty _ sl) = sl
typedAltsRUsageLen (TARUOne _ _ d) = typedUsageLen d
typedAltsRUsageLen (TARUCons _ _ d dr) = supCtxLen (typedUsageLen d) (typedAltsRUsageLen dr)

-- | 'BotFreeCtx' invariant of 'TypedAltsRUsageOk'.
typedAltsRUsageBF :: TypedAltsRUsageOk sig g q alts cs ts i d j r delta -> BotFreeCtx delta
typedAltsRUsageBF (TARUEmpty bf _) = bf
typedAltsRUsageBF (TARUOne _ _ d) = typedUsageBF d
typedAltsRUsageBF (TARUCons _ _ d dr) =
    supCtxBF
        (sameLenTrans (sameLenSym (typedUsageLen d)) (typedAltsRUsageLen dr))
        (typedUsageBF d)
        (typedAltsRUsageBF dr)

-- | Length invariant of 'TypedLitAltsUsageOk'.
typedLitAltsUsageLen :: TypedLitAltsUsageOk sig g p q ks arms def r delta -> SameLen g delta
typedLitAltsUsageLen (TLUNil d _) = case typedUsageLen d of SameLenCons _ _ sl -> sl
typedLitAltsUsageLen (TLUCons d _ dr) = case typedUsageLen d of
    SameLenCons _ _ sl -> supCtxLen sl (typedLitAltsUsageLen dr)

-- | 'BotFreeCtx' invariant of 'TypedLitAltsUsageOk'.
typedLitAltsUsageBF :: TypedLitAltsUsageOk sig g p q ks arms def r delta -> BotFreeCtx delta
typedLitAltsUsageBF (TLUNil d _) = case typedUsageBF d of BFCCons _ _ bf -> bf
typedLitAltsUsageBF (TLUCons d _ dr) = case (typedUsageLen d, typedUsageBF d) of
    (SameLenCons _ _ sl, BFCCons _ _ bf) ->
        supCtxBF (sameLenTrans (sameLenSym sl) (typedLitAltsUsageLen dr)) bf (typedLitAltsUsageBF dr)

{- Note [Machine integer addition usage]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
GHC gives the wired IntAddOp two Many arrows. The usage judgment scales
both operand rows independently, then adds them. Strict operand demand
controls when the step can run. The two Many grades control which linear
contexts can use the addition.
-}

-- | Length invariant of 'TypedUsageOk'.
typedUsageLen :: TypedUsageOk sig g e a delta -> SameLen g delta
typedUsageLen (TUOVar (Is g) (Is x) _) = singleCtxLen g x
typedUsageLen (TUOVarR (Is g) (Is x) _) = singleCtxLen g x
typedUsageLen (TUOVarTR (Is g) (Is x) _) = singleCtxLen g x
typedUsageLen (TUOMatch (Is g)) = zeroCtxLen g
typedUsageLen (TUOMultOne (Is g)) = zeroCtxLen g
typedUsageLen (TUOMultMany (Is g)) = zeroCtxLen g
typedUsageLen (TUOMultMul dp dq) = addCtxLen (typedUsageLen dp) (typedUsageLen dq)
typedUsageLen (TUOLit (Is g)) = zeroCtxLen g
typedUsageLen (TUOIntAdd left right) =
    addCtxLen (scaleCtxLen MMany (typedUsageLen left)) (scaleCtxLen MMany (typedUsageLen right))
typedUsageLen (TUOLam _ _ d _) = case typedUsageLen d of SameLenCons _ _ sl -> sl
typedUsageLen (TUOLamR _ _ d _) = case typedUsageLen d of SameLenCons _ _ sl -> sl
typedUsageLen (TUOApp (Is pm) _ df de) = addCtxLen (typedUsageLen df) (scaleCtxLen pm (typedUsageLen de))
typedUsageLen (TUOAppR (Is pm) _ df de) = addCtxLen (typedUsageLen df) (scaleCtxLen pm (typedUsageLen de))
typedUsageLen (TUOTLam d _) = case typedUsageLen d of SameLenCons _ _ sl -> sl
typedUsageLen (TUOTApp d) = typedUsageLen d
typedUsageLen (TUOCoLam d _) = case typedUsageLen d of SameLenCons _ _ sl -> sl
typedUsageLen (TUOCoLamR d _) = case typedUsageLen d of SameLenCons _ _ sl -> sl
typedUsageLen (TUOCoApp d) = typedUsageLen d
typedUsageLen (TUOCoAppR d) = typedUsageLen d
typedUsageLen (TUOCast _ d) = typedUsageLen d
typedUsageLen (TUOCastR _ d) = typedUsageLen d
typedUsageLen (TUOSubMult _ d) = typedUsageLen d
typedUsageLen (TUOCon _ _ dfs) = typedSlotsUsageLen dfs
typedUsageLen (TUOSolo d) = typedUsageLen d
typedUsageLen (TUOCaseSolo (Is pm) _ dp da) = addCtxLen (typedUsageLen da) (scaleCtxLen pm (typedUsageLen dp))
typedUsageLen (TUOCaseMatch (Is q) ds dm du) =
    addCtxLen (scaleCtxLen q (typedUsageLen ds)) (supCtxLen (typedUsageLen dm) (typedUsageLen du))
typedUsageLen (TUOCaseLit (Is q) ds da) =
    addCtxLen (scaleCtxLen q (typedUsageLen ds)) (typedLitAltsUsageLen da)
typedUsageLen (TUOCase (Is q) _ _ ds da) =
    addCtxLen (scaleCtxLen q (typedUsageLen ds)) (typedAltsUsageLen da)
typedUsageLen (TUOCaseR (Is q) _ _ ds da) =
    addCtxLen (scaleCtxLen q (typedUsageLen ds)) (typedAltsRUsageLen da)
typedUsageLen (TUOLet (Is pm) _ de db _ _) = case typedUsageLen db of
    SameLenCons _ _ slb -> addCtxLen slb (scaleCtxLen pm (typedUsageLen de))
typedUsageLen (TUOFix d) = case typedUsageLen d of
    SameLenCons _ _ sle -> scaleCtxLen MMany sle
typedUsageLen (TUOPack d) = typedUsageLen d
typedUsageLen (TUOUnpack (Is q) _ dp db _ _) = case typedUsageLen db of
    SameLenCons _ _ (SameLenCons _ _ slb) -> addCtxLen slb (scaleCtxLen q (typedUsageLen dp))
typedUsageLen (TUOUnpackPack (Is q) _ dp db _ _) = case typedUsageLen db of
    SameLenCons _ _ (SameLenCons _ _ slb) -> addCtxLen slb (scaleCtxLen q (typedUsageLen dp))
typedUsageLen (TUOUnpackCase _ dp da _) = case typedAltsUsageLen da of
    SameLenCons _ _ sla -> addCtxLen (scaleCtxLen MMany (typedUsageLen dp)) sla
typedUsageLen (TUOUnpackNested _ dp da _ _) = case typedAltsUsageLen da of
    SameLenCons _ _ (SameLenCons _ _ sla) -> addCtxLen (scaleCtxLen MMany (typedUsageLen dp)) sla
typedUsageLen (TUOPrivateField d) = typedUsageLen d
typedUsageLen (TUOObservedField _ d) = typedUsageLen d
typedUsageLen (TUOObservedCase (Is d0) _ _ dorig dp da _) = case typedAltsUsageLen da of
    SameLenCons _ _ (SameLenCons _ _ sla) ->
        addCtxLen (scaleCtxLen MMany (typedUsageLen dp)) (addCtxLen sla (scaleUCtxLen d0 (typedUsageLen dorig)))
typedUsageLen (TUOAbsurd _ _ _ sl) = sl

-- | 'BotFreeCtx' invariant of 'TypedUsageOk'.
typedUsageBF :: TypedUsageOk sig g e a delta -> BotFreeCtx delta
typedUsageBF (TUOVar (Is g) (Is x) _) = singleCtxBF g x
typedUsageBF (TUOVarR (Is g) (Is x) _) = singleCtxBF g x
typedUsageBF (TUOVarTR (Is g) (Is x) _) = singleCtxBF g x
typedUsageBF (TUOMatch (Is g)) = zeroCtxBF g
typedUsageBF (TUOMultOne (Is g)) = zeroCtxBF g
typedUsageBF (TUOMultMany (Is g)) = zeroCtxBF g
typedUsageBF (TUOMultMul dp dq) =
    addCtxBF (sameLenTrans (sameLenSym (typedUsageLen dp)) (typedUsageLen dq)) (typedUsageBF dp) (typedUsageBF dq)
typedUsageBF (TUOLit (Is g)) = zeroCtxBF g
typedUsageBF (TUOIntAdd left right) =
    addCtxBF
        (sameLenTrans (sameLenSym (scaleCtxLen MMany (typedUsageLen left))) (scaleCtxLen MMany (typedUsageLen right)))
        (scaleCtxBF MMany (typedUsageBF left))
        (scaleCtxBF MMany (typedUsageBF right))
typedUsageBF (TUOLam _ _ d _) = case typedUsageBF d of BFCCons _ _ bf -> bf
typedUsageBF (TUOLamR _ _ d _) = case typedUsageBF d of BFCCons _ _ bf -> bf
typedUsageBF (TUOApp (Is pm) _ df de) =
    addCtxBF
        (sameLenTrans (sameLenSym (typedUsageLen df)) (scaleCtxLen pm (typedUsageLen de)))
        (typedUsageBF df)
        (scaleCtxBF pm (typedUsageBF de))
typedUsageBF (TUOAppR (Is pm) _ df de) =
    addCtxBF
        (sameLenTrans (sameLenSym (typedUsageLen df)) (scaleCtxLen pm (typedUsageLen de)))
        (typedUsageBF df)
        (scaleCtxBF pm (typedUsageBF de))
typedUsageBF (TUOTLam d _) = case typedUsageBF d of BFCCons _ _ bf -> bf
typedUsageBF (TUOTApp d) = typedUsageBF d
typedUsageBF (TUOCoLam d _) = case typedUsageBF d of BFCCons _ _ bf -> bf
typedUsageBF (TUOCoLamR d _) = case typedUsageBF d of BFCCons _ _ bf -> bf
typedUsageBF (TUOCoApp d) = typedUsageBF d
typedUsageBF (TUOCoAppR d) = typedUsageBF d
typedUsageBF (TUOCast _ d) = typedUsageBF d
typedUsageBF (TUOCastR _ d) = typedUsageBF d
typedUsageBF (TUOSubMult _ d) = typedUsageBF d
typedUsageBF (TUOCon _ _ dfs) = typedSlotsUsageBF dfs
typedUsageBF (TUOSolo d) = typedUsageBF d
typedUsageBF (TUOCaseSolo (Is pm) _ dp da) =
    addCtxBF
        (sameLenTrans (sameLenSym (typedUsageLen da)) (scaleCtxLen pm (typedUsageLen dp)))
        (typedUsageBF da)
        (scaleCtxBF pm (typedUsageBF dp))
typedUsageBF (TUOCaseMatch (Is q) ds dm du) =
    let lmu = sameLenTrans (sameLenSym (typedUsageLen dm)) (typedUsageLen du)
        lAll = sameLenTrans (sameLenSym (scaleCtxLen q (typedUsageLen ds))) (supCtxLen (typedUsageLen dm) (typedUsageLen du))
     in addCtxBF lAll (scaleCtxBF q (typedUsageBF ds)) (supCtxBF lmu (typedUsageBF dm) (typedUsageBF du))
typedUsageBF (TUOCaseLit (Is q) ds da) =
    addCtxBF
        (sameLenTrans (sameLenSym (scaleCtxLen q (typedUsageLen ds))) (typedLitAltsUsageLen da))
        (scaleCtxBF q (typedUsageBF ds))
        (typedLitAltsUsageBF da)
typedUsageBF (TUOCase (Is q) _ _ ds da) =
    addCtxBF
        (sameLenTrans (sameLenSym (scaleCtxLen q (typedUsageLen ds))) (typedAltsUsageLen da))
        (scaleCtxBF q (typedUsageBF ds))
        (typedAltsUsageBF da)
typedUsageBF (TUOCaseR (Is q) _ _ ds da) =
    addCtxBF
        (sameLenTrans (sameLenSym (scaleCtxLen q (typedUsageLen ds))) (typedAltsRUsageLen da))
        (scaleCtxBF q (typedUsageBF ds))
        (typedAltsRUsageBF da)
typedUsageBF (TUOLet (Is pm) _ de db _ _) = case (typedUsageLen db, typedUsageBF db) of
    (SameLenCons _ _ slb, BFCCons _ _ bfb) ->
        addCtxBF
            (sameLenTrans (sameLenSym slb) (scaleCtxLen pm (typedUsageLen de)))
            bfb
            (scaleCtxBF pm (typedUsageBF de))
typedUsageBF (TUOFix d) = case typedUsageBF d of BFCCons _ _ bfe -> scaleCtxBF MMany bfe
typedUsageBF (TUOPack d) = typedUsageBF d
typedUsageBF (TUOUnpack (Is q) _ dp db _ _) = case (typedUsageLen db, typedUsageBF db) of
    (SameLenCons _ _ (SameLenCons _ _ slb), BFCCons _ _ (BFCCons _ _ bfb)) ->
        addCtxBF
            (sameLenTrans (sameLenSym slb) (scaleCtxLen q (typedUsageLen dp)))
            bfb
            (scaleCtxBF q (typedUsageBF dp))
typedUsageBF (TUOUnpackPack (Is q) _ dp db _ _) = case (typedUsageLen db, typedUsageBF db) of
    (SameLenCons _ _ (SameLenCons _ _ slb), BFCCons _ _ (BFCCons _ _ bfb)) ->
        addCtxBF
            (sameLenTrans (sameLenSym slb) (scaleCtxLen q (typedUsageLen dp)))
            bfb
            (scaleCtxBF q (typedUsageBF dp))
typedUsageBF (TUOUnpackCase _ dp da _) = case (typedAltsUsageLen da, typedAltsUsageBF da) of
    (SameLenCons _ _ sla, BFCCons _ _ bfa) ->
        addCtxBF
            (sameLenTrans (sameLenSym (scaleCtxLen MMany (typedUsageLen dp))) sla)
            (scaleCtxBF MMany (typedUsageBF dp))
            bfa
typedUsageBF (TUOUnpackNested _ dp da _ _) = case (typedAltsUsageLen da, typedAltsUsageBF da) of
    (SameLenCons _ _ (SameLenCons _ _ sla), BFCCons _ _ (BFCCons _ _ bfa)) ->
        addCtxBF
            (sameLenTrans (sameLenSym (scaleCtxLen MMany (typedUsageLen dp))) sla)
            (scaleCtxBF MMany (typedUsageBF dp))
            bfa
typedUsageBF (TUOPrivateField d) = typedUsageBF d
typedUsageBF (TUOObservedField _ d) = typedUsageBF d
typedUsageBF (TUOObservedCase (Is d0) _ _ dorig dp da _) = case (typedAltsUsageLen da, typedAltsUsageBF da) of
    (SameLenCons _ _ (SameLenCons _ _ sla), BFCCons _ bfd0 (BFCCons _ _ bfa)) ->
        let lOrig = scaleUCtxLen d0 (typedUsageLen dorig)
            lRight = addCtxLen sla lOrig
            bfRight = addCtxBF (sameLenTrans (sameLenSym sla) lOrig) bfa (scaleUCtxBF d0 bfd0 (typedUsageBF dorig))
         in addCtxBF (sameLenTrans (sameLenSym (scaleCtxLen MMany (typedUsageLen dp))) lRight) (scaleCtxBF MMany (typedUsageBF dp)) bfRight
typedUsageBF (TUOAbsurd _ _ bf _) = bf

-- ---------------------------------------------------------------------------
-- 4. First-order absurd-branch witnesses and single-pass checker
-- ---------------------------------------------------------------------------

-- | First-order witness that a branch terminates in 'EAbsurd' under binders and casts.
data IsAbsurdBranch (sig :: Sig) (g :: List Entry) (e :: Expr) (a :: Ty) where
    ABAbsurd ::
        CoHas sig g co t1 t2 ->
        Apart t1 t2 ->
        IsAbsurdBranch sig g (EAbsurd r co) r
    ABLams ::
        Is pm ->
        MultOfTy (lenCtx g) mp pm ->
        IsAbsurdBranch sig (ETerm a : g) body b ->
        IsAbsurdBranch sig g (ELam tm mp a body) (TArr tm (TTm (EMatch Unmatchable)) mp a (lowerTy b))
    ABLamR ::
        Is pm ->
        MultOfTy (lenCtx g) mp pm ->
        IsAbsurdBranch sig (ERet a : g) body b ->
        IsAbsurdBranch sig g (ELamR tm vis mp a body) (mkRetFun tm vis mp a b)
    ABTLam ::
        IsAbsurdBranch sig (EType k : g) body b ->
        IsAbsurdBranch sig g (ETLam tm k body) (TAll tm (TTm (EMatch Unmatchable)) k b)
    ABCoLam ::
        IsAbsurdBranch sig (ECoer t1 t2 : g) body b ->
        IsAbsurdBranch sig g (ECoLam t1 t2 body) (TCoArr t1 t2 b)
    ABCoLamR ::
        IsAbsurdBranch sig (ECoerR t1 t2 : g) body b ->
        IsAbsurdBranch sig g (ECoLamR t1 t2 body) (TCoArrR t1 t2 b)
    ABCast ::
        CoHas sig g co t1 t2 ->
        IsAbsurdBranch sig g e t1 ->
        IsAbsurdBranch sig g (ECast e co) t2
    ABCastR ::
        RCoHas sig g rco t1 t2 ->
        IsAbsurdBranch sig g e t1 ->
        IsAbsurdBranch sig g (ECastR e rco) t2
    ABSubMult ::
        SubMultHas sig g sc t1 t2 ->
        IsAbsurdBranch sig g e t1 ->
        IsAbsurdBranch sig g (ESubMult e sc) t2

-- | Instantiate an absurd branch at any valid 'BotFreeCtx' usage matching @g@.
instantiateAbsurd ::
    foreach (g :: List Entry) (e :: Expr) (delta :: UsageCtx) ->
    IsAbsurdBranch sig g e a ->
    BotFreeCtx delta ->
    SameLen g delta ->
    TypedUsageOk sig g e a delta
instantiateAbsurd _ _ _ (ABAbsurd c ap) bf sl = TUOAbsurd c ap bf sl
instantiateAbsurd g (ELam _ _ a body) delta (ABLams (Is pm) eq ab) bf sl =
    TUOLam
        (Is pm)
        eq
        (instantiateAbsurd (ETerm a : g) body (UMult pm : delta) ab (BFCCons (UMult pm) (BFMult pm) bf) (SameLenCons (ETerm a) (UMult pm) sl))
        (SUMult SMRefl)
instantiateAbsurd g (ELamR _ _ _ a body) delta (ABLamR (Is pm) eq ab) bf sl =
    TUOLamR
        (Is pm)
        eq
        (instantiateAbsurd (ERet a : g) body (UMult pm : delta) ab (BFCCons (UMult pm) (BFMult pm) bf) (SameLenCons (ERet a) (UMult pm) sl))
        (SUMult SMRefl)
instantiateAbsurd g (ETLam _ k body) delta (ABTLam ab) bf sl =
    TUOTLam
        (instantiateAbsurd (EType k : g) body (UZero : delta) ab (BFCCons UZero BFZero bf) (SameLenCons (EType k) UZero sl))
        SUZero
instantiateAbsurd g (ECoLam t1 t2 body) delta (ABCoLam ab) bf sl =
    TUOCoLam
        (instantiateAbsurd (ECoer t1 t2 : g) body (UZero : delta) ab (BFCCons UZero BFZero bf) (SameLenCons (ECoer t1 t2) UZero sl))
        SUZero
instantiateAbsurd g (ECoLamR t1 t2 body) delta (ABCoLamR ab) bf sl =
    TUOCoLamR
        (instantiateAbsurd (ECoerR t1 t2 : g) body (UZero : delta) ab (BFCCons UZero BFZero bf) (SameLenCons (ECoerR t1 t2) UZero sl))
        SUZero
instantiateAbsurd g (ECast e0 _) delta (ABCast c ab) bf sl =
    TUOCast c (instantiateAbsurd g e0 delta ab bf sl)
instantiateAbsurd g (ECastR e0 _) delta (ABCastR r ab) bf sl =
    TUOCastR r (instantiateAbsurd g e0 delta ab bf sl)
instantiateAbsurd g (ESubMult e0 _) delta (ABSubMult s ab) bf sl =
    TUOSubMult s (instantiateAbsurd g e0 delta ab bf sl)

-- | First-order witness that all ordinary case alternatives are absurd.
data AllAbsurdAlts (sig :: Sig) (g :: List Entry) (q :: Ty) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (r :: Ty) where
    AAEmpty :: AllAbsurdAlts sig g q [] [] ts r
    AAOne ::
        SlotMultsOk q slots (tyArgs (revTys ts)) pis ->
        IsAbsurdBranch sig g alt (galtTy slots pis (tyArgs (revTys ts)) r) ->
        AllAbsurdAlts sig g q [alt] [MkCon slots] ts r
    AACons ::
        SlotMultsOk q slots (tyArgs (revTys ts)) pis ->
        IsAbsurdBranch sig g alt (galtTy slots pis (tyArgs (revTys ts)) r) ->
        AllAbsurdAlts sig g q (a2 : alts) (c2 : cs) ts r ->
        AllAbsurdAlts sig g q (alt : a2 : alts) (MkCon slots : c2 : cs) ts r

-- | Checked output of ordinary case alternatives.
data CheckedTypedAlts (sig :: Sig) (g :: List Entry) (q :: Ty) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (r :: Ty) where
    CheckedTypedAlts ::
        foreach (delta :: UsageCtx) ->
        TypedAltsUsageOk sig g q alts cs ts r delta ->
        CheckedTypedAlts sig g q alts cs ts r

-- | Instantiate all-absurd ordinary alternatives at a target 'BotFreeCtx' usage.
instantiateAbsurdAlts ::
    foreach (g :: List Entry) (alts :: List Expr) (delta :: UsageCtx) ->
    AllAbsurdAlts sig g q alts cs ts r ->
    BotFreeCtx delta ->
    SameLen g delta ->
    CheckedTypedAlts sig g q alts cs ts r
instantiateAbsurdAlts _ [] delta AAEmpty bf sl = CheckedTypedAlts delta (TAUEmpty bf sl)
instantiateAbsurdAlts g [alt] delta (AAOne sm ab) bf sl =
    CheckedTypedAlts delta (TAUOne sm (instantiateAbsurd g alt delta ab bf sl))
instantiateAbsurdAlts g (alt : a2 : alts) delta (AACons sm ab rest) bf sl =
    let uAlt = instantiateAbsurd g alt delta ab bf sl
     in case instantiateAbsurdAlts g (a2 : alts) delta rest bf sl of
            CheckedTypedAlts dRest uRest -> CheckedTypedAlts (supCtx delta dRest) (TAUCons sm uAlt uRest)

-- | First-order witness that all retained case alternatives are absurd.
data AllAbsurdAltsR (sig :: Sig) (g :: List Entry) (q :: Ty) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (i :: Ty) (d :: Nat) (j :: Nat) (r :: Ty) where
    AAREmpty :: AllAbsurdAltsR sig g q [] [] ts i d j r
    AAROne ::
        FieldsOf slots mpis fs ->
        FieldMultsOk q mpis (tyArgs (revTys ts)) pis ->
        IsAbsurdBranch sig g alt (altTy pis fs (tyArgs (revTys ts)) i d j ts r []) ->
        AllAbsurdAltsR sig g q [alt] [MkCon slots] ts i d j r
    AARCons ::
        FieldsOf slots mpis fs ->
        FieldMultsOk q mpis (tyArgs (revTys ts)) pis ->
        IsAbsurdBranch sig g alt (altTy pis fs (tyArgs (revTys ts)) i d j ts r []) ->
        AllAbsurdAltsR sig g q (a2 : alts) (c2 : cs) ts i d (Succ j) r ->
        AllAbsurdAltsR sig g q (alt : a2 : alts) (MkCon slots : c2 : cs) ts i d j r

-- | Checked output of retained case alternatives.
data CheckedTypedAltsR (sig :: Sig) (g :: List Entry) (q :: Ty) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (i :: Ty) (d :: Nat) (j :: Nat) (r :: Ty) where
    CheckedTypedAltsR ::
        foreach (delta :: UsageCtx) ->
        TypedAltsRUsageOk sig g q alts cs ts i d j r delta ->
        CheckedTypedAltsR sig g q alts cs ts i d j r

-- | Instantiate all-absurd retained alternatives at a target 'BotFreeCtx' usage.
instantiateAbsurdAltsR ::
    foreach (g :: List Entry) (alts :: List Expr) (delta :: UsageCtx) ->
    AllAbsurdAltsR sig g q alts cs ts i d j r ->
    BotFreeCtx delta ->
    SameLen g delta ->
    CheckedTypedAltsR sig g q alts cs ts i d j r
instantiateAbsurdAltsR _ [] delta AAREmpty bf sl = CheckedTypedAltsR delta (TARUEmpty bf sl)
instantiateAbsurdAltsR g [alt] delta (AAROne fof fm ab) bf sl =
    CheckedTypedAltsR delta (TARUOne fof fm (instantiateAbsurd g alt delta ab bf sl))
instantiateAbsurdAltsR g (alt : a2 : alts) delta (AARCons fof fm ab rest) bf sl =
    let uAlt = instantiateAbsurd g alt delta ab bf sl
     in case instantiateAbsurdAltsR g (a2 : alts) delta rest bf sl of
            CheckedTypedAltsR dRest uRest -> CheckedTypedAltsR (supCtx delta dRest) (TARUCons fof fm uAlt uRest)

-- | Intermediate result of checking an expression: concrete usage or an absurd branch.
data UsageRes (sig :: Sig) (g :: List Entry) (e :: Expr) (a :: Ty) where
    URConcrete ::
        Is a ->
        foreach (delta :: UsageCtx) ->
        TypedUsageOk sig g e a delta ->
        UsageRes sig g e a
    URAbsurd ::
        Is a ->
        IsAbsurdBranch sig g e a ->
        UsageRes sig g e a

-- | Convert a 'UsageRes' to a concrete 'TypedUsageOk', defaulting absurd terms to 'zeroCtx'.
data ConcreteUsage (sig :: Sig) (g :: List Entry) (e :: Expr) (a :: Ty) where
    ConcreteUsage ::
        Is a ->
        foreach (delta :: UsageCtx) ->
        TypedUsageOk sig g e a delta ->
        ConcreteUsage sig g e a

-- | Realize a 'UsageRes' as a concrete usage context.
toConcreteUsage ::
    foreach (g :: List Entry) (e :: Expr) ->
    UsageRes sig g e a ->
    ConcreteUsage sig g e a
toConcreteUsage _ _ (URConcrete ia delta u) = ConcreteUsage ia delta u
toConcreteUsage g e (URAbsurd ia ab) =
    ConcreteUsage ia (zeroCtx g) (instantiateAbsurd g e (zeroCtx g) ab (zeroCtxBF g) (zeroCtxLen g))

-- | Intermediate result of checking ordinary alternatives.
data AltsRes (sig :: Sig) (g :: List Entry) (q :: Ty) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (r :: Ty) where
    ARConcrete ::
        foreach (delta :: UsageCtx) ->
        TypedAltsUsageOk sig g q alts cs ts r delta ->
        AltsRes sig g q alts cs ts r
    ARAllAbsurd ::
        AllAbsurdAlts sig g q alts cs ts r ->
        AltsRes sig g q alts cs ts r

-- | Realize an 'AltsRes' at 'zeroCtx' when every branch is absurd.
toConcreteAlts ::
    foreach (g :: List Entry) (alts :: List Expr) ->
    AltsRes sig g q alts cs ts r ->
    CheckedTypedAlts sig g q alts cs ts r
toConcreteAlts _ _ (ARConcrete delta u) = CheckedTypedAlts delta u
toConcreteAlts g alts (ARAllAbsurd aa) = instantiateAbsurdAlts g alts (zeroCtx g) aa (zeroCtxBF g) (zeroCtxLen g)

-- | Intermediate result of checking retained alternatives.
data AltsRRes (sig :: Sig) (g :: List Entry) (q :: Ty) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (i :: Ty) (d :: Nat) (j :: Nat) (r :: Ty) where
    ARRConcrete ::
        foreach (delta :: UsageCtx) ->
        TypedAltsRUsageOk sig g q alts cs ts i d j r delta ->
        AltsRRes sig g q alts cs ts i d j r
    ARRAllAbsurd ::
        AllAbsurdAltsR sig g q alts cs ts i d j r ->
        AltsRRes sig g q alts cs ts i d j r

-- | Realize an 'AltsRRes' at 'zeroCtx' when every branch is absurd.
toConcreteAltsR ::
    foreach (g :: List Entry) (alts :: List Expr) ->
    AltsRRes sig g q alts cs ts i d j r ->
    CheckedTypedAltsR sig g q alts cs ts i d j r
toConcreteAltsR _ _ (ARRConcrete delta u) = CheckedTypedAltsR delta u
toConcreteAltsR g alts (ARRAllAbsurd aa) = instantiateAbsurdAltsR g alts (zeroCtx g) aa (zeroCtxBF g) (zeroCtxLen g)

-- | Checked output of constructor argument usage checking.
data CheckedTypedSlots (sig :: Sig) (g :: List Entry) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Arg) where
    CheckedTypedSlots ::
        foreach (delta :: UsageCtx) ->
        TypedSlotsUsageOk sig g slots xs kos es env delta ->
        CheckedTypedSlots sig g slots xs kos es env

-- | Checked output of literal case branch usage checking.
data CheckedTypedLitAlts (sig :: Sig) (g :: List Entry) (p :: PrimTy) (q :: Mult) (ks :: List PrimLit) (arms :: List Expr) (def :: Expr) (r :: Ty) where
    CheckedTypedLitAlts ::
        foreach (delta :: UsageCtx) ->
        TypedLitAltsUsageOk sig g p q ks arms def r delta ->
        CheckedTypedLitAlts sig g p q ks arms def r

-- | Public verified output of 'checkTypedUsage'.
data CheckedTypedUsage (sig :: Sig) (g :: List Entry) (e :: Expr) (a :: Ty) where
    CheckedTypedUsage ::
        foreach (delta :: UsageCtx) ->
        TypedUsageOk sig g e a delta ->
        CheckedTypedUsage sig g e a

-- | Check constructor arguments structurally along 'SlotsOk'.
checkTypedSlots ::
    foreach (sig :: Sig) (g :: List Entry) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Arg) ->
    SlotsOk sig g slots xs kos es env ->
    Maybe (CheckedTypedSlots sig g slots xs kos es env)
checkTypedSlots _ g [] [] [] [] _ SlotsNil = Just (CheckedTypedSlots (zeroCtx g) (TSUNil (Is g)))
checkTypedSlots sig g (SEx _ : slots) (x : xs) kos es env (SlotsEx _ rest) =
    case checkTypedSlots sig g slots xs kos es (ArgTy x : env) rest of
        Just (CheckedTypedSlots d dr) -> Just (CheckedTypedSlots d (TSUEx dr))
        Nothing -> Nothing
checkTypedSlots sig g (SEq (MkEqn _ _) : slots) xs (RANom ko : kos) es env (SlotsEq _ rest) =
    case checkTypedSlots sig g slots xs kos es (ArgCo ko : env) rest of
        Just (CheckedTypedSlots d dr) -> Just (CheckedTypedSlots d (TSUEq dr))
        Nothing -> Nothing
checkTypedSlots sig g (SEqR (MkEqn _ _) : slots) xs (RARep _ : kos) es env (SlotsEqR _ rest) =
    case checkTypedSlots sig g slots xs kos es env rest of
        Just (CheckedTypedSlots d dr) -> Just (CheckedTypedSlots d (TSUEqR dr))
        Nothing -> Nothing
checkTypedSlots sig g (SSizeOrd _ _ _ _ : slots) xs (RASizeOrd _ : kos) es env (SlotsSizeOrd _ rest) =
    case checkTypedSlots sig g slots xs kos es env rest of
        Just (CheckedTypedSlots d dr) -> Just (CheckedTypedSlots d (TSUSizeOrd dr))
        Nothing -> Nothing
checkTypedSlots sig g (SPrimField _ : slots) xs kos (e : es) env (SlotsPrim de rest) =
    case checkTypedUsageRes sig g e de of
        Just ur -> case toConcreteUsage g e ur of
            ConcreteUsage _ dE uE -> case checkTypedSlots sig g slots xs kos es env rest of
                Just (CheckedTypedSlots dR uR) -> Just (CheckedTypedSlots (addCtx (scaleCtx MMany dE) dR) (TSUPrim uE uR))
                Nothing -> Nothing
        Nothing -> Nothing
checkTypedSlots sig g (SField mp _ : slots) xs kos (e : es) env (SlotsField de rest) =
    case parseMultAt (lenCtx g) (substParamsD Zero env mp) of
        Just (ParsedMult m eq) -> case checkTypedUsageRes sig g e de of
            Just ur -> case toConcreteUsage g e ur of
                ConcreteUsage _ dE uE -> case checkTypedSlots sig g slots xs kos es (ArgTy (reflect e) : env) rest of
                    Just (CheckedTypedSlots dR uR) ->
                        Just (CheckedTypedSlots (addCtx (scaleCtx m dE) dR) (TSUField (Is m) eq uE uR))
                    Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing

-- | Check ordinary case alternatives structurally along 'AltsOk', aligning absurd branches.
checkTypedAlts ::
    foreach (sig :: Sig) (g :: List Entry) (alts :: List Expr) ->
    AltsOk sig g q alts cs ts r ->
    Maybe (AltsRes sig g q alts cs ts r)
checkTypedAlts _ _ [] AltsNil = Just (ARAllAbsurd AAEmpty)
checkTypedAlts sig g (alt : restAlts) (AltsCons sm dAlt restOk) = case restOk of
    AltsNil -> case restAlts of
        [] -> case checkTypedUsageRes sig g alt dAlt of
            Just (URAbsurd _ ab) -> Just (ARAllAbsurd (AAOne sm ab))
            Just (URConcrete _ d u) -> Just (ARConcrete d (TAUOne sm u))
            Nothing -> Nothing
    AltsCons _ _ _ -> case restAlts of
        a2 : alts2 -> case checkTypedUsageRes sig g alt dAlt of
            Nothing -> Nothing
            Just rAlt -> case checkTypedAlts sig g (a2 : alts2) restOk of
                Nothing -> Nothing
                Just rRest -> case (rAlt, rRest) of
                    (URAbsurd _ ab, ARAllAbsurd aaRest) -> Just (ARAllAbsurd (AACons sm ab aaRest))
                    (URAbsurd _ ab, ARConcrete dRest uRest) ->
                        let uAlt = instantiateAbsurd g alt dRest ab (typedAltsUsageBF uRest) (typedAltsUsageLen uRest)
                         in Just (ARConcrete (supCtx dRest dRest) (TAUCons sm uAlt uRest))
                    (URConcrete _ dAlt' uAlt, ARAllAbsurd aaRest) ->
                        case instantiateAbsurdAlts g (a2 : alts2) dAlt' aaRest (typedUsageBF uAlt) (typedUsageLen uAlt) of
                            CheckedTypedAlts dRest uRest -> Just (ARConcrete (supCtx dAlt' dRest) (TAUCons sm uAlt uRest))
                    (URConcrete _ dAlt' uAlt, ARConcrete dRest uRest) ->
                        Just (ARConcrete (supCtx dAlt' dRest) (TAUCons sm uAlt uRest))

-- | Check retained case alternatives structurally along 'AltsROk', aligning absurd branches.
checkTypedAltsR ::
    foreach (sig :: Sig) (g :: List Entry) (alts :: List Expr) ->
    AltsROk sig g q alts cs ts i d j r ->
    Maybe (AltsRRes sig g q alts cs ts i d j r)
checkTypedAltsR _ _ [] AltsRNil = Just (ARRAllAbsurd AAREmpty)
checkTypedAltsR sig g (alt : restAlts) (AltsRCons fof fm dAlt restOk) = case restOk of
    AltsRNil -> case restAlts of
        [] -> case checkTypedUsageRes sig g alt dAlt of
            Just (URAbsurd _ ab) -> Just (ARRAllAbsurd (AAROne fof fm ab))
            Just (URConcrete _ d u) -> Just (ARRConcrete d (TARUOne fof fm u))
            Nothing -> Nothing
    AltsRCons _ _ _ _ -> case restAlts of
        a2 : alts2 -> case checkTypedUsageRes sig g alt dAlt of
            Nothing -> Nothing
            Just rAlt -> case checkTypedAltsR sig g (a2 : alts2) restOk of
                Nothing -> Nothing
                Just rRest -> case (rAlt, rRest) of
                    (URAbsurd _ ab, ARRAllAbsurd aaRest) -> Just (ARRAllAbsurd (AARCons fof fm ab aaRest))
                    (URAbsurd _ ab, ARRConcrete dRest uRest) ->
                        let uAlt = instantiateAbsurd g alt dRest ab (typedAltsRUsageBF uRest) (typedAltsRUsageLen uRest)
                         in Just (ARRConcrete (supCtx dRest dRest) (TARUCons fof fm uAlt uRest))
                    (URConcrete _ dAlt' uAlt, ARRAllAbsurd aaRest) ->
                        case instantiateAbsurdAltsR g (a2 : alts2) dAlt' aaRest (typedUsageBF uAlt) (typedUsageLen uAlt) of
                            CheckedTypedAltsR dRest uRest -> Just (ARRConcrete (supCtx dAlt' dRest) (TARUCons fof fm uAlt uRest))
                    (URConcrete _ dAlt' uAlt, ARRConcrete dRest uRest) ->
                        Just (ARRConcrete (supCtx dAlt' dRest) (TARUCons fof fm uAlt uRest))

-- | Check literal case branches and default branch at scrutinee multiplicity @q@.
checkTypedLitAlts ::
    foreach (sig :: Sig) (g :: List Entry) (p :: PrimTy) (q :: Mult) (arms :: List Expr) (def :: Expr) ->
    LitBranches sig (ETerm (TPrim p) : g) ks arms (shiftTy Zero r) ->
    HasType sig (ETerm (TPrim p) : g) def (shiftTy Zero r) ->
    Maybe (CheckedTypedLitAlts sig g p q ks arms def r)
checkTypedLitAlts sig g p q [] def LBNil dDef =
    case checkTypedUsageRes sig (ETerm (TPrim p) : g) def dDef of
        Just ur -> case toConcreteUsage (ETerm (TPrim p) : g) def ur of
            ConcreteUsage _ (d0 : dd) uDef -> case checkSubUsage d0 (UMult q) of
                Just sub -> Just (CheckedTypedLitAlts dd (TLUNil uDef sub))
                Nothing -> Nothing
            ConcreteUsage _ [] uDef -> case typedUsageLen uDef of {}
        Nothing -> Nothing
checkTypedLitAlts sig g p q (arm : arms) def (LBCons dArm rest) dDef =
    case checkTypedUsageRes sig (ETerm (TPrim p) : g) arm dArm of
        Just ur -> case toConcreteUsage (ETerm (TPrim p) : g) arm ur of
            ConcreteUsage _ (d0 : da) uArm -> case checkSubUsage d0 (UMult q) of
                Just sub -> case checkTypedLitAlts sig g p q arms def rest dDef of
                    Just (CheckedTypedLitAlts dr uRest) -> Just (CheckedTypedLitAlts (supCtx da dr) (TLUCons uArm sub uRest))
                    Nothing -> Nothing
                Nothing -> Nothing
            ConcreteUsage _ [] uArm -> case typedUsageLen uArm of {}
        Nothing -> Nothing

-- | Single-pass graded usage checker driven structurally by 'HasType'.
checkTypedUsageRes ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    HasType sig g e a ->
    Maybe (UsageRes sig g e a)
checkTypedUsageRes sig g e d = case e of
    EVar x -> case d of
        TyVar l -> case entryAt g l of
            Is (ETerm a) -> Just (URConcrete (Is a) (singleCtx g x) (TUOVar (Is g) (Is x) l))
        TyVarR l -> case entryAt g l of
            Is (ERet a) -> Just (URConcrete (Is a) (singleCtx g x) (TUOVarR (Is g) (Is x) l))
        TyVarTR l -> case entryAt g l of
            Is (ETypeR a) -> Just (URConcrete (Is a) (singleCtx g x) (TUOVarTR (Is g) (Is x) l))
    EMatch _ -> case d of
        TyMatch -> Just (URConcrete (Is TMatchability) (zeroCtx g) (TUOMatch (Is g)))
    EMultOne -> case d of
        TyMultOne -> Just (URConcrete (Is TMultiplicity) (zeroCtx g) (TUOMultOne (Is g)))
    EMultMany -> case d of
        TyMultMany -> Just (URConcrete (Is TMultiplicity) (zeroCtx g) (TUOMultMany (Is g)))
    EMultMul p q -> case d of
        TyMultMul dP dQ -> case checkTypedUsageRes sig g p dP of
            Just rp -> case toConcreteUsage g p rp of
                ConcreteUsage _ dp uP -> case checkTypedUsageRes sig g q dQ of
                    Just rq -> case toConcreteUsage g q rq of
                        ConcreteUsage _ dq uQ -> Just (URConcrete (Is TMultiplicity) (addCtx dp dq) (TUOMultMul uP uQ))
                    Nothing -> Nothing
            Nothing -> Nothing
    ELit l -> case d of
        TyLit -> Just (URConcrete (Is (TPrim (litType l))) (zeroCtx g) (TUOLit (Is g)))
    ELam tm mp a body -> case d of
        TyLam _ _ db _ -> case parseMultAt (lenCtx g) mp of
            Just (ParsedMult pm eq) -> case checkTypedUsageRes sig (ETerm a : g) body db of
                Just (URAbsurd (Is b) ab) ->
                    Just (URAbsurd (Is (TArr tm (TTm (EMatch Unmatchable)) mp a (lowerTy b))) (ABLams (Is pm) eq ab))
                Just (URConcrete (Is b) (d0 : db') uB) -> case checkSubUsage d0 (UMult pm) of
                    Just sub ->
                        Just
                            ( URConcrete
                                (Is (TArr tm (TTm (EMatch Unmatchable)) mp a (lowerTy b)))
                                db'
                                (TUOLam (Is pm) eq uB sub)
                            )
                    Nothing -> Nothing
                Just (URConcrete _ [] uB) -> case typedUsageLen uB of {}
                Nothing -> Nothing
            Nothing -> Nothing
    ELamR tm vis mp a body -> case d of
        TyLamR _ _ _ db -> case parseMultAt (lenCtx g) mp of
            Just (ParsedMult pm eq) -> case checkTypedUsageRes sig (ERet a : g) body db of
                Just (URAbsurd (Is b) ab) ->
                    Just (URAbsurd (Is (mkRetFun tm vis mp a b)) (ABLamR (Is pm) eq ab))
                Just (URConcrete (Is b) (d0 : db') uB) -> case checkSubUsage d0 (UMult pm) of
                    Just sub -> Just (URConcrete (Is (mkRetFun tm vis mp a b)) db' (TUOLamR (Is pm) eq uB sub))
                    Nothing -> Nothing
                Just (URConcrete _ [] uB) -> case typedUsageLen uB of {}
                Nothing -> Nothing
            Nothing -> Nothing
    EApp f arg -> case d of
        TyApp dF dA -> case checkTypedUsageRes sig g f dF of
            Just rf -> case toConcreteUsage g f rf of
                ConcreteUsage isF df uF -> case arrParts isF of
                    ArrParts _ mp _ b -> case parseMultAt (lenCtx g) mp of
                        Just (ParsedMult pm eq) -> case checkTypedUsageRes sig g arg dA of
                            Just ra -> case toConcreteUsage g arg ra of
                                ConcreteUsage _ da uA ->
                                    Just (URConcrete (Is b) (addCtx df (scaleCtx pm da)) (TUOApp (Is pm) eq uF uA))
                            Nothing -> Nothing
                        Nothing -> Nothing
            Nothing -> Nothing
        TyAppR dF dA -> case checkTypedUsageRes sig g f dF of
            Just rf -> case toConcreteUsage g f rf of
                ConcreteUsage isF df uF -> case piParts isF of
                    PiParts _ mp _ b -> case parseMultAt (lenCtx g) mp of
                        Just (ParsedMult pm eq) -> case checkTypedUsageRes sig g arg dA of
                            Just ra -> case toConcreteUsage g arg ra of
                                ConcreteUsage _ da uA ->
                                    Just (URConcrete (Is (instTm b arg)) (addCtx df (scaleCtx pm da)) (TUOAppR (Is pm) eq uF uA))
                            Nothing -> Nothing
                        Nothing -> Nothing
            Nothing -> Nothing
    ETLam tm k body -> case d of
        TyTLam _ _ db -> case checkTypedUsageRes sig (EType k : g) body db of
            Just (URAbsurd (Is b) ab) -> Just (URAbsurd (Is (TAll tm (TTm (EMatch Unmatchable)) k b)) (ABTLam ab))
            Just (URConcrete (Is b) (d0 : db') uB) -> case checkSubUsage d0 UZero of
                Just sub -> Just (URConcrete (Is (TAll tm (TTm (EMatch Unmatchable)) k b)) db' (TUOTLam uB sub))
                Nothing -> Nothing
            Just (URConcrete _ [] uB) -> case typedUsageLen uB of {}
            Nothing -> Nothing
    ETApp e0 t -> case d of
        TyTApp dE _ -> case checkTypedUsageRes sig g e0 dE of
            Just re -> case toConcreteUsage g e0 re of
                ConcreteUsage isE de uE -> case allParts isE of
                    AllParts _ _ b -> Just (URConcrete (Is (instTy b t)) de (TUOTApp uE))
            Nothing -> Nothing
    ECoLam t1 t2 body -> case d of
        TyCoLam _ _ _ db -> case checkTypedUsageRes sig (ECoer t1 t2 : g) body db of
            Just (URAbsurd (Is b) ab) -> Just (URAbsurd (Is (TCoArr t1 t2 b)) (ABCoLam ab))
            Just (URConcrete (Is b) (d0 : db') uB) -> case checkSubUsage d0 UZero of
                Just sub -> Just (URConcrete (Is (TCoArr t1 t2 b)) db' (TUOCoLam uB sub))
                Nothing -> Nothing
            Just (URConcrete _ [] uB) -> case typedUsageLen uB of {}
            Nothing -> Nothing
    ECoLamR t1 t2 body -> case d of
        TyCoLamR _ _ _ db -> case checkTypedUsageRes sig (ECoerR t1 t2 : g) body db of
            Just (URAbsurd (Is b) ab) -> Just (URAbsurd (Is (TCoArrR t1 t2 b)) (ABCoLamR ab))
            Just (URConcrete (Is b) (d0 : db') uB) -> case checkSubUsage d0 UZero of
                Just sub -> Just (URConcrete (Is (TCoArrR t1 t2 b)) db' (TUOCoLamR uB sub))
                Nothing -> Nothing
            Just (URConcrete _ [] uB) -> case typedUsageLen uB of {}
            Nothing -> Nothing
    ECoApp f co -> case d of
        TyCoApp dF _ -> case checkTypedUsageRes sig g f dF of
            Just rf -> case toConcreteUsage g f rf of
                ConcreteUsage isF df uF -> case coArrParts isF of
                    CoArrParts _ _ b -> Just (URConcrete (Is (instCo b co)) df (TUOCoApp uF))
            Nothing -> Nothing
    ECoAppR f co -> case d of
        TyCoAppR dF _ -> case checkTypedUsageRes sig g f dF of
            Just rf -> case toConcreteUsage g f rf of
                ConcreteUsage isF df uF -> case rcoArrParts isF of
                    RCoArrParts _ _ b -> Just (URConcrete (Is (instRCo b co)) df (TUOCoAppR uF))
            Nothing -> Nothing
    ECast e0 co -> case d of
        TyCast dE c _ -> case coEnds sig g co c of
            Is2 _ t2 -> case checkTypedUsageRes sig g e0 dE of
                Just (URAbsurd _ ab) -> Just (URAbsurd (Is t2) (ABCast c ab))
                Just (URConcrete _ de uE) -> Just (URConcrete (Is t2) de (TUOCast c uE))
                Nothing -> Nothing
        TyCastSolo dE c _ -> case coEnds sig g co c of
            Is2 _ t2 -> case checkTypedUsageRes sig g e0 dE of
                Just (URAbsurd _ ab) -> Just (URAbsurd (Is t2) (ABCast c ab))
                Just (URConcrete _ de uE) -> Just (URConcrete (Is t2) de (TUOCast c uE))
                Nothing -> Nothing
        TyCastPrim dE c -> case coEnds sig g co c of
            Is2 _ t2 -> case checkTypedUsageRes sig g e0 dE of
                Just (URAbsurd _ ab) -> Just (URAbsurd (Is t2) (ABCast c ab))
                Just (URConcrete _ de uE) -> Just (URConcrete (Is t2) de (TUOCast c uE))
                Nothing -> Nothing
    ECastR e0 rco -> case d of
        TyCastR dE r _ -> case rcoEnds sig g rco r of
            Is2 _ t2 -> case checkTypedUsageRes sig g e0 dE of
                Just (URAbsurd _ ab) -> Just (URAbsurd (Is t2) (ABCastR r ab))
                Just (URConcrete _ de uE) -> Just (URConcrete (Is t2) de (TUOCastR r uE))
                Nothing -> Nothing
        TyCastRSolo dE r _ -> case rcoEnds sig g rco r of
            Is2 _ t2 -> case checkTypedUsageRes sig g e0 dE of
                Just (URAbsurd _ ab) -> Just (URAbsurd (Is t2) (ABCastR r ab))
                Just (URConcrete _ de uE) -> Just (URConcrete (Is t2) de (TUOCastR r uE))
                Nothing -> Nothing
        TyCastRPrim dE r -> case rcoEnds sig g rco r of
            Is2 _ t2 -> case checkTypedUsageRes sig g e0 dE of
                Just (URAbsurd _ ab) -> Just (URAbsurd (Is t2) (ABCastR r ab))
                Just (URConcrete _ de uE) -> Just (URConcrete (Is t2) de (TUOCastR r uE))
                Nothing -> Nothing
    ESubMult e0 sc -> case d of
        TySubMult dE dsc -> case subMultEnds sig g sc dsc of
            Is2 _ t2 -> case checkTypedUsageRes sig g e0 dE of
                Just (URAbsurd _ ab) -> Just (URAbsurd (Is t2) (ABSubMult dsc ab))
                Just (URConcrete _ de uE) -> Just (URConcrete (Is t2) de (TUOSubMult dsc uE))
                Nothing -> Nothing
    ECon dc _ ts _ xs kos es -> case d of
        TyCon ld@(LookupAlg ld' alg) li _ slotsOk -> case alg of
            AlgInd -> case lookupVal sig ld' of
                Is (MkDecl _ cs) -> case lookupVal cs li of
                    Is (MkCon slots) -> case checkTypedSlots sig g slots xs kos es (tyArgs (revTys ts)) slotsOk of
                        Just (CheckedTypedSlots delta uSlots) ->
                            Just (URConcrete (Is (tConApp dc ts)) delta (TUOCon ld li uSlots))
                        Nothing -> Nothing
            AlgCo -> case lookupVal sig ld' of
                Is (MkCoDecl _ cs) -> case lookupVal cs li of
                    Is (MkCon slots) -> case checkTypedSlots sig g slots xs kos es (tyArgs (revTys ts)) slotsOk of
                        Just (CheckedTypedSlots delta uSlots) ->
                            Just (URConcrete (Is (tConApp dc ts)) delta (TUOCon ld li uSlots))
                        Nothing -> Nothing
    ESolo field -> case d of
        TySolo _ dField -> case checkTypedUsageRes sig g field dField of
            Just rf -> case toConcreteUsage g field rf of
                ConcreteUsage (Is a) delta uField -> Just (URConcrete (Is (TSolo a)) delta (TUOSolo uField))
            Nothing -> Nothing
    ECaseSolo producer arm -> case d of
        TyCaseSolo mult dP dA _ -> case (checkTypedUsageRes sig g producer dP, checkTypedUsageRes sig g arm dA) of
            (Just rp, Just ra) -> case (toConcreteUsage g producer rp, toConcreteUsage g arm ra) of
                (ConcreteUsage _ dp uP, ConcreteUsage iArm da uA) -> case arrParts iArm of
                    ArrParts _ _ _ r -> case mult of
                        SoloOne -> Just (URConcrete (Is r) (addCtx da (scaleCtx MOne dp)) (TUOCaseSolo (Is MOne) MOOne uP uA))
                        SoloMany -> Just (URConcrete (Is r) (addCtx da (scaleCtx MMany dp)) (TUOCaseSolo (Is MMany) MOMany uP uA))
            _ -> Nothing
    ECaseMatch scrut r m u -> case d of
        TyCaseMatch dS _ dM dU -> case checkTypedUsageRes sig g scrut dS of
            Just rs -> case toConcreteUsage g scrut rs of
                ConcreteUsage _ ds uS -> case (checkTypedUsageRes sig g m dM, checkTypedUsageRes sig g u dU) of
                    (Just (URAbsurd _ abM), Just (URAbsurd _ abU)) ->
                        let uM = instantiateAbsurd g m (zeroCtx g) abM (zeroCtxBF g) (zeroCtxLen g)
                            uU = instantiateAbsurd g u (zeroCtx g) abU (zeroCtxBF g) (zeroCtxLen g)
                         in Just (URConcrete (Is r) (addCtx (scaleCtx MOne ds) (supCtx (zeroCtx g) (zeroCtx g))) (TUOCaseMatch (Is MOne) uS uM uU))
                    (Just (URAbsurd _ abM), Just (URConcrete _ du uU)) ->
                        let uM = instantiateAbsurd g m du abM (typedUsageBF uU) (typedUsageLen uU)
                         in Just (URConcrete (Is r) (addCtx (scaleCtx MOne ds) (supCtx du du)) (TUOCaseMatch (Is MOne) uS uM uU))
                    (Just (URConcrete _ dm uM), Just (URAbsurd _ abU)) ->
                        let uU = instantiateAbsurd g u dm abU (typedUsageBF uM) (typedUsageLen uM)
                         in Just (URConcrete (Is r) (addCtx (scaleCtx MOne ds) (supCtx dm dm)) (TUOCaseMatch (Is MOne) uS uM uU))
                    (Just (URConcrete _ dm uM), Just (URConcrete _ du uU)) ->
                        Just (URConcrete (Is r) (addCtx (scaleCtx MOne ds) (supCtx dm du)) (TUOCaseMatch (Is MOne) uS uM uU))
                    _ -> Nothing
            Nothing -> Nothing
    EIntAdd _ a b -> case d of
        TyIntAdd dA dB -> case (checkTypedUsageRes sig g a dA, checkTypedUsageRes sig g b dB) of
            (Just resultA, Just resultB) ->
                case (toConcreteUsage g a resultA, toConcreteUsage g b resultB) of
                    (ConcreteUsage _ da useA, ConcreteUsage _ db useB) ->
                        Just (URConcrete (Is (TPrim PInt)) (addCtx (scaleCtx MMany da) (scaleCtx MMany db)) (TUOIntAdd useA useB))
            _ -> Nothing
    ECaseLit scrut r _ arms def -> case d of
        TyCaseLit dS _ _ lbs dDef -> case checkTypedUsageRes sig g scrut dS of
            Just rs -> case toConcreteUsage g scrut rs of
                ConcreteUsage (Is (TPrim p)) ds uS ->
                    case checkTypedLitAlts sig g p MOne arms def lbs dDef of
                        Just (CheckedTypedLitAlts da uA) ->
                            Just (URConcrete (Is r) (addCtx (scaleCtx MOne ds) da) (TUOCaseLit (Is MOne) uS uA))
                        Nothing -> case checkTypedLitAlts sig g p MMany arms def lbs dDef of
                            Just (CheckedTypedLitAlts da uA) ->
                                Just (URConcrete (Is r) (addCtx (scaleCtx MMany ds) da) (TUOCaseLit (Is MMany) uS uA))
                            Nothing -> Nothing
            Nothing -> Nothing
    ECase q scrut r alts -> case d of
        TyCase _ dS ld _ _ altsOk -> case parseMultAt (lenCtx g) q of
            Just (ParsedMult qm eq) -> case checkTypedUsageRes sig g scrut dS of
                Just rs -> case toConcreteUsage g scrut rs of
                    ConcreteUsage _ ds uS -> case checkTypedAlts sig g alts altsOk of
                        Just rA -> case toConcreteAlts g alts rA of
                            CheckedTypedAlts da uA ->
                                Just (URConcrete (Is r) (addCtx (scaleCtx qm ds) da) (TUOCase (Is qm) eq ld uS uA))
                        Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
    ECaseR q _ scrut _ r alts -> case d of
        TyCaseR _ dS _ _ ld _ _ altsROk -> case parseMultAt (lenCtx g) q of
            Just (ParsedMult qm eq) -> case checkTypedUsageRes sig g scrut dS of
                Just rs -> case toConcreteUsage g scrut rs of
                    ConcreteUsage _ ds uS -> case checkTypedAltsR sig g alts altsROk of
                        Just rA -> case toConcreteAltsR g alts rA of
                            CheckedTypedAltsR da uA ->
                                Just (URConcrete (Is r) (addCtx (scaleCtx qm ds) da) (TUOCaseR (Is qm) eq ld uS uA))
                        Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
    ELet mp a rhs body -> case d of
        TyLet _ _ dE dB _ letIdxOk -> case parseMultAt (lenCtx g) mp of
            Just (ParsedMult pm eq) -> case checkTypedUsageRes sig g rhs dE of
                Just re -> case toConcreteUsage g rhs re of
                    ConcreteUsage _ de uE -> case checkTypedUsageRes sig (ETerm a : g) body dB of
                        Just rb -> case toConcreteUsage (ETerm a : g) body rb of
                            ConcreteUsage (Is r) (d0 : db) uB -> case checkSubUsage d0 (UMult pm) of
                                Just sub ->
                                    let ltv = letIndexToTermVarOk eq letIdxOk
                                     in Just (URConcrete (Is (lowerTy r)) (addCtx db (scaleCtx pm de)) (TUOLet (Is pm) eq uE uB sub ltv))
                                Nothing -> Nothing
                            ConcreteUsage _ [] uB -> case typedUsageLen uB of {}
                        Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
    EFix a body -> case d of
        TyFix _ dE -> case checkTypedUsageRes sig (ETerm a : g) body dE of
            Just re -> case toConcreteUsage (ETerm a : g) body re of
                ConcreteUsage _ (_ : de) uE -> Just (URConcrete (Is a) (scaleCtx MMany de) (TUOFix uE))
                ConcreteUsage _ [] uE -> case typedUsageLen uE of {}
            Nothing -> Nothing
    EPack schema _ payload -> case d of
        TyPack _ _ dP -> case checkTypedUsageRes sig g payload dP of
            Just rp -> case toConcreteUsage g payload rp of
                ConcreteUsage _ dp uP -> Just (URConcrete (Is schema) dp (TUOPack uP))
            Nothing -> Nothing
    EUnpack mp schema p r body -> case d of
        TyUnpack _ _ _ dP dB -> case schema of
            TExists _ k b -> case parseMultAt (lenCtx g) mp of
                Just (ParsedMult q eq) -> case checkTypedUsageRes sig g p dP of
                    Just rp -> case toConcreteUsage g p rp of
                        ConcreteUsage _ dp uP -> case checkTypedUsageRes sig (ETerm b : EType k : g) body dB of
                            Just rb -> case toConcreteUsage (ETerm b : EType k : g) body rb of
                                ConcreteUsage _ (d0 : d1 : db) uB -> case (checkSubUsage d0 (UMult q), checkSubUsage d1 UZero) of
                                    (Just sub0, Just sub1) ->
                                        Just (URConcrete (Is r) (addCtx db (scaleCtx q dp)) (TUOUnpack (Is q) eq uP uB sub0 sub1))
                                    _ -> Nothing
                                ConcreteUsage _ [] uB -> case typedUsageLen uB of {}
                                ConcreteUsage _ [_] uB -> case typedUsageLen uB of SameLenCons _ _ sl -> case sl of {}
                            Nothing -> Nothing
                    Nothing -> Nothing
                Nothing -> Nothing
    EUnpackPack mp schema w payload body -> case d of
        TyUnpackPack _ isR dPack dB -> case schema of
            TExists _ k inner -> case parseMultAt (lenCtx g) mp of
                Just (ParsedMult q eq) -> case checkTypedUsageRes sig g (EPack schema w payload) dPack of
                    Just rp -> case toConcreteUsage g (EPack schema w payload) rp of
                        ConcreteUsage _ dp uP -> case checkTypedUsageRes sig (ETerm inner : EType k : g) body dB of
                            Just rb -> case toConcreteUsage (ETerm inner : EType k : g) body rb of
                                ConcreteUsage _ (d0 : d1 : db) uB -> case (checkSubUsage d0 (UMult q), checkSubUsage d1 UZero) of
                                    (Just sub0, Just sub1) ->
                                        Just (URConcrete isR (addCtx db (scaleCtx q dp)) (TUOUnpackPack (Is q) eq uP uB sub0 sub1))
                                    _ -> Nothing
                                ConcreteUsage _ [] uB -> case typedUsageLen uB of {}
                                ConcreteUsage _ [_] uB -> case typedUsageLen uB of SameLenCons _ _ sl -> case sl of {}
                            Nothing -> Nothing
                    Nothing -> Nothing
                Nothing -> Nothing
    EUnpackCase schema pkg r arms -> case d of
        TyUnpackCase _ _ _ dP ld _ _ altsOk -> case schema of
            TExists _ k _ -> case checkTypedUsageRes sig g pkg dP of
                Just rp -> case toConcreteUsage g pkg rp of
                    ConcreteUsage _ dp uP -> case checkTypedAlts sig (EType k : g) arms altsOk of
                        Just rA -> case toConcreteAlts (EType k : g) arms rA of
                            CheckedTypedAlts (d0 : da) uA -> case checkSubUsage d0 UZero of
                                Just sub0 -> Just (URConcrete (Is r) (addCtx (scaleCtx MMany dp) da) (TUOUnpackCase ld uP uA sub0))
                                Nothing -> Nothing
                            CheckedTypedAlts [] uA -> case typedAltsUsageLen uA of {}
                        Nothing -> Nothing
                Nothing -> Nothing
    EUnpackNested schema pkg r arms -> case d of
        TyUnpackNested _ _ _ dP ld _ _ altsOk -> case schema of
            TExists _ k1 (TExists _ k2 _) -> case checkTypedUsageRes sig g pkg dP of
                Just rp -> case toConcreteUsage g pkg rp of
                    ConcreteUsage _ dp uP -> case checkTypedAlts sig (EType k2 : EType k1 : g) arms altsOk of
                        Just rA -> case toConcreteAlts (EType k2 : EType k1 : g) arms rA of
                            CheckedTypedAlts (d0 : d1 : da) uA -> case (checkSubUsage d0 UZero, checkSubUsage d1 UZero) of
                                (Just sub0, Just sub1) ->
                                    Just (URConcrete (Is r) (addCtx (scaleCtx MMany dp) da) (TUOUnpackNested ld uP uA sub0 sub1))
                                _ -> Nothing
                            CheckedTypedAlts [] uA -> case typedAltsUsageLen uA of {}
                            CheckedTypedAlts [_] uA -> case typedAltsUsageLen uA of SameLenCons _ _ sl -> case sl of {}
                        Nothing -> Nothing
                Nothing -> Nothing
    EPrivateField schema orig cur -> case d of
        TyPrivateField _ _ _ dCur _ -> case schema of
            TExists _ _ b -> case checkTypedUsageRes sig g cur dCur of
                Just rc -> case toConcreteUsage g cur rc of
                    ConcreteUsage _ dCur' uCur -> Just (URConcrete (Is (instTy b (THidden orig))) dCur' (TUOPrivateField uCur))
                Nothing -> Nothing
    EObservedField _ cur _ -> case d of
        TyObservedField obs dCur _ _ -> case checkTypedUsageRes sig g cur dCur of
            Just rc -> case toConcreteUsage g cur rc of
                ConcreteUsage _ dCur' uCur -> Just (URConcrete (typeOfD sig g e d) dCur' (TUOObservedField obs uCur))
            Nothing -> Nothing
    EObservedCase schema orig cur r arms -> case d of
        TyObservedCase (Is dc) (Is ts) _ dOrig dCur _ ld _ _ altsOk -> case schema of
            TExists _ k _ -> case checkTypedUsageRes sig g orig dOrig of
                Just ro -> case toConcreteUsage g orig ro of
                    ConcreteUsage _ dorig uOrig -> case checkTypedUsageRes sig g cur dCur of
                        Just rc -> case toConcreteUsage g cur rc of
                            ConcreteUsage _ dp uCur ->
                                case checkTypedAlts sig (ETerm (tConApp dc ts) : EType k : g) arms altsOk of
                                    Just rA -> case toConcreteAlts (ETerm (tConApp dc ts) : EType k : g) arms rA of
                                        CheckedTypedAlts (d0 : d1 : da) uA -> case checkSubUsage d1 UZero of
                                            Just sub1 ->
                                                Just
                                                    ( URConcrete
                                                        (Is r)
                                                        (addCtx (scaleCtx MMany dp) (addCtx da (scaleUCtx d0 dorig)))
                                                        (TUOObservedCase (Is d0) (Is ts) ld uOrig uCur uA sub1)
                                                    )
                                            Nothing -> Nothing
                                        CheckedTypedAlts [] uA -> case typedAltsUsageLen uA of {}
                                        CheckedTypedAlts [_] uA -> case typedAltsUsageLen uA of SameLenCons _ _ sl -> case sl of {}
                                    Nothing -> Nothing
                        Nothing -> Nothing
                Nothing -> Nothing
    EAbsurd r _ -> case d of
        TyAbsurd c ap _ -> Just (URAbsurd (Is r) (ABAbsurd c ap))
    ESize0 -> Nothing
    ESizeUp _ -> Nothing
    ESizeMax _ _ -> Nothing
    ESizeFin _ -> Nothing
    ESizeInfty -> Nothing
    ESizeOrdLam _ _ -> Nothing
    ESizeSubLam _ _ _ -> Nothing
    ESizeOrdApp _ _ -> Nothing
    ESizeSubApp _ _ -> Nothing
    EDelay _ _ _ _ -> Nothing
    EForce _ _ _ -> Nothing
    ECoerceSize _ _ -> Nothing
    ETy _ -> case d of {}

-- | Check graded usage over a verified 'HasType' derivation in context @g@.
checkTypedUsage ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    HasType sig g e a ->
    Maybe (CheckedTypedUsage sig g e a)
checkTypedUsage sig g e d = case checkTypedUsageRes sig g e d of
    Just ur -> case toConcreteUsage g e ur of
        ConcreteUsage _ delta u -> Just (CheckedTypedUsage delta u)
    Nothing -> Nothing

-- | Check graded usage of a closed verified 'HasType' derivation.
checkTypedUsageClosed ::
    foreach (sig :: Sig) (e :: Expr) ->
    HasType sig [] e a ->
    Maybe (TypedUsageOk sig [] e a [])
checkTypedUsageClosed sig e d = case checkTypedUsage sig [] e d of
    Just (CheckedTypedUsage [] u) -> Just u
    Just (CheckedTypedUsage (_ : _) u) -> case typedUsageLen u of {}
    Nothing -> Nothing
