{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Semantic substitutions of the open relation of Slice 13b-3 (step
13b-3d). This module has the action of a weakening on a list ('wkSL'),
list D (Note [List D]), and the semantic substitutions 'SemSub' with their
weakening and identity (Note [Semantic substitutions]).
-}
module DHCore.Dep.Logical.Open.SemSub (
    wkRArgAt (..),
    wkSL (..),
    wkSLId (..),
    wkSLStep (..),
    wkActE (..),
    wkActTy (..),
    wkActKind (..),
    wkActEntry (..),

    -- * Semantic substitutions
    SemPartO (..),
    SemHitO (..),
    SemSub (..),
    semSubToSubOk,
    semSubShift,
    semSubWk,
    semSubId,
) where

import DHCore.Dep.Context (Insert (..), NoCoer (..))
import DHCore.Dep.Logical.NbE (LogicalTypeHit (..), SubList (..), lenEntries (..), logicalKindWk (..), lthWk (..))
import DHCore.Dep.Logical.Neutral (Ne (..), NeVal (..))
import DHCore.Dep.Logical.Open.Elim (reflect0)
import DHCore.Dep.Logical.Open.Mono (monoRed0, monoRed1)
import DHCore.Dep.Logical.Open.Relation (Red0O, Red1O (..), World (..), extTarget, worldNoTypeVar, worldOk)
import DHCore.Dep.Logical.Skeleton (NoTypeVarCtx (..), skel0 (..))
import DHCore.Dep.Logical.SubAction (actEAt (..), actEntryAt (..), actKindAt (..), actTyAt (..))
import DHCore.Dep.Logical.SubActionWk (actEShiftSL (..), actEntryShift (..), actKindShiftSL (..), actTyShiftSL (..), shiftSL (..))
import DHCore.Dep.Logical.Subst (SubOk (..))
import DHCore.Dep.Logical.SubstId (hitWk (..))
import DHCore.Dep.Logical.SubstIdList (IdFixes (..), idE (..), idK (..), idSL (..))
import DHCore.Dep.Logical.Typing (Level (..), LogicalKind (..), LogicalWfCtx (..))
import DHCore.Dep.Logical.Wk (Wk (..), WkExt (..), wkEAt (..), wkEntryAt (..), wkExtOk, wkKindAt (..), wkOkWk (..), wkTyAt (..))
import DHCore.Dep.Logical.WkInst (skelWkOk)
import DHCore.Dep.Sig
import DHCore.Dep.Subst (Hit (..))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [List D]
~~~~~~~~~~~~~~~~
The replacements of a list live in its target. A weakening @w@ of the
target therefore acts on a list by the weakening of each replacement at
cutoff 'Zero' ('wkSL'). This composes the list with the renaming of the
target, and it is correct for each 'Wk'.

List D commutes an extension of the target with the list action of Slice
13b-4 (Note [Slice 13b-3 design] in "DHCore.Dep.Logical.KripkeProbe", part
5). For a list @sl@ with target @gt@ and an extension @WkExt w gt' gt@:

  wkXAt w c (actXAt (lenEntries gt) c sl x) = actXAt (lenEntries gt') c (wkSL w sl) x

The proof is by induction on the extension. 'ExtId' uses 'wkSLId'.
'ExtStep' uses the induction hypothesis, 'wkSLStep', and then the law for
one entry at the head of the target ('actTyShiftSL' and the other laws of
"DHCore.Dep.Logical.SubActionWk"). Only the commutation law is restricted
to extensions. An extension has no lifted step, so the law needs no
insertion below the head of the target.

'wkSL' is not defined by recursion on 'WkExt'. The compiler does not
reduce a promoted function on a 'WkExt' value in a type, not even on a
known constructor (repros/PromotedGadtFunction.hs).
-}

{- | The action of a weakening on one 'RArg', in the style of 'wkRArgsAt'.
It belongs next to 'wkRArgsAt' in "DHCore.Dep.Logical.Wk" at a later
cleanup.
-}
wkRArgAt :: Wk -> Nat -> RArg -> RArg
wkRArgAt WkId _ k = k
wkRArgAt (WkStep w) c k = shiftRArg c (wkRArgAt w c k)
wkRArgAt (WkLift w) c k = wkRArgAt w (Succ c) k

-- | The action of a weakening of the target on a list. See Note [List D].
wkSL :: Wk -> SubList -> SubList
wkSL _ SLNil = SLNil
wkSL w (SLCons k0 e0 rest) = SLCons (wkRArgAt w Zero k0) (wkEAt w Zero e0) (wkSL w rest)

-- | 'wkSL' at 'WkId' is the identity.
wkSLId :: foreach (sl :: SubList) -> wkSL WkId sl :~: sl
wkSLId SLNil = Refl
wkSLId (SLCons _ _ rest) = case wkSLId rest of Refl -> Refl

-- | 'wkSL' at one more 'WkStep' is one more 'shiftSL'.
wkSLStep :: foreach (w :: Wk) (sl :: SubList) -> wkSL (WkStep w) sl :~: shiftSL (wkSL w sl)
wkSLStep _ SLNil = Refl
wkSLStep w (SLCons _ _ rest) = case wkSLStep w rest of Refl -> Refl

-- | List D for 'Expr'. See Note [List D].
wkActE ::
    forall w gt'.
    foreach (gt :: List Entry) (c :: Nat) (sl :: SubList) (x :: Expr) ->
    WkExt w gt' gt ->
    wkEAt w c (actEAt (lenEntries gt) c sl x) :~: actEAt (lenEntries gt') c (wkSL w sl) x
wkActE _ _ sl _ ExtId = case wkSLId sl of Refl -> Refl
wkActE gt c sl x (ExtStep _ we) = case wkOkWk (wkExtOk we) of
    Is w1 -> case extTarget gt we of
        Is g1 -> case wkActE gt c sl x we of
            Refl -> case wkSLStep w1 sl of
                Refl -> case actEShiftSL c (lenEntries g1) (wkSL w1 sl) x of
                    Refl -> Refl

-- | List D for 'Ty'. See Note [List D].
wkActTy ::
    forall w gt'.
    foreach (gt :: List Entry) (c :: Nat) (sl :: SubList) (x :: Ty) ->
    WkExt w gt' gt ->
    wkTyAt w c (actTyAt (lenEntries gt) c sl x) :~: actTyAt (lenEntries gt') c (wkSL w sl) x
wkActTy _ _ sl _ ExtId = case wkSLId sl of Refl -> Refl
wkActTy gt c sl x (ExtStep _ we) = case wkOkWk (wkExtOk we) of
    Is w1 -> case extTarget gt we of
        Is g1 -> case wkActTy gt c sl x we of
            Refl -> case wkSLStep w1 sl of
                Refl -> case actTyShiftSL c (lenEntries g1) (wkSL w1 sl) x of
                    Refl -> Refl

-- | List D for 'Kind'. See Note [List D].
wkActKind ::
    forall w gt'.
    foreach (gt :: List Entry) (c :: Nat) (sl :: SubList) (x :: Kind) ->
    WkExt w gt' gt ->
    wkKindAt w c (actKindAt (lenEntries gt) c sl x) :~: actKindAt (lenEntries gt') c (wkSL w sl) x
wkActKind _ _ sl _ ExtId = case wkSLId sl of Refl -> Refl
wkActKind gt c sl x (ExtStep _ we) = case wkOkWk (wkExtOk we) of
    Is w1 -> case extTarget gt we of
        Is g1 -> case wkActKind gt c sl x we of
            Refl -> case wkSLStep w1 sl of
                Refl -> case actKindShiftSL c (lenEntries g1) (wkSL w1 sl) x of
                    Refl -> Refl

-- | List D for 'Entry'. See Note [List D].
wkActEntry ::
    forall w gt'.
    foreach (gt :: List Entry) (c :: Nat) (sl :: SubList) (en :: Entry) ->
    WkExt w gt' gt ->
    wkEntryAt w c (actEntryAt (lenEntries gt) c sl en) :~: actEntryAt (lenEntries gt') c (wkSL w sl) en
wkActEntry _ _ sl _ ExtId = case wkSLId sl of Refl -> Refl
wkActEntry gt c sl en (ExtStep _ we) = case wkOkWk (wkExtOk we) of
    Is w1 -> case extTarget gt we of
        Is g1 -> case wkActEntry gt c sl en we of
            Refl -> case wkSLStep w1 sl of
                Refl -> case actEntryShift c (lenEntries g1) (wkSL w1 sl) en of
                    Refl -> Refl

{- Note [Semantic substitutions]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'SemSub' is the open form of 'CloseSub' (part 4 of Note [Slice 13b-3
design] in "DHCore.Dep.Logical.KripkeProbe"). Its target is a context @gt@
in place of @[]@. Each entry has a 'SemHitO': the kernel 'Hit' at @gt@, the
'LogicalTypeHit' at @gt@ and a semantic part ('SemPartO'). So
'semSubToSubOk' is a projection, and the weakening of a 'Hit' and of a
'LogicalTypeHit' is 'hitWk' and 'lthWk'.

The semantic part of a term entry is 'Red1O'. The semantic part of an
'ERet' or 'ETypeR' entry is 'Red0O' at the skeleton of the type, and the
'L0' kinding of the type at @gt@. The closed 'SemHit' has no such kinding.
The open form needs it for the weakening: 'skelWkOk' takes it to show that
a weakening keeps the skeleton. Type, index and coercion entries have no
semantic part.

'semSubWk' weakens along a world, by induction on its 'WkExt'. Each
'ExtStep' is one 'semSubShift', the head insertion of one entry, as in
'wkSub'. 'wkSLStep' and 'wkSLId' give the list 'wkSL'.

'semSubId' is the identity semantic substitution, as in 'idSub'. It takes
'IdFixes' as a hypothesis. The head of each step is the variable at depth
0. Its semantic part is 'R1Ne' for a term entry and 'reflect0' for an
'ERet' or 'ETypeR' entry. 'NoTypeVarCtx' excludes the entries @EType
KType@, 'NoCoer' excludes the coercion entries, and 'NoTypeVarCtx' has no
size entries.
-}

-- | The tail of a 'LogicalWfCtx'.
lwcTail :: LogicalWfCtx sig (en : g) -> LogicalWfCtx sig g
lwcTail (LWCType wf) = wf
lwcTail (LWCTypeIdx _ wf) = wf
lwcTail (LWCTerm _ wf) = wf
lwcTail (LWCTermPrim wf) = wf
lwcTail (LWCRet _ wf) = wf
lwcTail (LWCTypeR _ wf) = wf
lwcTail (LWCCoer _ _ wf) = wf
lwcTail (LWCCoerR _ _ wf) = wf

-- | The tail of a 'NoTypeVarCtx'.
ntvTail :: NoTypeVarCtx (en : g) -> NoTypeVarCtx g
ntvTail (NTVTypeIdx ntv) = ntv
ntvTail (NTVTerm ntv) = ntv
ntvTail (NTVRet ntv) = ntv
ntvTail (NTVTypeR ntv) = ntv
ntvTail (NTVCoer ntv) = ntv
ntvTail (NTVCoerR ntv) = ntv

-- | The tail of a 'NoCoer'.
ncTail :: NoCoer (en : g) -> NoCoer g
ncTail (NCType nc) = nc
ncTail (NCTerm nc) = nc
ncTail (NCRet nc) = nc
ncTail (NCTypeR nc) = nc

-- | The semantic part of a 'SemHitO'. See Note [Semantic substitutions].
type SemPartO :: Sig -> RoleTable -> List Entry -> Expr -> Entry -> Type
data SemPartO sig rt gt e0 en where
    SPType :: SemPartO sig rt gt e0 (EType k)
    SPTerm :: Red1O sig rt a gt e0 -> SemPartO sig rt gt e0 (ETerm a)
    SPRet :: LogicalKind sig gt L0 a KType -> Red0O sig rt (skel0 sig rt a) gt e0 -> SemPartO sig rt gt e0 (ERet a)
    SPTypeR :: LogicalKind sig gt L0 a KType -> Red0O sig rt (skel0 sig rt a) gt e0 -> SemPartO sig rt gt e0 (ETypeR a)
    SPCoer :: SemPartO sig rt gt e0 (ECoer t1 t2)
    SPCoerR :: SemPartO sig rt gt e0 (ECoerR t1 t2)

-- | The semantic replacement of one entry, at the target @gt@. See Note [Semantic substitutions].
type SemHitO :: Sig -> RoleTable -> List Entry -> RArg -> Expr -> Entry -> Type
data SemHitO sig rt gt k0 e0 en where
    SemHitO :: Hit sig gt k0 e0 en -> LogicalTypeHit sig gt e0 en -> SemPartO sig rt gt e0 en -> SemHitO sig rt gt k0 e0 en

-- | A semantic substitution of @g@ by the list @sl@ at the target @gt@. See Note [Semantic substitutions].
type SemSub :: Sig -> RoleTable -> List Entry -> SubList -> List Entry -> Type
data SemSub sig rt gt sl g where
    SSNil :: SemSub sig rt gt SLNil []
    SSCons ::
        SemSub sig rt gt rest g ->
        SemHitO sig rt gt k0 e0 (actEntryAt (lenEntries gt) Zero rest en) ->
        SemSub sig rt gt (SLCons k0 e0 rest) (en : g)

-- | The syntactic typed list of a 'SemSub'.
semSubToSubOk :: SemSub sig rt gt sl g -> SubOk sig gt sl g
semSubToSubOk SSNil = SONil
semSubToSubOk (SSCons ss (SemHitO hit lth _)) = SOCons (semSubToSubOk ss) hit lth

-- | Weaken a 'SemPartO' by one entry at the head of the target.
semPartShift ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (gt :: List Entry) (b :: Entry) (h :: Entry) (e0 :: Expr) ->
    World sig (WkStep WkId) (b : gt) gt ->
    SemPartO sig rt gt e0 h ->
    SemPartO sig rt (b : gt) (shiftE Zero e0) (shiftEntry Zero h)
semPartShift _ _ _ _ _ (EType _) _ _ SPType = SPType
semPartShift sig rt rsig gt _ (ETerm a) e0 wd (SPTerm r1) = SPTerm (monoRed1 sig rt rsig a (WkStep WkId) gt e0 wd r1)
semPartShift sig rt rsig gt _ (ERet a) e0 wd (SPRet kt r0) =
    case skelWkOk sig rt rsig (WkStep WkId) gt a (worldOk wd) (worldNoTypeVar wd) kt of
        Refl -> SPRet (logicalKindWk sig Zero gt a InsZ kt) (monoRed0 sig rt (skel0 sig rt a) (WkStep WkId) gt e0 wd r0)
semPartShift sig rt rsig gt _ (ETypeR a) e0 wd (SPTypeR kt r0) =
    case skelWkOk sig rt rsig (WkStep WkId) gt a (worldOk wd) (worldNoTypeVar wd) kt of
        Refl -> SPTypeR (logicalKindWk sig Zero gt a InsZ kt) (monoRed0 sig rt (skel0 sig rt a) (WkStep WkId) gt e0 wd r0)
semPartShift _ _ _ _ _ (ECoer _ _) _ _ SPCoer = SPCoer
semPartShift _ _ _ _ _ (ECoerR _ _) _ _ SPCoerR = SPCoerR

-- | Weaken a 'SemSub' by one entry at the head of the target. See Note [Semantic substitutions].
semSubShift ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (b :: Entry) ->
    World sig (WkStep WkId) (b : gt) gt ->
    SemSub sig rt gt sl g ->
    SemSub sig rt (b : gt) (shiftSL sl) g
semSubShift _ _ _ _ [] SLNil _ _ SSNil = SSNil
semSubShift sig rt rsig gt (en : g) (SLCons _ e0 rest) b wd (SSCons ss (SemHitO hit lth part)) =
    case actEntryShift Zero (lenEntries gt) rest en of
        Refl ->
            SSCons
                (semSubShift sig rt rsig gt g rest b wd ss)
                (SemHitO (hitWk sig gt b hit lth) (lthWk sig gt e0 lth) (semPartShift sig rt rsig gt b (actEntryAt (lenEntries gt) Zero rest en) e0 wd part))

-- | Weaken a 'SemSub' along a world of its target. See Note [Semantic substitutions].
semSubWk ::
    forall w gt'.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) ->
    World sig w gt' gt ->
    SemSub sig rt gt sl g ->
    SemSub sig rt gt' (wkSL w sl) g
semSubWk _ _ _ _ _ sl (World ExtId _ _ _) ss = case wkSLId sl of Refl -> ss
semSubWk sig rt rsig gt g sl (World (ExtStep b we) wf ntv nc) ss = case wkOkWk (wkExtOk we) of
    Is w1 -> case extTarget gt we of
        Is g1 -> case wkSLStep w1 sl of
            Refl ->
                semSubShift
                    sig
                    rt
                    rsig
                    g1
                    g
                    (wkSL w1 sl)
                    b
                    (World (ExtStep b ExtId) wf ntv nc)
                    (semSubWk sig rt rsig gt g sl (World we (lwcTail wf) (ntvTail ntv) (ncTail nc)) ss)

-- | The neutral variable at depth 0.
neVarZero :: NeVal sig (en : g) (EVar Zero)
neVarZero = NVBase (EVar Zero) (NeVar EHere) NCSRefl

-- | The semantic replacement of the head entry in the identity. See Note [Semantic substitutions].
idSemHit ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (en :: Entry) ->
    LogicalWfCtx sig (en : g) ->
    NoTypeVarCtx (en : g) ->
    NoCoer (en : g) ->
    SemHitO sig rt (en : g) (idK en) (idE en) (shiftEntry Zero en)
idSemHit _ _ _ (EType _) _ (NTVTypeIdx _) _ = SemHitO (HitType (Is (TVar Zero)) (KVarT EHere)) LTHIdx SPType
idSemHit _ _ _ (ETerm _) _ (NTVTerm _) _ = SemHitO (HitTerm (Is (EVar Zero)) (TyVar EHere)) LTHTerm (SPTerm (R1Ne neVarZero))
idSemHit sig rt g (ERet a) (LWCRet kt _) (NTVRet _) _ =
    SemHitO (HitRet (Is (EVar Zero)) (TyVarR EHere)) LTHRet (SPRet (logicalKindWk sig Zero g a InsZ kt) (reflect0 sig rt (skel0 sig rt (shiftTy Zero a)) neVarZero))
idSemHit sig rt g (ETypeR a) (LWCTypeR kt _) (NTVTypeR _) _ =
    SemHitO (HitTypeR (Is (TVar Zero)) (KVarTR EHere) (TyVarTR EHere)) LTHTypeR (SPTypeR (logicalKindWk sig Zero g a InsZ kt) (reflect0 sig rt (skel0 sig rt (shiftTy Zero a)) neVarZero))
idSemHit _ _ _ (ECoer _ _) _ _ nc = case nc of {}
idSemHit _ _ _ (ECoerR _ _) _ _ nc = case nc of {}
idSemHit _ _ _ (ESizeOrd _) _ ntv _ = case ntv of {}
idSemHit _ _ _ (ESizeSub _ _) _ ntv _ = case ntv of {}

-- | The identity semantic substitution of a context. See Note [Semantic substitutions].
semSubIdAt ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (g :: List Entry) ->
    LogicalWfCtx sig g ->
    NoTypeVarCtx g ->
    NoCoer g ->
    IdFixes g ->
    SemSub sig rt g (idSL g) g
semSubIdAt _ _ _ [] _ _ _ IFNil = SSNil
semSubIdAt sig rt rsig (en : g) wf ntv nc (IFCons fx ifs) =
    case actEntryShift Zero (lenEntries g) (idSL g) en of
        Refl -> case fx of
            Refl ->
                SSCons
                    (semSubShift sig rt rsig g g (idSL g) en (World (ExtStep en ExtId) wf ntv nc) (semSubIdAt sig rt rsig g (lwcTail wf) (ntvTail ntv) (ncTail nc) ifs))
                    (idSemHit sig rt g en wf ntv nc)

-- | The identity semantic substitution at the identity world. See Note [Semantic substitutions].
semSubId ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (g :: List Entry) ->
    World sig WkId g g ->
    IdFixes g ->
    SemSub sig rt g (idSL g) g
semSubId sig rt rsig g (World _ wf ntv nc) ifs = semSubIdAt sig rt rsig g wf ntv nc ifs
