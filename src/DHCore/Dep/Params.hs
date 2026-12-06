{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Commutation lemmas for parameter substitution ('substParamsD') across
all syntax categories, and equivalence with iterated single-variable
substitution ('iterSubstTy') on finite syntax ("DHCore.Dep.Indexed").

Each commutation law is proved once on the generic 'Tm4' representation of
"DHCore.Dep.Desc" and transported back to 'Kind', 'Ty', and 'List Ty' through
"DHCore.Dep.Syntax.Desc" and "DHCore.Dep.Syntax.DescLaws".
-}
module DHCore.Dep.Params (
    shiftCohRepl (..),
    shiftUR (..),
    shiftUnreflect (..),
    shiftUnreflects (..),
    substUnreflect (..),
    substUnreflects (..),
    shiftArgTyAt (..),
    substArgTyAt (..),
    shiftArgCoAt (..),
    substArgCoAt (..),
    argCoTyArgs (..),
    shiftTyArgs (..),
    substTyArgs (..),
    shiftShiftArgs (..),
    shiftSubstArgs (..),
    substShiftArgs (..),
    shiftParamsDK (..),
    shiftParamsDTy (..),
    shiftParamsDTys (..),
    substParamsDUK (..),
    substParamsDUTy (..),
    substParamsDUTys (..),
    shiftParamsKindU (..),
    shiftParamsU (..),
    shiftParamsListU (..),
    substParamsKindU (..),
    substParamsU (..),
    substParamsListU (..),
    substParamsInstDK (..),
    InsertList (..),
    insertListShift (..),
    insertArgAt (..),
    substParamsShiftKind (..),
    substParamsShiftTy (..),
    substParamsShiftTys (..),
    substParamsKindComp (..),
    substParamsComp (..),
    substParamsListComp (..),
    lenTys (..),
    AllCanon (..),
    AllCanonArgs (..),
    substParamsEqIterKind (..),
    substParamsEqIterTy (..),
    shiftReplNCoh (..),
    addNatZeroR (..),
    addNatSuccR (..),
) where

import DHCore.Arith
import DHCore.Dep.Desc (
    Arg4 (..),
    Tm4 (..),
    VarSort (..),
    shiftArg4 (..),
    shiftArgs4 (..),
    shiftRepl4 (..),
    shiftTm4 (..),
    shiftTms4 (..),
    substArg4 (..),
    substArgs4 (..),
    substTm4 (..),
    substTms4 (..),
 )
import qualified DHCore.Dep.Indexed as I
import DHCore.Dep.Lemmas
import DHCore.Dep.Reflect (shiftCohEvidence (..), shiftCohRepl (..), shiftReflect (..))
import DHCore.Dep.Sig (Is (..))
import DHCore.Dep.Syntax
import DHCore.Dep.Syntax.Desc (
    SynTag,
    iterSubstArg4 (..),
    iterSubstArgs4 (..),
    iterSubstTm4 (..),
    iterSubstTms4 (..),
    substParamsArg4 (..),
    substParamsArgs4 (..),
    substParamsTm4 (..),
    substParamsTms4 (..),
    substParamsVar4 (..),
    toDescCo (..),
    toDescCoInj,
    toDescCos (..),
    toDescE (..),
    toDescEs (..),
    toDescK (..),
    toDescKInj,
    toDescRArg (..),
    toDescRArgs (..),
    toDescRCo (..),
    toDescRepl (..),
    toDescTy (..),
    toDescTyInj,
    toDescTys (..),
    toDescTysInj,
 )
import DHCore.Dep.Syntax.DescLaws (
    toIterSubstCo,
    toIterSubstE,
    toIterSubstK,
    toIterSubstRCo,
    toIterSubstTy,
    toShiftCo,
    toShiftE,
    toShiftK,
    toShiftRCo,
    toShiftRepl,
    toShiftTy,
    toShiftTys,
    toSubstCo,
    toSubstE,
    toSubstK,
    toSubstParamsDCo,
    toSubstParamsDE,
    toSubstParamsDK,
    toSubstParamsDRCo,
    toSubstParamsDTy,
    toSubstParamsDTys,
    toSubstRCo,
    toSubstTy,
    toSubstTys,
 )
import DHCore.Type (shiftVar (..), thick (..))
import Data.Fin.Dependent (finToNat (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Right unit of 'addNat'.
addNatZeroR :: foreach (d :: Nat) -> addNat d Zero :~: d
addNatZeroR Zero = Refl
addNatZeroR (Succ d) = case addNatZeroR d of
    Refl -> Refl

-- | Right successor law for 'addNat'.
addNatSuccR :: foreach (d :: Nat) (n :: Nat) -> addNat d (Succ n) :~: Succ (addNat d n)
addNatSuccR Zero _ = Refl
addNatSuccR (Succ d) n = case addNatSuccR d n of
    Refl -> Refl

-- | Length of a list of types.
lenTys :: List Ty -> Nat
lenTys [] = Zero
lenTys (_ : ts) = Succ (lenTys ts)

-- | Shifting preserves 'tagsTmTys'.
tagsTmTysShift :: foreach (c :: Nat) (ts :: List Ty) -> tagsTmTys (shiftTys c ts) :~: tagsTmTys ts
tagsTmTysShift _ [] = Refl
tagsTmTysShift c (_ : ts) = case tagsTmTysShift c ts of
    Refl -> Refl

-- | Substitution preserves 'tagsTmTys'.
tagsTmTysSubst :: foreach (c :: Nat) (s :: Repl) (ts :: List Ty) -> tagsTmTys (substTys c s ts) :~: tagsTmTys ts
tagsTmTysSubst _ _ [] = Refl
tagsTmTysSubst c s (_ : ts) = case tagsTmTysSubst c s ts of
    Refl -> Refl

-- | Parameter substitution preserves 'tagsTmTys'.
tagsTmTysSubstParamsD :: foreach (d :: Nat) (ts :: List Arg) (fs :: List Ty) -> tagsTmTys (substParamsListD d ts fs) :~: tagsTmTys fs
tagsTmTysSubstParamsD _ _ [] = Refl
tagsTmTysSubstParamsD d ts (_ : fs) = case tagsTmTysSubstParamsD d ts fs of
    Refl -> Refl

-- | Iterated shifting of a coherent replacement keeps it coherent.
shiftReplNCoh ::
    foreach (n :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    shiftReplN n (cohEvidence k0 e0) :~: cohEvidence (shiftEvidenceN n k0) (shiftEN n e0)
shiftReplNCoh Zero _ _ = Refl
shiftReplNCoh (Succ n) k0 e0 = case shiftReplNCoh n k0 e0 of
    Refl -> shiftCohEvidence Zero (shiftEvidenceN n k0) (shiftEN n e0)

-- | A shift moves into the canonical expression of a type.
shiftUnreflect :: foreach (c :: Nat) (t :: Ty) -> shiftE c (unreflect t) :~: unreflect (shiftTy c t)
shiftUnreflect _ (TVar _) = Refl
shiftUnreflect _ (TArr _ _ _) = Refl
shiftUnreflect _ (TAll _ _ _) = Refl
shiftUnreflect _ (TExists _ _ _) = Refl
shiftUnreflect _ (TPi _ _ _) = Refl
shiftUnreflect _ (TCoArr _ _ _) = Refl
shiftUnreflect _ (TCoArrR _ _ _) = Refl
shiftUnreflect _ (TCon _) = Refl
shiftUnreflect _ TMatchability = Refl
shiftUnreflect _ (TPrim _) = Refl
shiftUnreflect _ (THidden _) = Refl
shiftUnreflect _ (TFam _ _) = Refl
shiftUnreflect _ (TApp _ _) = Refl
shiftUnreflect _ (TCast _ _) = Refl
shiftUnreflect _ (TCo _) = Refl
shiftUnreflect c (TPro _ _ _ fs) = case tagsTmTysShift c fs of
    Refl -> case shiftUnreflects c fs of
        Refl -> Refl
shiftUnreflect _ (TTm _) = Refl

-- | 'shiftUnreflect' on a list of types.
shiftUnreflects :: foreach (c :: Nat) (ts :: List Ty) -> shiftEs c (unreflects ts) :~: unreflects (shiftTys c ts)
shiftUnreflects _ [] = Refl
shiftUnreflects c (t : ts) = case shiftUnreflect c t of
    Refl -> case shiftUnreflects c ts of
        Refl -> Refl

-- | Shifting preserves canonical unreflection.
shiftUR ::
    foreach (c :: Nat) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    unreflect (reflect (shiftE c e0)) :~: shiftE c e0
shiftUR c e0 ur = case shiftReflect c e0 of
    Refl -> case shiftUnreflect c (reflect e0) of
        Refl -> case ur of
            Refl -> Refl

-- | Variable case of 'substUnreflect'.
unreflectVar ::
    foreach (k0 :: RArg) (e0 :: Expr) (m :: Maybe Nat) ->
    unreflect (reflect e0) :~: e0 ->
    substEVar (cohEvidence k0 e0) m :~: unreflect (substVar (cohEvidence k0 e0) m)
unreflectVar _ _ (Just _) _ = Refl
unreflectVar _ _ Nothing ur = case ur of
    Refl -> Refl

-- | A coherent substitution moves into the canonical expression of a type.
substUnreflect ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (t :: Ty) ->
    unreflect (reflect e0) :~: e0 ->
    substE c (cohEvidence k0 e0) (unreflect t) :~: unreflect (substTy c (cohEvidence k0 e0) t)
substUnreflect c k0 e0 (TVar x) ur = unreflectVar k0 e0 (thick c x) ur
substUnreflect _ _ _ (TArr _ _ _) _ = Refl
substUnreflect _ _ _ (TAll _ _ _) _ = Refl
substUnreflect _ _ _ (TExists _ _ _) _ = Refl
substUnreflect _ _ _ (TPi _ _ _) _ = Refl
substUnreflect _ _ _ (TCoArr _ _ _) _ = Refl
substUnreflect _ _ _ (TCoArrR _ _ _) _ = Refl
substUnreflect _ _ _ (TCon _) _ = Refl
substUnreflect _ _ _ TMatchability _ = Refl
substUnreflect _ _ _ (TPrim _) _ = Refl
substUnreflect _ _ _ (THidden _) _ = Refl
substUnreflect _ _ _ (TFam _ _) _ = Refl
substUnreflect _ _ _ (TApp _ _) _ = Refl
substUnreflect _ _ _ (TCast _ _) _ = Refl
substUnreflect _ _ _ (TCo _) _ = Refl
substUnreflect c k0 e0 (TPro _ _ _ fs) ur = case tagsTmTysSubst c (cohEvidence k0 e0) fs of
    Refl -> case substUnreflects c k0 e0 fs ur of
        Refl -> Refl
substUnreflect _ _ _ (TTm _) _ = Refl

-- | 'substUnreflect' on a list of types.
substUnreflects ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (ts :: List Ty) ->
    unreflect (reflect e0) :~: e0 ->
    substEs c (cohEvidence k0 e0) (unreflects ts) :~: unreflects (substTys c (cohEvidence k0 e0) ts)
substUnreflects _ _ _ [] _ = Refl
substUnreflects c k0 e0 (t : ts) ur = case substUnreflect c k0 e0 t ur of
    Refl -> case substUnreflects c k0 e0 ts ur of
        Refl -> Refl

-- | A shift moves into the type of an entry.
shiftArgTyAt :: foreach (c :: Nat) (ts :: List Arg) (x :: Nat) -> shiftTy c (argTy (argAt ts x)) :~: argTy (argAt (shiftArgs c ts) x)
shiftArgTyAt _ [] _ = Refl
shiftArgTyAt _ (ArgTy _ : _) Zero = Refl
shiftArgTyAt _ (ArgCo _ : _) Zero = Refl
shiftArgTyAt c (_ : ts) (Succ x) = shiftArgTyAt c ts x

-- | A shift moves into the coercion of an entry.
shiftArgCoAt :: foreach (c :: Nat) (ts :: List Arg) (x :: Nat) -> shiftCo c (argCo (argAt ts x)) :~: argCo (argAt (shiftArgs c ts) x)
shiftArgCoAt _ [] _ = Refl
shiftArgCoAt _ (ArgTy _ : _) Zero = Refl
shiftArgCoAt _ (ArgCo _ : _) Zero = Refl
shiftArgCoAt c (_ : ts) (Succ x) = shiftArgCoAt c ts x

-- | A substitution moves into the type of an entry.
substArgTyAt :: foreach (c :: Nat) (s :: Repl) (ts :: List Arg) (x :: Nat) -> substTy c s (argTy (argAt ts x)) :~: argTy (argAt (substArgs c s ts) x)
substArgTyAt _ _ [] _ = Refl
substArgTyAt _ _ (ArgTy _ : _) Zero = Refl
substArgTyAt _ _ (ArgCo _ : _) Zero = Refl
substArgTyAt c s (_ : ts) (Succ x) = substArgTyAt c s ts x

-- | A substitution moves into the coercion of an entry.
substArgCoAt :: foreach (c :: Nat) (s :: Repl) (ts :: List Arg) (x :: Nat) -> substCo c s (argCo (argAt ts x)) :~: argCo (argAt (substArgs c s ts) x)
substArgCoAt _ _ [] _ = Refl
substArgCoAt _ _ (ArgTy _ : _) Zero = Refl
substArgCoAt _ _ (ArgCo _ : _) Zero = Refl
substArgCoAt c s (_ : ts) (Succ x) = substArgCoAt c s ts x

-- | A shift moves into the entry at a position.
shiftArgAt :: foreach (c :: Nat) (ts :: List Arg) (x :: Nat) -> argAt (shiftArgs c ts) x :~: shiftArg c (argAt ts x)
shiftArgAt _ [] _ = Refl
shiftArgAt _ (_ : _) Zero = Refl
shiftArgAt c (_ : ts) (Succ x) = shiftArgAt c ts x

-- | The type of a shifted entry.
argTyShift :: foreach (c :: Nat) (a :: Arg) -> argTy (shiftArg c a) :~: shiftTy c (argTy a)
argTyShift _ (ArgTy _) = Refl
argTyShift _ (ArgCo _) = Refl

-- | The coercion of a shifted entry.
argCoShift :: foreach (c :: Nat) (a :: Arg) -> argCo (shiftArg c a) :~: shiftCo c (argCo a)
argCoShift _ (ArgTy _) = Refl
argCoShift _ (ArgCo _) = Refl

-- | Shifting keeps a type entry at position @x@ a type entry.
typeEntryShift :: foreach (ts :: List Arg) (x :: Nat) -> argCo (argAt ts x) :~: (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) -> argCo (argAt (shiftArgs Zero ts) x) :~: (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))
typeEntryShift ts x te = case shiftArgCoAt Zero ts x of
    Refl -> case te of
        Refl -> Refl

-- | An environment of type entries has no coercion entry.
argCoTyArgs :: foreach (ts :: List Ty) (x :: Nat) -> argCo (argAt (tyArgs ts) x) :~: (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))
argCoTyArgs [] _ = Refl
argCoTyArgs (_ : _) Zero = Refl
argCoTyArgs (_ : ts) (Succ x) = argCoTyArgs ts x

-- | 'tyArgs' commutes with shifting.
shiftTyArgs :: foreach (c :: Nat) (ts :: List Ty) -> shiftArgs c (tyArgs ts) :~: tyArgs (shiftTys c ts)
shiftTyArgs _ [] = Refl
shiftTyArgs c (_ : ts) = case shiftTyArgs c ts of
    Refl -> Refl

-- | 'tyArgs' commutes with substitution.
substTyArgs :: foreach (c :: Nat) (s :: Repl) (ts :: List Ty) -> substArgs c s (tyArgs ts) :~: tyArgs (substTys c s ts)
substTyArgs _ _ [] = Refl
substTyArgs c s (_ : ts) = case substTyArgs c s ts of
    Refl -> Refl

-- | 'shiftShiftTy' on an entry.
shiftShiftArg :: forall (i :: Nat) (c :: Nat). LE i c -> foreach (a :: Arg) -> shiftArg (Succ c) (shiftArg i a) :~: shiftArg i (shiftArg c a)
shiftShiftArg le (ArgTy t) = case shiftShiftTy le t of
    Refl -> Refl
shiftShiftArg le (ArgCo co) = case shiftShiftCo le co of
    Refl -> Refl

-- | 'shiftShiftArg' on each entry of a list.
shiftShiftArgs :: forall (i :: Nat) (c :: Nat). LE i c -> foreach (ts :: List Arg) -> shiftArgs (Succ c) (shiftArgs i ts) :~: shiftArgs i (shiftArgs c ts)
shiftShiftArgs _ [] = Refl
shiftShiftArgs le (a : as) = case shiftShiftArg le a of
    Refl -> case shiftShiftArgs le as of
        Refl -> Refl

-- | 'shiftSubstTy' on an entry.
shiftSubstArg :: foreach (i :: Nat) (c :: Nat) -> LE i c -> foreach (s :: Repl) (a :: Arg) -> substArg (Succ c) (shiftRepl i s) (shiftArg i a) :~: shiftArg i (substArg c s a)
shiftSubstArg i c le s (ArgTy t) = case shiftSubstTy i c le s t of
    Refl -> Refl
shiftSubstArg i c le s (ArgCo co) = case shiftSubstCo i c le s co of
    Refl -> Refl

-- | 'shiftSubstArg' on each entry of a list.
shiftSubstArgs :: foreach (i :: Nat) (c :: Nat) -> LE i c -> foreach (s :: Repl) (ts :: List Arg) -> substArgs (Succ c) (shiftRepl i s) (shiftArgs i ts) :~: shiftArgs i (substArgs c s ts)
shiftSubstArgs _ _ _ _ [] = Refl
shiftSubstArgs i c le s (a : as) = case shiftSubstArg i c le s a of
    Refl -> case shiftSubstArgs i c le s as of
        Refl -> Refl

-- | 'substShiftTy' on an entry.
substShiftArg :: foreach (c :: Nat) (s :: Repl) (a :: Arg) -> substArg c s (shiftArg c a) :~: a
substShiftArg c s (ArgTy t) = case substShiftTy c s t of
    Refl -> Refl
substShiftArg c s (ArgCo co) = case substShiftCo c s co of
    Refl -> Refl

-- | 'substShiftArg' on each entry of a list.
substShiftArgs :: foreach (c :: Nat) (s :: Repl) (ts :: List Arg) -> substArgs c s (shiftArgs c ts) :~: ts
substShiftArgs _ _ [] = Refl
substShiftArgs c s (a : as) = case substShiftArg c s a of
    Refl -> case substShiftArgs c s as of
        Refl -> Refl

-- | A shift above @d@ moves into 'coVarBelow'.
shiftCoVarBelow :: foreach (d :: Nat) (c :: Nat) (ts :: List Arg) (x :: Nat) -> shiftCo (addNat d c) (coVarBelow d ts x) :~: coVarBelow d (shiftArgs (addNat d c) ts) x
shiftCoVarBelow d c ts x = shiftCoVarBelowStep d c ts x (ltNat x d) Refl

shiftCoVarBelowStep ::
    foreach (d :: Nat) (c :: Nat) (ts :: List Arg) (x :: Nat) (b :: Bool) ->
    ltNat x d :~: b ->
    shiftCo (addNat d c) (coVarBelowFlag b ts x) :~: coVarBelowFlag b (shiftArgs (addNat d c) ts) x
shiftCoVarBelowStep d c _ x True eq = case ltNatToLT x d eq of
    lt -> case shiftVarLt (addNat d c) x (ltLeTrans lt (leAddNat d c)) of
        Refl -> Refl
shiftCoVarBelowStep d c ts x False _ = case shiftArgCoAt (addNat d c) ts x of
    Refl -> Refl

-- | A shift above @d@ moves into 'rcoVarBelow'.
shiftRCoVarBelow :: foreach (d :: Nat) (c :: Nat) (ts :: List Arg) (x :: Nat) -> shiftRCo (addNat d c) (rcoVarBelow d ts x) :~: rcoVarBelow d (shiftArgs (addNat d c) ts) x
shiftRCoVarBelow d c ts x = shiftRCoVarBelowStep d c ts x (ltNat x d) Refl

shiftRCoVarBelowStep ::
    foreach (d :: Nat) (c :: Nat) (ts :: List Arg) (x :: Nat) (b :: Bool) ->
    ltNat x d :~: b ->
    shiftRCo (addNat d c) (rcoVarBelowFlag b ts x) :~: rcoVarBelowFlag b (shiftArgs (addNat d c) ts) x
shiftRCoVarBelowStep d c _ x True eq = case ltNatToLT x d eq of
    lt -> case shiftVarLt (addNat d c) x (ltLeTrans lt (leAddNat d c)) of
        Refl -> Refl
shiftRCoVarBelowStep d c ts x False _ = case shiftArgCoAt (addNat d c) ts x of
    Refl -> Refl

-- | Extract 'LTNat' from @ltNat x d :~: True@.
ltNatToLT :: foreach (x :: Nat) (d :: Nat) -> ltNat x d :~: True -> LTNat x d
ltNatToLT _ Zero eq = case eq of {}
ltNatToLT Zero (Succ _) Refl = ltZeroSucc
ltNatToLT (Succ x) (Succ d) eq = LESucc (ltNatToLT x d eq)

-- | @d <= addNat d c@.
leAddNat :: foreach (d :: Nat) (c :: Nat) -> LE d (addNat d c)
leAddNat Zero _ = LEZero
leAddNat (Succ d) c = LESucc (leAddNat d c)

-- | A substitution above @d@ moves into 'coVarBelow'.
substCoVarBelow :: foreach (d :: Nat) (c :: Nat) (s :: Repl) (ts :: List Arg) (x :: Nat) -> substCo (addNat d c) s (coVarBelow d ts x) :~: coVarBelow d (substArgs (addNat d c) s ts) x
substCoVarBelow d c s ts x = substCoVarBelowStep d c s ts x (ltNat x d) Refl

substCoVarBelowStep ::
    foreach (d :: Nat) (c :: Nat) (s :: Repl) (ts :: List Arg) (x :: Nat) (b :: Bool) ->
    ltNat x d :~: b ->
    substCo (addNat d c) s (coVarBelowFlag b ts x) :~: coVarBelowFlag b (substArgs (addNat d c) s ts) x
substCoVarBelowStep d c _ _ x True eq = case ltNatToLT x d eq of
    lt -> case thickLt (addNat d c) x (ltLeTrans lt (leAddNat d c)) of
        Refl -> Refl
substCoVarBelowStep d c s ts x False _ = case substArgCoAt (addNat d c) s ts x of
    Refl -> Refl

{- | Substituting closed reflexive junk at @d@ moves 'coVarBelow' from @Succ d@
to @d@, if the entry at @d@ is a type entry.
-}
substCoVarBelowDec ::
    foreach (d :: Nat) (e0 :: Expr) (ts :: List Arg) (x :: Nat) ->
    argCo (argAt ts d) :~: (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) ->
    substCo d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) (coVarBelow (Succ d) ts x) :~: coVarBelow d (substArgs d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts) x
substCoVarBelowDec d e0 ts x te = substCoVarBelowDecStep d e0 ts x (ltNat x d) (ltNat x (Succ d)) Refl Refl te

substCoVarBelowDecStep ::
    foreach (d :: Nat) (e0 :: Expr) (ts :: List Arg) (x :: Nat) (b1 :: Bool) (b2 :: Bool) ->
    ltNat x d :~: b1 ->
    ltNat x (Succ d) :~: b2 ->
    argCo (argAt ts d) :~: (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) ->
    substCo d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) (coVarBelowFlag b2 ts x)
        :~: coVarBelowFlag b1 (substArgs d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts) x
substCoVarBelowDecStep d _ _ x True True eq1 _ _ = case ltNatToLT x d eq1 of
    lt -> case thickLt d x lt of
        Refl -> Refl
substCoVarBelowDecStep d e0 ts x False True eq1 eq2 te = case ltNatEq d x eq1 eq2 of
    Refl -> case thickEq x of
        Refl -> case substArgCoAt d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts x of
            Refl -> case te of
                Refl -> Refl
substCoVarBelowDecStep d e0 ts x False False _ _ _ = case substArgCoAt d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts x of
    Refl -> Refl
substCoVarBelowDecStep d _ _ x True False eq1 eq2 _ = case ltNatTrue x (Succ d) (ltSuccR (ltNatToLT x d eq1)) of
    eqT -> case eqT of
        Refl -> case eq2 of {}

-- | A substitution above @d@ moves into 'rcoVarBelow'.
substRCoVarBelow :: foreach (d :: Nat) (c :: Nat) (s :: Repl) (ts :: List Arg) (x :: Nat) -> substRCo (addNat d c) s (rcoVarBelow d ts x) :~: rcoVarBelow d (substArgs (addNat d c) s ts) x
substRCoVarBelow d c s ts x = substRCoVarBelowStep d c s ts x (ltNat x d) Refl

substRCoVarBelowStep ::
    foreach (d :: Nat) (c :: Nat) (s :: Repl) (ts :: List Arg) (x :: Nat) (b :: Bool) ->
    ltNat x d :~: b ->
    substRCo (addNat d c) s (rcoVarBelowFlag b ts x) :~: rcoVarBelowFlag b (substArgs (addNat d c) s ts) x
substRCoVarBelowStep d c _ _ x True eq = case ltNatToLT x d eq of
    lt -> case thickLt (addNat d c) x (ltLeTrans lt (leAddNat d c)) of
        Refl -> Refl
substRCoVarBelowStep d c s ts x False _ = case substArgCoAt (addNat d c) s ts x of
    Refl -> Refl

{- | Substituting closed reflexive junk at @d@ moves 'rcoVarBelow' from @Succ d@
to @d@, if the entry at @d@ is a type entry.
-}
substRCoVarBelowDec ::
    foreach (d :: Nat) (e0 :: Expr) (ts :: List Arg) (x :: Nat) ->
    argCo (argAt ts d) :~: (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) ->
    substRCo d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) (rcoVarBelow (Succ d) ts x) :~: rcoVarBelow d (substArgs d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts) x
substRCoVarBelowDec d e0 ts x te = substRCoVarBelowDecStep d e0 ts x (ltNat x d) (ltNat x (Succ d)) Refl Refl te

substRCoVarBelowDecStep ::
    foreach (d :: Nat) (e0 :: Expr) (ts :: List Arg) (x :: Nat) (b1 :: Bool) (b2 :: Bool) ->
    ltNat x d :~: b1 ->
    ltNat x (Succ d) :~: b2 ->
    argCo (argAt ts d) :~: (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) ->
    substRCo d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) (rcoVarBelowFlag b2 ts x)
        :~: rcoVarBelowFlag b1 (substArgs d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts) x
substRCoVarBelowDecStep d _ _ x True True eq1 _ _ = case ltNatToLT x d eq1 of
    lt -> case thickLt d x lt of
        Refl -> Refl
substRCoVarBelowDecStep d e0 ts x False True eq1 eq2 te = case ltNatEq d x eq1 eq2 of
    Refl -> case thickEq x of
        Refl -> case substArgCoAt d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts x of
            Refl -> case te of
                Refl -> Refl
substRCoVarBelowDecStep d e0 ts x False False _ _ _ = case substArgCoAt d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts x of
    Refl -> Refl
substRCoVarBelowDecStep d _ _ x True False eq1 eq2 _ = case ltNatTrue x (Succ d) (ltSuccR (ltNatToLT x d eq1)) of
    eqT -> case eqT of
        Refl -> case eq2 of {}

-- | @x < d@ implies @ltNat x d = True@.
ltNatTrue :: foreach (x :: Nat) (d :: Nat) -> LTNat x d -> ltNat x d :~: True
ltNatTrue _ Zero lt = case lt of {}
ltNatTrue Zero (Succ _) _ = Refl
ltNatTrue (Succ x) (Succ d) lt = ltNatTrue x d (invLTSucc lt)

-- | @not (x < d)@ and @x < Succ d@ imply @x = d@.
ltNatEq :: foreach (d :: Nat) (x :: Nat) -> ltNat x d :~: False -> ltNat x (Succ d) :~: True -> x :~: d
ltNatEq Zero Zero _ _ = Refl
ltNatEq Zero (Succ _) _ eq2 = case eq2 of {}
ltNatEq (Succ _) Zero eq1 _ = case eq1 of {}
ltNatEq (Succ d) (Succ x) eq1 eq2 = case ltNatEq d x eq1 eq2 of
    Refl -> Refl

-- | Shifting an index above @d@ into an inserted environment does not affect 'coVarBelow'.
coVarBelowShift ::
    foreach (d :: Nat) (c :: Nat) (ts :: List Arg) (ts' :: List Arg) (x :: Nat) ->
    InsertList (addNat d c) u ts ts' ->
    coVarBelow d ts' (shiftVar (addNat d c) x) :~: coVarBelow d ts x
coVarBelowShift d c ts ts' x ins = coVarBelowShiftStep d c ts ts' x ins (ltNat x d) Refl

coVarBelowShiftStep ::
    foreach (d :: Nat) (c :: Nat) (ts :: List Arg) (ts' :: List Arg) (x :: Nat) ->
    InsertList (addNat d c) u ts ts' ->
    foreach (b :: Bool) ->
    ltNat x d :~: b ->
    coVarBelowFlag (ltNat (shiftVar (addNat d c) x) d) ts' (shiftVar (addNat d c) x) :~: coVarBelowFlag b ts x
coVarBelowShiftStep d c _ _ x _ True eq = case ltNatToLT x d eq of
    lt -> case shiftVarLt (addNat d c) x (ltLeTrans lt (leAddNat d c)) of
        Refl -> case eq of
            Refl -> Refl
coVarBelowShiftStep d c ts ts' x ins False eq = case dich (addNat d c) x of
    DichGt lt -> case shiftVarLt (addNat d c) x lt of
        Refl -> case eq of
            Refl -> case insertArgAt (addNat d c) ts ts' x ins of
                Refl -> Refl
    DichLe ge -> case shiftVarGe (addNat d c) x ge of
        Refl -> case ltNatGeFalse (Succ x) d (leSuccR (leTrans (leAddNat d c) ge)) of
            Refl -> case insertArgAt (addNat d c) ts ts' x ins of
                Refl -> Refl

-- | Shifting an index above @d@ into an inserted environment does not affect 'rcoVarBelow'.
rcoVarBelowShift ::
    foreach (d :: Nat) (c :: Nat) (ts :: List Arg) (ts' :: List Arg) (x :: Nat) ->
    InsertList (addNat d c) u ts ts' ->
    rcoVarBelow d ts' (shiftVar (addNat d c) x) :~: rcoVarBelow d ts x
rcoVarBelowShift d c ts ts' x ins = rcoVarBelowShiftStep d c ts ts' x ins (ltNat x d) Refl

rcoVarBelowShiftStep ::
    foreach (d :: Nat) (c :: Nat) (ts :: List Arg) (ts' :: List Arg) (x :: Nat) ->
    InsertList (addNat d c) u ts ts' ->
    foreach (b :: Bool) ->
    ltNat x d :~: b ->
    rcoVarBelowFlag (ltNat (shiftVar (addNat d c) x) d) ts' (shiftVar (addNat d c) x) :~: rcoVarBelowFlag b ts x
rcoVarBelowShiftStep d c _ _ x _ True eq = case ltNatToLT x d eq of
    lt -> case shiftVarLt (addNat d c) x (ltLeTrans lt (leAddNat d c)) of
        Refl -> case eq of
            Refl -> Refl
rcoVarBelowShiftStep d c ts ts' x ins False eq = case dich (addNat d c) x of
    DichGt lt -> case shiftVarLt (addNat d c) x lt of
        Refl -> case eq of
            Refl -> case insertArgAt (addNat d c) ts ts' x ins of
                Refl -> Refl
    DichLe ge -> case shiftVarGe (addNat d c) x ge of
        Refl -> case ltNatGeFalse (Succ x) d (leSuccR (leTrans (leAddNat d c) ge)) of
            Refl -> case insertArgAt (addNat d c) ts ts' x ins of
                Refl -> Refl

-- | @d <= x@ implies @ltNat x d = False@.
ltNatGeFalse :: foreach (x :: Nat) (d :: Nat) -> LE d x -> ltNat x d :~: False
ltNatGeFalse _ Zero _ = Refl
ltNatGeFalse Zero (Succ _) le = case le of {}
ltNatGeFalse (Succ x) (Succ d) (LESucc le) = ltNatGeFalse x d le

-- | Shifting at @c <= d@ commutes with 'coVarBelow' while incrementing @d@.
shiftCoVarBelowLe ::
    foreach (c :: Nat) (d :: Nat) ->
    LE c d ->
    foreach (ts :: List Arg) (ts' :: List Arg) (x :: Nat) ->
    ShiftIns c ts ts' ->
    shiftCo c (coVarBelow d ts x) :~: coVarBelow (Succ d) ts' (shiftVar c x)
shiftCoVarBelowLe c d le ts ts' x si = shiftCoVarBelowLeStep c d le ts ts' x si (ltNat x d) Refl

shiftCoVarBelowLeStep ::
    foreach (c :: Nat) (d :: Nat) ->
    LE c d ->
    foreach (ts :: List Arg) (ts' :: List Arg) (x :: Nat) ->
    ShiftIns c ts ts' ->
    foreach (b :: Bool) ->
    ltNat x d :~: b ->
    shiftCo c (coVarBelowFlag b ts x) :~: coVarBelowFlag (ltNat (shiftVar c x) (Succ d)) ts' (shiftVar c x)
shiftCoVarBelowLeStep c d le _ _ x _ True eq = case ltNatToLT x d eq of
    lt -> case ltNatTrue (shiftVar c x) (Succ d) (shiftVarLtBound c d le x lt) of
        Refl -> Refl
shiftCoVarBelowLeStep c d le ts ts' x si False eq = case dich c x of
    DichGt lt -> case ltNatTrue x d (ltLeTrans lt le) of
        eqT -> case eqT of
            Refl -> case eq of {}
    DichLe ge -> case shiftVarGe c x ge of
        Refl -> case eq of
            Refl -> case shiftInsArgAt c ts ts' x si of
                Refl -> case argCoShift c (argAt ts x) of
                    Refl -> Refl

-- | Shifting at @c <= d@ commutes with 'rcoVarBelow' while incrementing @d@.
shiftRCoVarBelowLe ::
    foreach (c :: Nat) (d :: Nat) ->
    LE c d ->
    foreach (ts :: List Arg) (ts' :: List Arg) (x :: Nat) ->
    ShiftIns c ts ts' ->
    shiftRCo c (rcoVarBelow d ts x) :~: rcoVarBelow (Succ d) ts' (shiftVar c x)
shiftRCoVarBelowLe c d le ts ts' x si = shiftRCoVarBelowLeStep c d le ts ts' x si (ltNat x d) Refl

shiftRCoVarBelowLeStep ::
    foreach (c :: Nat) (d :: Nat) ->
    LE c d ->
    foreach (ts :: List Arg) (ts' :: List Arg) (x :: Nat) ->
    ShiftIns c ts ts' ->
    foreach (b :: Bool) ->
    ltNat x d :~: b ->
    shiftRCo c (rcoVarBelowFlag b ts x) :~: rcoVarBelowFlag (ltNat (shiftVar c x) (Succ d)) ts' (shiftVar c x)
shiftRCoVarBelowLeStep c d le _ _ x _ True eq = case ltNatToLT x d eq of
    lt -> case ltNatTrue (shiftVar c x) (Succ d) (shiftVarLtBound c d le x lt) of
        Refl -> Refl
shiftRCoVarBelowLeStep c d le ts ts' x si False eq = case dich c x of
    DichGt lt -> case ltNatTrue x d (ltLeTrans lt le) of
        eqT -> case eqT of
            Refl -> case eq of {}
    DichLe ge -> case shiftVarGe c x ge of
        Refl -> case eq of
            Refl -> case shiftInsArgAt c ts ts' x si of
                Refl -> case argCoShift c (argAt ts x) of
                    Refl -> Refl

shiftVarLtBound :: foreach (c :: Nat) (d :: Nat) -> LE c d -> foreach (x :: Nat) -> LTNat x d -> LTNat (shiftVar c x) (Succ d)
shiftVarLtBound c _ _ x lt = case dich c x of
    DichGt ltc -> case shiftVarLt c x ltc of
        Refl -> ltSuccR lt
    DichLe ge -> case shiftVarGe c x ge of
        Refl -> LESucc lt

-- | 'substParamsCoD' moves into 'coVarBelow'.
coVarBelowIdem :: foreach (d :: Nat) (ts :: List Arg) (us :: List Arg) (x :: Nat) -> substParamsCoD d ts (coVarBelow d us x) :~: coVarBelow d (substParamsArgsD d ts us) x
coVarBelowIdem d ts us x = coVarBelowIdemStep d ts us x (ltNat x d) Refl

coVarBelowIdemStep ::
    foreach (d :: Nat) (ts :: List Arg) (us :: List Arg) (x :: Nat) (b :: Bool) ->
    ltNat x d :~: b ->
    substParamsCoD d ts (coVarBelowFlag b us x) :~: coVarBelowFlag b (substParamsArgsD d ts us) x
coVarBelowIdemStep _ _ _ _ True eq = case eq of
    Refl -> Refl
coVarBelowIdemStep d ts us x False _ = case substParamsArgCoAt d ts us x of
    Refl -> Refl

-- | 'substParamsRCoD' moves into 'rcoVarBelow'.
rcoVarBelowIdem :: foreach (d :: Nat) (ts :: List Arg) (us :: List Arg) (x :: Nat) -> substParamsRCoD d ts (rcoVarBelow d us x) :~: rcoVarBelow d (substParamsArgsD d ts us) x
rcoVarBelowIdem d ts us x = rcoVarBelowIdemStep d ts us x (ltNat x d) Refl

rcoVarBelowIdemStep ::
    foreach (d :: Nat) (ts :: List Arg) (us :: List Arg) (x :: Nat) (b :: Bool) ->
    ltNat x d :~: b ->
    substParamsRCoD d ts (rcoVarBelowFlag b us x) :~: rcoVarBelowFlag b (substParamsArgsD d ts us) x
rcoVarBelowIdemStep _ _ _ _ True eq = case eq of
    Refl -> Refl
rcoVarBelowIdemStep d ts us x False _ = case substParamsArgCoAt d ts us x of
    Refl -> Refl

-- | Insertion of one entry @u@ at position @c@ in a parameter environment.
type InsertList :: Nat -> Arg -> List Arg -> List Arg -> Type
data InsertList c u ts ts' where
    InsLZ :: InsertList Zero u ts (u : ts)
    InsLS :: InsertList c u ts ts' -> InsertList (Succ c) u (t : ts) (t : ts')

-- | Shifting preserves 'InsertList'.
insertListShift ::
    foreach (c :: Nat) (u :: Arg) (ts :: List Arg) (ts' :: List Arg) ->
    InsertList c u ts ts' ->
    InsertList c (shiftArg Zero u) (shiftArgs Zero ts) (shiftArgs Zero ts')
insertListShift Zero _ _ _ InsLZ = InsLZ
insertListShift (Succ c) u (_ : ts) (_ : ts') (InsLS ins) = InsLS (insertListShift c u ts ts' ins)

-- | Looking up a shifted index in an inserted environment returns the original entry.
insertArgAt ::
    foreach (c :: Nat) (ts :: List Arg) (ts' :: List Arg) (x :: Nat) ->
    InsertList c u ts ts' ->
    argAt ts' (shiftVar c x) :~: argAt ts x
insertArgAt Zero _ _ _ InsLZ = Refl
insertArgAt (Succ _) (_ : _) (_ : _) Zero (InsLS _) = Refl
insertArgAt (Succ c) (_ : ts) (_ : ts') (Succ x) (InsLS ins) = insertArgAt c ts ts' x ins

-- | Extension of a parameter environment by shifting at @c@ and inserting @TVar c@.
type ShiftIns :: Nat -> List Arg -> List Arg -> Type
data ShiftIns c ts ts' where
    SIZ :: ShiftIns Zero ts (ArgTy (TVar Zero) : shiftArgs Zero ts)
    SIS ::
        Is ts ->
        Is ts' ->
        ShiftIns c ts ts' ->
        ShiftIns (Succ c) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts')

-- | Lookup law for 'ShiftIns'.
shiftInsArgAt ::
    foreach (c :: Nat) (ts :: List Arg) (ts' :: List Arg) (x :: Nat) ->
    ShiftIns c ts ts' ->
    argAt ts' (shiftVar c x) :~: shiftArg c (argAt ts x)
shiftInsArgAt Zero ts _ x SIZ = shiftArgAt Zero ts x
shiftInsArgAt (Succ _) _ _ Zero (SIS _ _ _) = Refl
shiftInsArgAt (Succ c) _ _ (Succ x) (SIS (Is ts) (Is ts') si) =
    case shiftArgAt Zero ts' (shiftVar c x) of
        Refl -> case shiftInsArgAt c ts ts' x si of
            Refl -> case shiftArgAt Zero ts x of
                Refl -> case shiftShiftArg (LEZero :: LE Zero c) (argAt ts x) of
                    Refl -> Refl

-- | 'substParamsD' moves into the type of an entry.
substParamsArgTyAt ::
    foreach (d :: Nat) (ts :: List Arg) (us :: List Arg) (x :: Nat) ->
    substParamsD d ts (argTy (argAt us x)) :~: argTy (argAt (substParamsArgsD d ts us) x)
substParamsArgTyAt _ _ [] _ = Refl
substParamsArgTyAt _ _ (ArgTy _ : _) Zero = Refl
substParamsArgTyAt _ _ (ArgCo _ : _) Zero = Refl
substParamsArgTyAt d ts (_ : us) (Succ x) = substParamsArgTyAt d ts us x

-- | 'substParamsCoD' moves into the coercion of an entry.
substParamsArgCoAt ::
    foreach (d :: Nat) (ts :: List Arg) (us :: List Arg) (x :: Nat) ->
    substParamsCoD d ts (argCo (argAt us x)) :~: argCo (argAt (substParamsArgsD d ts us) x)
substParamsArgCoAt _ _ [] _ = Refl
substParamsArgCoAt _ _ (ArgTy _ : _) Zero = Refl
substParamsArgCoAt _ _ (ArgCo _ : _) Zero = Refl
substParamsArgCoAt d ts (_ : us) (Succ x) = substParamsArgCoAt d ts us x

-- | 'substParamsED' commutes with 'unreflect'.
substParamsUnreflectD ::
    foreach (d :: Nat) (ts :: List Arg) (u :: Ty) ->
    substParamsED d ts (unreflect u) :~: unreflect (substParamsD d ts u)
substParamsUnreflectD _ _ (TVar _) = Refl
substParamsUnreflectD _ _ (TArr _ _ _) = Refl
substParamsUnreflectD _ _ (TAll _ _ _) = Refl
substParamsUnreflectD _ _ (TExists _ _ _) = Refl
substParamsUnreflectD _ _ (TPi _ _ _) = Refl
substParamsUnreflectD _ _ (TCoArr _ _ _) = Refl
substParamsUnreflectD _ _ (TCoArrR _ _ _) = Refl
substParamsUnreflectD _ _ (TCon _) = Refl
substParamsUnreflectD _ _ TMatchability = Refl
substParamsUnreflectD _ _ (TPrim _) = Refl
substParamsUnreflectD _ _ (THidden _) = Refl
substParamsUnreflectD _ _ (TFam _ _) = Refl
substParamsUnreflectD _ _ (TApp _ _) = Refl
substParamsUnreflectD _ _ (TCast _ _) = Refl
substParamsUnreflectD _ _ (TCo _) = Refl
substParamsUnreflectD d ts (TPro _ _ _ fs) = case tagsTmTysSubstParamsD d ts fs of
    Refl -> case substParamsUnreflectsD d ts fs of
        Refl -> Refl
substParamsUnreflectD _ _ (TTm _) = Refl

substParamsUnreflectsD ::
    foreach (d :: Nat) (ts :: List Arg) (fs :: List Ty) ->
    substParamsEsD d ts (unreflects fs) :~: unreflects (substParamsListD d ts fs)
substParamsUnreflectsD _ _ [] = Refl
substParamsUnreflectsD d ts (f : fs) = case substParamsUnreflectD d ts f of
    Refl -> case substParamsUnreflectsD d ts fs of
        Refl -> Refl

-- | Every type in a parameter list is canonical (@reflect (unreflect t) = t@).
type AllCanon :: List Ty -> Type
data AllCanon ts where
    ACNil :: AllCanon []
    ACCons :: reflect (unreflect t) :~: t -> AllCanon ts -> AllCanon (t : ts)

-- | Every type entry in a parameter environment is canonical (@reflect (unreflect t) = t@).
type AllCanonArgs :: List Arg -> Type
data AllCanonArgs ts where
    ACANil :: AllCanonArgs []
    ACATy :: reflect (unreflect t) :~: t -> AllCanonArgs ts -> AllCanonArgs (ArgTy t : ts)
    ACACo :: AllCanonArgs ts -> AllCanonArgs (ArgCo co : ts)

-- | 'iterSubstTy' above @Zero@ keeps @TVar Zero@.
iterSubstVarZero :: foreach (c :: Nat) (ts :: List Arg) -> iterSubstTy (Succ c) ts (TVar Zero) :~: TVar Zero
iterSubstVarZero _ [] = Refl
iterSubstVarZero c (_ : ts) = case iterSubstVarZero (Succ c) ts of
    Refl -> Refl

-- | 'iterSubstE' above @Zero@ keeps @EVar Zero@.
iterSubstEVarZero :: foreach (c :: Nat) (ts :: List Arg) -> iterSubstE (Succ c) ts (EVar Zero) :~: EVar Zero
iterSubstEVarZero _ [] = Refl
iterSubstEVarZero c (_ : ts) = case iterSubstEVarZero (Succ c) ts of
    Refl -> Refl

-- | 'iterSubstCo' at @d@ keeps any @CoVar x@ with @x < d@.
iterSubstCoVarBelow :: foreach (d :: Nat) (ts :: List Arg) (x :: Nat) -> LTNat x d -> iterSubstCo d ts (CoVar x) :~: CoVar x
iterSubstCoVarBelow _ [] _ _ = Refl
iterSubstCoVarBelow d (_ : ts) x lt = case iterSubstCoVarBelow (Succ d) ts x (ltSuccR lt) of
    Refl -> case thickLt d x lt of
        Refl -> Refl

-- | 'iterSubstCo' commutes with @shiftCo Zero@.
iterSubstShiftCo ::
    foreach (c :: Nat) (ts :: List Arg) (k :: Co) ->
    iterSubstCo (Succ c) ts (shiftCo Zero k) :~: shiftCo Zero (iterSubstCo c ts k)
iterSubstShiftCo _ [] _ = Refl
iterSubstShiftCo c (u : ts) k = case iterSubstShiftCo (Succ c) ts k of
    Refl -> case shiftSubstCo Zero c LEZero (shiftReplN c (argRepl u)) (iterSubstCo (Succ c) ts k) of
        Refl -> Refl

-- | Shifting 'coVarBelow' at @Zero@ under one bound variable.
coVarBelowShiftZero ::
    foreach (d :: Nat) (ts :: List Arg) (y :: Nat) ->
    coVarBelow (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) (Succ y) :~: shiftCo Zero (coVarBelow d ts y)
coVarBelowShiftZero d ts y = coVarBelowShiftZeroStep d ts y (ltNat y d) Refl

coVarBelowShiftZeroStep ::
    foreach (d :: Nat) (ts :: List Arg) (y :: Nat) (b :: Bool) ->
    ltNat y d :~: b ->
    coVarBelowFlag b (ArgTy (TVar Zero) : shiftArgs Zero ts) (Succ y) :~: shiftCo Zero (coVarBelowFlag b ts y)
coVarBelowShiftZeroStep _ _ _ True _ = Refl
coVarBelowShiftZeroStep _ ts y False _ = case shiftArgCoAt Zero ts y of
    Refl -> Refl

-- | 'iterSubstRCo' at @d@ keeps any @RCoVar x@ with @x < d@.
iterSubstRCoVarBelow :: foreach (d :: Nat) (ts :: List Arg) (x :: Nat) -> LTNat x d -> iterSubstRCo d ts (RCoVar x) :~: RCoVar x
iterSubstRCoVarBelow _ [] _ _ = Refl
iterSubstRCoVarBelow d (_ : ts) x lt = case iterSubstRCoVarBelow (Succ d) ts x (ltSuccR lt) of
    Refl -> case thickLt d x lt of
        Refl -> Refl

-- | 'iterSubstRCo' commutes with @shiftRCo Zero@.
iterSubstShiftRCo ::
    foreach (c :: Nat) (ts :: List Arg) (k :: RCo) ->
    iterSubstRCo (Succ c) ts (shiftRCo Zero k) :~: shiftRCo Zero (iterSubstRCo c ts k)
iterSubstShiftRCo _ [] _ = Refl
iterSubstShiftRCo c (u : ts) k = case iterSubstShiftRCo (Succ c) ts k of
    Refl -> case shiftSubstRCo Zero c LEZero (shiftReplN c (argRepl u)) (iterSubstRCo (Succ c) ts k) of
        Refl -> Refl

-- | Shifting 'rcoVarBelow' at @Zero@ under one bound variable.
rcoVarBelowShiftZero ::
    foreach (d :: Nat) (ts :: List Arg) (y :: Nat) ->
    rcoVarBelow (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) (Succ y) :~: shiftRCo Zero (rcoVarBelow d ts y)
rcoVarBelowShiftZero d ts y = rcoVarBelowShiftZeroStep d ts y (ltNat y d) Refl

rcoVarBelowShiftZeroStep ::
    foreach (d :: Nat) (ts :: List Arg) (y :: Nat) (b :: Bool) ->
    ltNat y d :~: b ->
    rcoVarBelowFlag b (ArgTy (TVar Zero) : shiftArgs Zero ts) (Succ y) :~: shiftRCo Zero (rcoVarBelowFlag b ts y)
rcoVarBelowShiftZeroStep _ _ _ True _ = Refl
rcoVarBelowShiftZeroStep _ ts y False _ = case shiftArgCoAt Zero ts y of
    Refl -> Refl

-- | 'iterSubstTy' commutes with @shiftTy Zero@.
iterSubstShiftTy ::
    foreach (c :: Nat) (ts :: List Arg) (t :: Ty) ->
    iterSubstTy (Succ c) ts (shiftTy Zero t) :~: shiftTy Zero (iterSubstTy c ts t)
iterSubstShiftTy _ [] _ = Refl
iterSubstShiftTy c (u : ts) t = case iterSubstShiftTy (Succ c) ts t of
    Refl -> case shiftSubstTy Zero c LEZero (shiftReplN c (argRepl u)) (iterSubstTy (Succ c) ts t) of
        Refl -> Refl

-- | 'iterSubstE' commutes with @shiftE Zero@.
iterSubstShiftE ::
    foreach (c :: Nat) (ts :: List Arg) (e :: Expr) ->
    iterSubstE (Succ c) ts (shiftE Zero e) :~: shiftE Zero (iterSubstE c ts e)
iterSubstShiftE _ [] _ = Refl
iterSubstShiftE c (u : ts) e = case iterSubstShiftE (Succ c) ts e of
    Refl -> case shiftSubstE Zero c LEZero (shiftReplN c (argRepl u)) (iterSubstE (Succ c) ts e) of
        Refl -> Refl

-- | Type-variable case of 'substParamsEqIter'.
substParamsEqIterVar ::
    foreach (d :: Nat) (ts :: List Arg) (x :: Nat) ->
    AllCanonArgs ts ->
    LTNat x (addNat d (lenArgs ts)) ->
    argTy (argAt (idVarsPrefix d ts) x) :~: iterSubstTy d ts (TVar x)
substParamsEqIterVar Zero [] _ _ lt = case lt of {}
substParamsEqIterVar Zero (ArgTy u : us) Zero (ACATy canon _) _ = case iterSubstVarZero Zero us of
    Refl -> case canon of
        Refl -> Refl
substParamsEqIterVar Zero (ArgCo _ : us) Zero (ACACo _) _ = case iterSubstVarZero Zero us of
    Refl -> Refl
substParamsEqIterVar Zero (ArgTy u : us) (Succ y) (ACATy _ ac) lt =
    case iterSubstShiftTy Zero us (TVar y) of
        Refl -> case substShiftTy Zero (typeRepl u) (iterSubstTy Zero us (TVar y)) of
            Refl -> substParamsEqIterVar Zero us y ac (invLTSucc lt)
substParamsEqIterVar Zero (ArgCo co : us) (Succ y) (ACACo ac) lt =
    case iterSubstShiftTy Zero us (TVar y) of
        Refl -> case substShiftTy Zero (coerRepl co) (iterSubstTy Zero us (TVar y)) of
            Refl -> substParamsEqIterVar Zero us y ac (invLTSucc lt)
substParamsEqIterVar (Succ d) ts Zero _ _ = case iterSubstVarZero d ts of
    Refl -> Refl
substParamsEqIterVar (Succ d) ts (Succ y) ac lt =
    case shiftArgTyAt Zero (idVarsPrefix d ts) y of
        Refl -> case iterSubstShiftTy d ts (TVar y) of
            Refl -> case substParamsEqIterVar d ts y ac (invLTSucc lt) of
                Refl -> Refl

-- | Expression-variable case of 'substParamsEqIter'.
substParamsEqIterEVar ::
    foreach (d :: Nat) (ts :: List Arg) (x :: Nat) ->
    LTNat x (addNat d (lenArgs ts)) ->
    unreflect (argTy (argAt (idVarsPrefix d ts) x)) :~: iterSubstE d ts (EVar x)
substParamsEqIterEVar Zero [] _ lt = case lt of {}
substParamsEqIterEVar Zero (ArgTy _ : us) Zero _ = case iterSubstEVarZero Zero us of
    Refl -> Refl
substParamsEqIterEVar Zero (ArgCo _ : us) Zero _ = case iterSubstEVarZero Zero us of
    Refl -> Refl
substParamsEqIterEVar Zero (u : us) (Succ y) lt =
    case iterSubstShiftE Zero us (EVar y) of
        Refl -> case substShiftE Zero (argRepl u) (iterSubstE Zero us (EVar y)) of
            Refl -> substParamsEqIterEVar Zero us y (invLTSucc lt)
substParamsEqIterEVar (Succ d) ts Zero _ = case iterSubstEVarZero d ts of
    Refl -> Refl
substParamsEqIterEVar (Succ d) ts (Succ y) lt =
    case shiftArgTyAt Zero (idVarsPrefix d ts) y of
        Refl -> case shiftUnreflect Zero (argTy (argAt (idVarsPrefix d ts) y)) of
            Refl -> case iterSubstShiftE d ts (EVar y) of
                Refl -> case substParamsEqIterEVar d ts y (invLTSucc lt) of
                    Refl -> Refl

-- | Coercion-variable case of 'substParamsEqIter'.
substParamsEqIterCoVar ::
    foreach (d :: Nat) (ts :: List Arg) (x :: Nat) ->
    LTNat x (addNat d (lenArgs ts)) ->
    coVarBelow d (idVarsPrefix d ts) x :~: iterSubstCo d ts (CoVar x)
substParamsEqIterCoVar Zero [] _ lt = case lt of {}
substParamsEqIterCoVar Zero (ArgTy _ : us) Zero _ = case iterSubstCoVarBelow (Succ Zero) us Zero ltZeroSucc of
    Refl -> Refl
substParamsEqIterCoVar Zero (ArgCo _ : us) Zero _ = case iterSubstCoVarBelow (Succ Zero) us Zero ltZeroSucc of
    Refl -> Refl
substParamsEqIterCoVar Zero (u : us) (Succ y) lt =
    case iterSubstShiftCo Zero us (CoVar y) of
        Refl -> case substShiftCo Zero (argRepl u) (iterSubstCo Zero us (CoVar y)) of
            Refl -> substParamsEqIterCoVar Zero us y (invLTSucc lt)
substParamsEqIterCoVar (Succ d) ts Zero _ = case iterSubstCoVarBelow (Succ d) ts Zero ltZeroSucc of
    Refl -> Refl
substParamsEqIterCoVar (Succ d) ts (Succ y) lt =
    case coVarBelowShiftZero d (idVarsPrefix d ts) y of
        Refl -> case iterSubstShiftCo d ts (CoVar y) of
            Refl -> case substParamsEqIterCoVar d ts y (invLTSucc lt) of
                Refl -> Refl

-- | Coercion-variable case of 'substParamsEqIter'.
substParamsEqIterRCoVar ::
    foreach (d :: Nat) (ts :: List Arg) (x :: Nat) ->
    LTNat x (addNat d (lenArgs ts)) ->
    rcoVarBelow d (idVarsPrefix d ts) x :~: iterSubstRCo d ts (RCoVar x)
substParamsEqIterRCoVar Zero [] _ lt = case lt of {}
substParamsEqIterRCoVar Zero (ArgTy _ : us) Zero _ = case iterSubstRCoVarBelow (Succ Zero) us Zero ltZeroSucc of
    Refl -> Refl
substParamsEqIterRCoVar Zero (ArgCo _ : us) Zero _ = case iterSubstRCoVarBelow (Succ Zero) us Zero ltZeroSucc of
    Refl -> Refl
substParamsEqIterRCoVar Zero (u : us) (Succ y) lt =
    case iterSubstShiftRCo Zero us (RCoVar y) of
        Refl -> case substShiftRCo Zero (argRepl u) (iterSubstRCo Zero us (RCoVar y)) of
            Refl -> substParamsEqIterRCoVar Zero us y (invLTSucc lt)
substParamsEqIterRCoVar (Succ d) ts Zero _ = case iterSubstRCoVarBelow (Succ d) ts Zero ltZeroSucc of
    Refl -> Refl
substParamsEqIterRCoVar (Succ d) ts (Succ y) lt =
    case rcoVarBelowShiftZero d (idVarsPrefix d ts) y of
        Refl -> case iterSubstShiftRCo d ts (RCoVar y) of
            Refl -> case substParamsEqIterRCoVar d ts y (invLTSucc lt) of
                Refl -> Refl

{- Note [Generic parameter commutation laws]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Each parameter-substitution commutation law ('shiftParamsD*', 'substParamsDU*',
'substParamsInstD*', 'substParamsShift*', 'substParamsShiftComp*',
'substParamsComp*', and 'substParamsEqIter*') is proved once by structural
induction over 'Tm4 SynTag' and transported back to raw syntax via
'toSubstParamsD*', 'toShift*', 'toSubst*', 'toIterSubst*', and 'toDesc*Inj'.
-}

-- | Generic 'shiftParamsD' at a variable.
shiftParamsVar4 ::
    foreach (v :: VarSort) (d :: Nat) (c :: Nat) (ts :: List Arg) (x :: Nat) ->
    shiftTm4 (addNat d c) (substParamsVar4 v d ts x) :~: substParamsVar4 v d (shiftArgs (addNat d c) ts) x
shiftParamsVar4 VTy d c ts x = case toShiftTy (addNat d c) (argTy (argAt ts x)) of
    Refl -> case shiftArgTyAt (addNat d c) ts x of Refl -> Refl
shiftParamsVar4 VCo d c ts x = case toShiftCo (addNat d c) (coVarBelow d ts x) of
    Refl -> case shiftCoVarBelow d c ts x of Refl -> Refl
shiftParamsVar4 VRCo d c ts x = case toShiftRCo (addNat d c) (rcoVarBelow d ts x) of
    Refl -> case shiftRCoVarBelow d c ts x of Refl -> Refl
shiftParamsVar4 VEx d c ts x = case toShiftE (addNat d c) (unreflect (argTy (argAt ts x))) of
    Refl -> case shiftUnreflect (addNat d c) (argTy (argAt ts x)) of
        Refl -> case shiftArgTyAt (addNat d c) ts x of Refl -> Refl

shiftParamsTm4 ::
    foreach (d :: Nat) (c :: Nat) (ts :: List Arg) (t :: Tm4 SynTag) ->
    shiftTm4 (addNat d c) (substParamsTm4 d ts t) :~: substParamsTm4 d (shiftArgs (addNat d c) ts) t
shiftParamsTm4 d c ts (DVar v x) = shiftParamsVar4 v d c ts x
shiftParamsTm4 d c ts (DCon _ as) = case shiftParamsArgs4 d c ts as of Refl -> Refl

shiftParamsTms4 ::
    foreach (d :: Nat) (c :: Nat) (ts :: List Arg) (us :: List (Tm4 SynTag)) ->
    shiftTms4 (addNat d c) (substParamsTms4 d ts us) :~: substParamsTms4 d (shiftArgs (addNat d c) ts) us
shiftParamsTms4 _ _ _ [] = Refl
shiftParamsTms4 d c ts (t : us) = case shiftParamsTm4 d c ts t of
    Refl -> case shiftParamsTms4 d c ts us of Refl -> Refl

shiftParamsArg4 ::
    foreach (d :: Nat) (c :: Nat) (ts :: List Arg) (a :: Arg4 SynTag) ->
    shiftArg4 (addNat d c) (substParamsArg4 d ts a) :~: substParamsArg4 d (shiftArgs (addNat d c) ts) a
shiftParamsArg4 d c ts (AOne t) = case shiftParamsTm4 d c ts t of Refl -> Refl
shiftParamsArg4 d c ts (AMany us) = case shiftParamsTms4 d c ts us of Refl -> Refl
shiftParamsArg4 d c ts (AUnder a) =
    case shiftShiftArgs (LEZero :: LE Zero (addNat d c)) ts of
        Refl -> case shiftParamsArg4 (Succ d) c (ArgTy (TVar Zero) : shiftArgs Zero ts) a of
            Refl -> Refl

shiftParamsArgs4 ::
    foreach (d :: Nat) (c :: Nat) (ts :: List Arg) (as :: List (Arg4 SynTag)) ->
    shiftArgs4 (addNat d c) (substParamsArgs4 d ts as) :~: substParamsArgs4 d (shiftArgs (addNat d c) ts) as
shiftParamsArgs4 _ _ _ [] = Refl
shiftParamsArgs4 d c ts (a : as) = case shiftParamsArg4 d c ts a of
    Refl -> case shiftParamsArgs4 d c ts as of Refl -> Refl

-- | Shifting above @d@ commutes with parameter substitution on 'Kind'.
shiftParamsDK ::
    foreach (d :: Nat) (c :: Nat) (ts :: List Arg) (t :: Kind) ->
    shiftKind (addNat d c) (substParamsKindD d ts t) :~: substParamsKindD d (shiftArgs (addNat d c) ts) t
shiftParamsDK d c ts t =
    toDescKInj
        (shiftKind (addNat d c) (substParamsKindD d ts t))
        (substParamsKindD d (shiftArgs (addNat d c) ts) t)
        ( case toShiftK (addNat d c) (substParamsKindD d ts t) of
            Refl -> case toSubstParamsDK d ts t of
                Refl -> case toSubstParamsDK d (shiftArgs (addNat d c) ts) t of
                    Refl -> shiftParamsTm4 d c ts (toDescK t)
        )

-- | Shifting above @d@ commutes with parameter substitution on 'Ty'.
shiftParamsDTy ::
    foreach (d :: Nat) (c :: Nat) (ts :: List Arg) (t :: Ty) ->
    shiftTy (addNat d c) (substParamsD d ts t) :~: substParamsD d (shiftArgs (addNat d c) ts) t
shiftParamsDTy d c ts t =
    toDescTyInj
        (shiftTy (addNat d c) (substParamsD d ts t))
        (substParamsD d (shiftArgs (addNat d c) ts) t)
        ( case toShiftTy (addNat d c) (substParamsD d ts t) of
            Refl -> case toSubstParamsDTy d ts t of
                Refl -> case toSubstParamsDTy d (shiftArgs (addNat d c) ts) t of
                    Refl -> shiftParamsTm4 d c ts (toDescTy t)
        )

-- | Shifting above @d@ commutes with parameter substitution on 'List Ty'.
shiftParamsDTys ::
    foreach (d :: Nat) (c :: Nat) (ts :: List Arg) (t :: List Ty) ->
    shiftTys (addNat d c) (substParamsListD d ts t) :~: substParamsListD d (shiftArgs (addNat d c) ts) t
shiftParamsDTys d c ts t =
    toDescTysInj
        (shiftTys (addNat d c) (substParamsListD d ts t))
        (substParamsListD d (shiftArgs (addNat d c) ts) t)
        ( case toShiftTys (addNat d c) (substParamsListD d ts t) of
            Refl -> case toSubstParamsDTys d ts t of
                Refl -> case toSubstParamsDTys d (shiftArgs (addNat d c) ts) t of
                    Refl -> shiftParamsTms4 d c ts (toDescTys t)
        )

-- | Top-level wrappers for 'shiftParamsD' with an environment of type entries.
shiftParamsKindU :: foreach (c :: Nat) (ts :: List Ty) (k :: Kind) -> shiftKind c (substParamsKind ts k) :~: substParamsKind (shiftTys c ts) k
shiftParamsKindU c ts k = case shiftParamsDK Zero c (tyArgs ts) k of
    Refl -> case shiftTyArgs c ts of
        Refl -> Refl

shiftParamsU :: foreach (c :: Nat) (ts :: List Ty) (f :: Ty) -> shiftTy c (substParams ts f) :~: substParams (shiftTys c ts) f
shiftParamsU c ts f = case shiftParamsDTy Zero c (tyArgs ts) f of
    Refl -> case shiftTyArgs c ts of
        Refl -> Refl

shiftParamsListU :: foreach (c :: Nat) (ts :: List Ty) (us :: List Ty) -> shiftTys c (substParamsList ts us) :~: substParamsList (shiftTys c ts) us
shiftParamsListU c ts us = case shiftParamsDTys Zero c (tyArgs ts) us of
    Refl -> case shiftTyArgs c ts of
        Refl -> Refl

-- | Generic 'substParamsDU' at a variable.
substParamsDUVar4 ::
    foreach (v :: VarSort) (d :: Nat) (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (ts :: List Arg) (x :: Nat) ->
    substTm4 (addNat d c) (toDescRepl (cohEvidence k0 e0)) (substParamsVar4 v d ts x)
        :~: substParamsVar4 v d (substArgs (addNat d c) (cohEvidence k0 e0) ts) x
substParamsDUVar4 VTy d c k0 e0 _ ts x = case toSubstTy (addNat d c) (cohEvidence k0 e0) (argTy (argAt ts x)) of
    Refl -> case substArgTyAt (addNat d c) (cohEvidence k0 e0) ts x of Refl -> Refl
substParamsDUVar4 VCo d c k0 e0 _ ts x = case toSubstCo (addNat d c) (cohEvidence k0 e0) (coVarBelow d ts x) of
    Refl -> case substCoVarBelow d c (cohEvidence k0 e0) ts x of Refl -> Refl
substParamsDUVar4 VRCo d c k0 e0 _ ts x = case toSubstRCo (addNat d c) (cohEvidence k0 e0) (rcoVarBelow d ts x) of
    Refl -> case substRCoVarBelow d c (cohEvidence k0 e0) ts x of Refl -> Refl
substParamsDUVar4 VEx d c k0 e0 ur ts x = case toSubstE (addNat d c) (cohEvidence k0 e0) (unreflect (argTy (argAt ts x))) of
    Refl -> case substUnreflect (addNat d c) k0 e0 (argTy (argAt ts x)) ur of
        Refl -> case substArgTyAt (addNat d c) (cohEvidence k0 e0) ts x of Refl -> Refl

substParamsDUTm4 ::
    foreach (d :: Nat) (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (ts :: List Arg) (t :: Tm4 SynTag) ->
    substTm4 (addNat d c) (toDescRepl (cohEvidence k0 e0)) (substParamsTm4 d ts t)
        :~: substParamsTm4 d (substArgs (addNat d c) (cohEvidence k0 e0) ts) t
substParamsDUTm4 d c k0 e0 ur ts (DVar v x) = substParamsDUVar4 v d c k0 e0 ur ts x
substParamsDUTm4 d c k0 e0 ur ts (DCon _ as) = case substParamsDUArgs4 d c k0 e0 ur ts as of Refl -> Refl

substParamsDUTms4 ::
    foreach (d :: Nat) (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (ts :: List Arg) (us :: List (Tm4 SynTag)) ->
    substTms4 (addNat d c) (toDescRepl (cohEvidence k0 e0)) (substParamsTms4 d ts us)
        :~: substParamsTms4 d (substArgs (addNat d c) (cohEvidence k0 e0) ts) us
substParamsDUTms4 _ _ _ _ _ _ [] = Refl
substParamsDUTms4 d c k0 e0 ur ts (t : us) = case substParamsDUTm4 d c k0 e0 ur ts t of
    Refl -> case substParamsDUTms4 d c k0 e0 ur ts us of Refl -> Refl

substParamsDUArg4 ::
    foreach (d :: Nat) (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (ts :: List Arg) (a :: Arg4 SynTag) ->
    substArg4 (addNat d c) (toDescRepl (cohEvidence k0 e0)) (substParamsArg4 d ts a)
        :~: substParamsArg4 d (substArgs (addNat d c) (cohEvidence k0 e0) ts) a
substParamsDUArg4 d c k0 e0 ur ts (AOne t) = case substParamsDUTm4 d c k0 e0 ur ts t of Refl -> Refl
substParamsDUArg4 d c k0 e0 ur ts (AMany us) = case substParamsDUTms4 d c k0 e0 ur ts us of Refl -> Refl
substParamsDUArg4 d c k0 e0 ur ts (AUnder a) =
    case toShiftRepl Zero (cohEvidence k0 e0) of
        Refl -> case shiftCohEvidence Zero k0 e0 of
            Refl -> case shiftSubstArgs Zero (addNat d c) LEZero (cohEvidence k0 e0) ts of
                Refl ->
                    case substParamsDUArg4 (Succ d) c (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) a of
                        Refl -> Refl

substParamsDUArgs4 ::
    foreach (d :: Nat) (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (ts :: List Arg) (as :: List (Arg4 SynTag)) ->
    substArgs4 (addNat d c) (toDescRepl (cohEvidence k0 e0)) (substParamsArgs4 d ts as)
        :~: substParamsArgs4 d (substArgs (addNat d c) (cohEvidence k0 e0) ts) as
substParamsDUArgs4 _ _ _ _ _ _ [] = Refl
substParamsDUArgs4 d c k0 e0 ur ts (a : as) = case substParamsDUArg4 d c k0 e0 ur ts a of
    Refl -> case substParamsDUArgs4 d c k0 e0 ur ts as of Refl -> Refl

-- | Coherent substitution above @d@ commutes with parameter substitution on 'Kind'.
substParamsDUK ::
    foreach (d :: Nat) (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (ts :: List Arg) (t :: Kind) ->
    substKind (addNat d c) (cohEvidence k0 e0) (substParamsKindD d ts t)
        :~: substParamsKindD d (substArgs (addNat d c) (cohEvidence k0 e0) ts) t
substParamsDUK d c k0 e0 ur ts t =
    toDescKInj
        (substKind (addNat d c) (cohEvidence k0 e0) (substParamsKindD d ts t))
        (substParamsKindD d (substArgs (addNat d c) (cohEvidence k0 e0) ts) t)
        ( case toSubstK (addNat d c) (cohEvidence k0 e0) (substParamsKindD d ts t) of
            Refl -> case toSubstParamsDK d ts t of
                Refl -> case toSubstParamsDK d (substArgs (addNat d c) (cohEvidence k0 e0) ts) t of
                    Refl -> substParamsDUTm4 d c k0 e0 ur ts (toDescK t)
        )

-- | Coherent substitution above @d@ commutes with parameter substitution on 'Ty'.
substParamsDUTy ::
    foreach (d :: Nat) (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (ts :: List Arg) (t :: Ty) ->
    substTy (addNat d c) (cohEvidence k0 e0) (substParamsD d ts t)
        :~: substParamsD d (substArgs (addNat d c) (cohEvidence k0 e0) ts) t
substParamsDUTy d c k0 e0 ur ts t =
    toDescTyInj
        (substTy (addNat d c) (cohEvidence k0 e0) (substParamsD d ts t))
        (substParamsD d (substArgs (addNat d c) (cohEvidence k0 e0) ts) t)
        ( case toSubstTy (addNat d c) (cohEvidence k0 e0) (substParamsD d ts t) of
            Refl -> case toSubstParamsDTy d ts t of
                Refl -> case toSubstParamsDTy d (substArgs (addNat d c) (cohEvidence k0 e0) ts) t of
                    Refl -> substParamsDUTm4 d c k0 e0 ur ts (toDescTy t)
        )

-- | Coherent substitution above @d@ commutes with parameter substitution on 'List Ty'.
substParamsDUTys ::
    foreach (d :: Nat) (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (ts :: List Arg) (t :: List Ty) ->
    substTys (addNat d c) (cohEvidence k0 e0) (substParamsListD d ts t)
        :~: substParamsListD d (substArgs (addNat d c) (cohEvidence k0 e0) ts) t
substParamsDUTys d c k0 e0 ur ts t =
    toDescTysInj
        (substTys (addNat d c) (cohEvidence k0 e0) (substParamsListD d ts t))
        (substParamsListD d (substArgs (addNat d c) (cohEvidence k0 e0) ts) t)
        ( case toSubstTys (addNat d c) (cohEvidence k0 e0) (substParamsListD d ts t) of
            Refl -> case toSubstParamsDTys d ts t of
                Refl -> case toSubstParamsDTys d (substArgs (addNat d c) (cohEvidence k0 e0) ts) t of
                    Refl -> substParamsDUTms4 d c k0 e0 ur ts (toDescTys t)
        )

-- | Top-level wrappers for 'substParamsDU' with an environment of type entries.
substParamsKindU ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (ts :: List Ty) (k :: Kind) ->
    substKind c (cohEvidence k0 e0) (substParamsKind ts k) :~: substParamsKind (substTys c (cohEvidence k0 e0) ts) k
substParamsKindU c k0 e0 ur ts k = case substParamsDUK Zero c k0 e0 ur (tyArgs ts) k of
    Refl -> case substTyArgs c (cohEvidence k0 e0) ts of
        Refl -> Refl

substParamsU ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (ts :: List Ty) (f :: Ty) ->
    substTy c (cohEvidence k0 e0) (substParams ts f) :~: substParams (substTys c (cohEvidence k0 e0) ts) f
substParamsU c k0 e0 ur ts f = case substParamsDUTy Zero c k0 e0 ur (tyArgs ts) f of
    Refl -> case substTyArgs c (cohEvidence k0 e0) ts of
        Refl -> Refl

substParamsListU ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (ts :: List Ty) (us :: List Ty) ->
    substTys c (cohEvidence k0 e0) (substParamsList ts us) :~: substParamsList (substTys c (cohEvidence k0 e0) ts) us
substParamsListU c k0 e0 ur ts us = case substParamsDUTys Zero c k0 e0 ur (tyArgs ts) us of
    Refl -> case substTyArgs c (cohEvidence k0 e0) ts of
        Refl -> Refl

-- | Generic 'substParamsInstD' at a variable.
substParamsInstVar4 ::
    foreach (v :: VarSort) (d :: Nat) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (ts :: List Arg) ->
    argCo (argAt ts d) :~: (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) ->
    foreach (x :: Nat) ->
    substTm4 d (toDescRepl (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0)) (substParamsVar4 v (Succ d) ts x)
        :~: substParamsVar4 v d (substArgs d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts) x
substParamsInstVar4 VTy d e0 _ ts _ x =
    case toSubstTy d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) (argTy (argAt ts x)) of
        Refl -> case substArgTyAt d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts x of Refl -> Refl
substParamsInstVar4 VCo d e0 _ ts te x =
    case toSubstCo d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) (coVarBelow (Succ d) ts x) of
        Refl -> case substCoVarBelowDec d e0 ts x te of Refl -> Refl
substParamsInstVar4 VRCo d e0 _ ts te x =
    case toSubstRCo d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) (rcoVarBelow (Succ d) ts x) of
        Refl -> case substRCoVarBelowDec d e0 ts x te of Refl -> Refl
substParamsInstVar4 VEx d e0 ur ts _ x =
    case toSubstE d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) (unreflect (argTy (argAt ts x))) of
        Refl -> case substUnreflect d (RANom (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))) e0 (argTy (argAt ts x)) ur of
            Refl -> case substArgTyAt d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts x of Refl -> Refl

substParamsInstTm4 ::
    foreach (d :: Nat) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (ts :: List Arg) ->
    argCo (argAt ts d) :~: (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) ->
    foreach (t :: Tm4 SynTag) ->
    substTm4 d (toDescRepl (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0)) (substParamsTm4 (Succ d) ts t)
        :~: substParamsTm4 d (substArgs d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts) t
substParamsInstTm4 d e0 ur ts te (DVar v x) = substParamsInstVar4 v d e0 ur ts te x
substParamsInstTm4 d e0 ur ts te (DCon _ as) = case substParamsInstArgs4 d e0 ur ts te as of Refl -> Refl

substParamsInstTms4 ::
    foreach (d :: Nat) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (ts :: List Arg) ->
    argCo (argAt ts d) :~: (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) ->
    foreach (us :: List (Tm4 SynTag)) ->
    substTms4 d (toDescRepl (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0)) (substParamsTms4 (Succ d) ts us)
        :~: substParamsTms4 d (substArgs d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts) us
substParamsInstTms4 _ _ _ _ _ [] = Refl
substParamsInstTms4 d e0 ur ts te (t : us) = case substParamsInstTm4 d e0 ur ts te t of
    Refl -> case substParamsInstTms4 d e0 ur ts te us of Refl -> Refl

substParamsInstArg4 ::
    foreach (d :: Nat) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (ts :: List Arg) ->
    argCo (argAt ts d) :~: (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) ->
    foreach (a :: Arg4 SynTag) ->
    substArg4 d (toDescRepl (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0)) (substParamsArg4 (Succ d) ts a)
        :~: substParamsArg4 d (substArgs d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts) a
substParamsInstArg4 d e0 ur ts te (AOne t) = case substParamsInstTm4 d e0 ur ts te t of Refl -> Refl
substParamsInstArg4 d e0 ur ts te (AMany us) = case substParamsInstTms4 d e0 ur ts te us of Refl -> Refl
substParamsInstArg4 d e0 ur ts te (AUnder a) =
    case toShiftRepl Zero (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) of
        Refl -> case shiftCohRepl Zero (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0 of
            Refl -> case shiftSubstArgs Zero d LEZero (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts of
                Refl ->
                    case substParamsInstArg4 (Succ d) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) (typeEntryShift ts d te) a of
                        Refl -> Refl

substParamsInstArgs4 ::
    foreach (d :: Nat) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (ts :: List Arg) ->
    argCo (argAt ts d) :~: (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) ->
    foreach (as :: List (Arg4 SynTag)) ->
    substArgs4 d (toDescRepl (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0)) (substParamsArgs4 (Succ d) ts as)
        :~: substParamsArgs4 d (substArgs d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts) as
substParamsInstArgs4 _ _ _ _ _ [] = Refl
substParamsInstArgs4 d e0 ur ts te (a : as) = case substParamsInstArg4 d e0 ur ts te a of
    Refl -> case substParamsInstArgs4 d e0 ur ts te as of Refl -> Refl

-- | Instantiating position @d@ moves 'substParamsKindD' from @Succ d@ to @d@.
substParamsInstDK ::
    foreach (d :: Nat) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (ts :: List Arg) ->
    argCo (argAt ts d) :~: (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) ->
    foreach (t :: Kind) ->
    substKind d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) (substParamsKindD (Succ d) ts t)
        :~: substParamsKindD d (substArgs d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts) t
substParamsInstDK d e0 ur ts te t =
    toDescKInj
        (substKind d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) (substParamsKindD (Succ d) ts t))
        (substParamsKindD d (substArgs d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts) t)
        ( case toSubstK d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) (substParamsKindD (Succ d) ts t) of
            Refl -> case toSubstParamsDK (Succ d) ts t of
                Refl -> case toSubstParamsDK d (substArgs d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts) t of
                    Refl -> substParamsInstTm4 d e0 ur ts te (toDescK t)
        )

-- | Generic 'substParamsShift' at a variable.
substParamsShiftVar4 ::
    foreach (v :: VarSort) (d :: Nat) (c :: Nat) (ts :: List Arg) (ts' :: List Arg) (x :: Nat) ->
    InsertList (addNat d c) u ts ts' ->
    substParamsVar4 v d ts' (shiftVar (addNat d c) x) :~: substParamsVar4 v d ts x
substParamsShiftVar4 VTy d c ts ts' x ins = case insertArgAt (addNat d c) ts ts' x ins of Refl -> Refl
substParamsShiftVar4 VCo d c ts ts' x ins = case coVarBelowShift d c ts ts' x ins of Refl -> Refl
substParamsShiftVar4 VRCo d c ts ts' x ins = case rcoVarBelowShift d c ts ts' x ins of Refl -> Refl
substParamsShiftVar4 VEx d c ts ts' x ins = case insertArgAt (addNat d c) ts ts' x ins of Refl -> Refl

substParamsShiftTm4 ::
    foreach (d :: Nat) (c :: Nat) (u :: Arg) (ts :: List Arg) (ts' :: List Arg) (t :: Tm4 SynTag) ->
    InsertList (addNat d c) u ts ts' ->
    substParamsTm4 d ts' (shiftTm4 (addNat d c) t) :~: substParamsTm4 d ts t
substParamsShiftTm4 d c _ ts ts' (DVar v x) ins = substParamsShiftVar4 v d c ts ts' x ins
substParamsShiftTm4 d c u ts ts' (DCon _ as) ins = case substParamsShiftArgs4 d c u ts ts' as ins of Refl -> Refl

substParamsShiftTms4 ::
    foreach (d :: Nat) (c :: Nat) (u :: Arg) (ts :: List Arg) (ts' :: List Arg) (us :: List (Tm4 SynTag)) ->
    InsertList (addNat d c) u ts ts' ->
    substParamsTms4 d ts' (shiftTms4 (addNat d c) us) :~: substParamsTms4 d ts us
substParamsShiftTms4 _ _ _ _ _ [] _ = Refl
substParamsShiftTms4 d c u ts ts' (t : us) ins = case substParamsShiftTm4 d c u ts ts' t ins of
    Refl -> case substParamsShiftTms4 d c u ts ts' us ins of Refl -> Refl

substParamsShiftArg4 ::
    foreach (d :: Nat) (c :: Nat) (u :: Arg) (ts :: List Arg) (ts' :: List Arg) (a :: Arg4 SynTag) ->
    InsertList (addNat d c) u ts ts' ->
    substParamsArg4 d ts' (shiftArg4 (addNat d c) a) :~: substParamsArg4 d ts a
substParamsShiftArg4 d c u ts ts' (AOne t) ins = case substParamsShiftTm4 d c u ts ts' t ins of Refl -> Refl
substParamsShiftArg4 d c u ts ts' (AMany us) ins = case substParamsShiftTms4 d c u ts ts' us ins of Refl -> Refl
substParamsShiftArg4 d c u ts ts' (AUnder a) ins =
    case substParamsShiftArg4
        (Succ d)
        c
        (shiftArg Zero u)
        (ArgTy (TVar Zero) : shiftArgs Zero ts)
        (ArgTy (TVar Zero) : shiftArgs Zero ts')
        a
        (InsLS (insertListShift (addNat d c) u ts ts' ins)) of
        Refl -> Refl

substParamsShiftArgs4 ::
    foreach (d :: Nat) (c :: Nat) (u :: Arg) (ts :: List Arg) (ts' :: List Arg) (as :: List (Arg4 SynTag)) ->
    InsertList (addNat d c) u ts ts' ->
    substParamsArgs4 d ts' (shiftArgs4 (addNat d c) as) :~: substParamsArgs4 d ts as
substParamsShiftArgs4 _ _ _ _ _ [] _ = Refl
substParamsShiftArgs4 d c u ts ts' (a : as) ins = case substParamsShiftArg4 d c u ts ts' a ins of
    Refl -> case substParamsShiftArgs4 d c u ts ts' as ins of Refl -> Refl

-- | Inserting an unused argument cancels a matching shift on 'Kind'.
substParamsShiftKind ::
    foreach (c :: Nat) (u :: Arg) (ts :: List Arg) (ts' :: List Arg) (k :: Kind) ->
    InsertList c u ts ts' ->
    substParamsKindD Zero ts' (shiftKind c k) :~: substParamsKindD Zero ts k
substParamsShiftKind c u ts ts' k ins =
    toDescKInj
        (substParamsKindD Zero ts' (shiftKind c k))
        (substParamsKindD Zero ts k)
        ( case toSubstParamsDK Zero ts' (shiftKind c k) of
            Refl -> case toShiftK c k of
                Refl -> case toSubstParamsDK Zero ts k of
                    Refl -> substParamsShiftTm4 Zero c u ts ts' (toDescK k) ins
        )

-- | Inserting an unused argument cancels a matching shift on 'Ty'.
substParamsShiftTy ::
    foreach (c :: Nat) (u :: Arg) (ts :: List Arg) (ts' :: List Arg) (t :: Ty) ->
    InsertList c u ts ts' ->
    substParamsD Zero ts' (shiftTy c t) :~: substParamsD Zero ts t
substParamsShiftTy c u ts ts' t ins =
    toDescTyInj
        (substParamsD Zero ts' (shiftTy c t))
        (substParamsD Zero ts t)
        ( case toSubstParamsDTy Zero ts' (shiftTy c t) of
            Refl -> case toShiftTy c t of
                Refl -> case toSubstParamsDTy Zero ts t of
                    Refl -> substParamsShiftTm4 Zero c u ts ts' (toDescTy t) ins
        )

-- | Inserting an unused argument cancels a matching shift on 'List Ty'.
substParamsShiftTys ::
    foreach (c :: Nat) (u :: Arg) (ts :: List Arg) (ts' :: List Arg) (us :: List Ty) ->
    InsertList c u ts ts' ->
    substParamsListD Zero ts' (shiftTys c us) :~: substParamsListD Zero ts us
substParamsShiftTys c u ts ts' us ins =
    toDescTysInj
        (substParamsListD Zero ts' (shiftTys c us))
        (substParamsListD Zero ts us)
        ( case toSubstParamsDTys Zero ts' (shiftTys c us) of
            Refl -> case toShiftTys c us of
                Refl -> case toSubstParamsDTys Zero ts us of
                    Refl -> substParamsShiftTms4 Zero c u ts ts' (toDescTys us) ins
        )

-- | Generic 'substParamsShiftComp' at a variable.
substParamsShiftCompVar4 ::
    foreach (v :: VarSort) (c :: Nat) (d :: Nat) ->
    LE c d ->
    foreach (ts :: List Arg) (ts' :: List Arg) (x :: Nat) ->
    ShiftIns c ts ts' ->
    substParamsVar4 v (Succ d) ts' (shiftVar c x) :~: shiftTm4 c (substParamsVar4 v d ts x)
substParamsShiftCompVar4 VTy c _ _ ts ts' x si = case shiftInsArgAt c ts ts' x si of
    Refl -> case argTyShift c (argAt ts x) of
        Refl -> case toShiftTy c (argTy (argAt ts x)) of Refl -> Refl
substParamsShiftCompVar4 VCo c d le ts ts' x si = case shiftCoVarBelowLe c d le ts ts' x si of
    Refl -> case toShiftCo c (coVarBelow d ts x) of Refl -> Refl
substParamsShiftCompVar4 VRCo c d le ts ts' x si = case shiftRCoVarBelowLe c d le ts ts' x si of
    Refl -> case toShiftRCo c (rcoVarBelow d ts x) of Refl -> Refl
substParamsShiftCompVar4 VEx c _ _ ts ts' x si = case shiftInsArgAt c ts ts' x si of
    Refl -> case argTyShift c (argAt ts x) of
        Refl -> case shiftUnreflect c (argTy (argAt ts x)) of
            Refl -> case toShiftE c (unreflect (argTy (argAt ts x))) of Refl -> Refl

substParamsShiftCompTm4 ::
    foreach (c :: Nat) (d :: Nat) ->
    LE c d ->
    foreach (ts :: List Arg) (ts' :: List Arg) (t :: Tm4 SynTag) ->
    ShiftIns c ts ts' ->
    substParamsTm4 (Succ d) ts' (shiftTm4 c t) :~: shiftTm4 c (substParamsTm4 d ts t)
substParamsShiftCompTm4 c d le ts ts' (DVar v x) si = substParamsShiftCompVar4 v c d le ts ts' x si
substParamsShiftCompTm4 c d le ts ts' (DCon _ as) si = case substParamsShiftCompArgs4 c d le ts ts' as si of Refl -> Refl

substParamsShiftCompTms4 ::
    foreach (c :: Nat) (d :: Nat) ->
    LE c d ->
    foreach (ts :: List Arg) (ts' :: List Arg) (us :: List (Tm4 SynTag)) ->
    ShiftIns c ts ts' ->
    substParamsTms4 (Succ d) ts' (shiftTms4 c us) :~: shiftTms4 c (substParamsTms4 d ts us)
substParamsShiftCompTms4 _ _ _ _ _ [] _ = Refl
substParamsShiftCompTms4 c d le ts ts' (t : us) si = case substParamsShiftCompTm4 c d le ts ts' t si of
    Refl -> case substParamsShiftCompTms4 c d le ts ts' us si of Refl -> Refl

substParamsShiftCompArg4 ::
    foreach (c :: Nat) (d :: Nat) ->
    LE c d ->
    foreach (ts :: List Arg) (ts' :: List Arg) (a :: Arg4 SynTag) ->
    ShiftIns c ts ts' ->
    substParamsArg4 (Succ d) ts' (shiftArg4 c a) :~: shiftArg4 c (substParamsArg4 d ts a)
substParamsShiftCompArg4 c d le ts ts' (AOne t) si = case substParamsShiftCompTm4 c d le ts ts' t si of Refl -> Refl
substParamsShiftCompArg4 c d le ts ts' (AMany us) si = case substParamsShiftCompTms4 c d le ts ts' us si of Refl -> Refl
substParamsShiftCompArg4 c d le ts ts' (AUnder a) si =
    case substParamsShiftCompArg4
        (Succ c)
        (Succ d)
        (LESucc le)
        (ArgTy (TVar Zero) : shiftArgs Zero ts)
        (ArgTy (TVar Zero) : shiftArgs Zero ts')
        a
        (SIS (Is ts) (Is ts') si) of
        Refl -> Refl

substParamsShiftCompArgs4 ::
    foreach (c :: Nat) (d :: Nat) ->
    LE c d ->
    foreach (ts :: List Arg) (ts' :: List Arg) (as :: List (Arg4 SynTag)) ->
    ShiftIns c ts ts' ->
    substParamsArgs4 (Succ d) ts' (shiftArgs4 c as) :~: shiftArgs4 c (substParamsArgs4 d ts as)
substParamsShiftCompArgs4 _ _ _ _ _ [] _ = Refl
substParamsShiftCompArgs4 c d le ts ts' (a : as) si = case substParamsShiftCompArg4 c d le ts ts' a si of
    Refl -> case substParamsShiftCompArgs4 c d le ts ts' as si of Refl -> Refl

substParamsShiftCompDTy ::
    foreach (c :: Nat) (d :: Nat) ->
    LE c d ->
    foreach (ts :: List Arg) (ts' :: List Arg) (t :: Ty) ->
    ShiftIns c ts ts' ->
    substParamsD (Succ d) ts' (shiftTy c t) :~: shiftTy c (substParamsD d ts t)
substParamsShiftCompDTy c d le ts ts' t si =
    toDescTyInj
        (substParamsD (Succ d) ts' (shiftTy c t))
        (shiftTy c (substParamsD d ts t))
        ( case toSubstParamsDTy (Succ d) ts' (shiftTy c t) of
            Refl -> case toShiftTy c t of
                Refl -> case toShiftTy c (substParamsD d ts t) of
                    Refl -> case toSubstParamsDTy d ts t of
                        Refl -> substParamsShiftCompTm4 c d le ts ts' (toDescTy t) si
        )

substParamsShiftCompDCo ::
    foreach (c :: Nat) (d :: Nat) ->
    LE c d ->
    foreach (ts :: List Arg) (ts' :: List Arg) (t :: Co) ->
    ShiftIns c ts ts' ->
    substParamsCoD (Succ d) ts' (shiftCo c t) :~: shiftCo c (substParamsCoD d ts t)
substParamsShiftCompDCo c d le ts ts' t si =
    toDescCoInj
        (substParamsCoD (Succ d) ts' (shiftCo c t))
        (shiftCo c (substParamsCoD d ts t))
        ( case toSubstParamsDCo (Succ d) ts' (shiftCo c t) of
            Refl -> case toShiftCo c t of
                Refl -> case toShiftCo c (substParamsCoD d ts t) of
                    Refl -> case toSubstParamsDCo d ts t of
                        Refl -> substParamsShiftCompTm4 c d le ts ts' (toDescCo t) si
        )

substParamsShiftCompDArg ::
    foreach (c :: Nat) (d :: Nat) ->
    LE c d ->
    foreach (ts :: List Arg) (ts' :: List Arg) (t :: Arg) ->
    ShiftIns c ts ts' ->
    substParamsArgD (Succ d) ts' (shiftArg c t) :~: shiftArg c (substParamsArgD d ts t)
substParamsShiftCompDArg c d le ts ts' (ArgTy a) si = case substParamsShiftCompDTy c d le ts ts' a si of Refl -> Refl
substParamsShiftCompDArg c d le ts ts' (ArgCo a) si = case substParamsShiftCompDCo c d le ts ts' a si of Refl -> Refl

substParamsShiftCompDArgs ::
    foreach (c :: Nat) (d :: Nat) ->
    LE c d ->
    foreach (ts :: List Arg) (ts' :: List Arg) (t :: List Arg) ->
    ShiftIns c ts ts' ->
    substParamsArgsD (Succ d) ts' (shiftArgs c t) :~: shiftArgs c (substParamsArgsD d ts t)
substParamsShiftCompDArgs _ _ _ _ _ [] _ = Refl
substParamsShiftCompDArgs c d le ts ts' (a : as) si = case substParamsShiftCompDArg c d le ts ts' a si of
    Refl -> case substParamsShiftCompDArgs c d le ts ts' as si of Refl -> Refl

-- | Generic 'substParamsComp' at a variable.
substParamsCompVar4 ::
    foreach (v :: VarSort) (d :: Nat) (ts :: List Arg) (us :: List Arg) (x :: Nat) ->
    substParamsTm4 d ts (substParamsVar4 v d us x) :~: substParamsVar4 v d (substParamsArgsD d ts us) x
substParamsCompVar4 VTy d ts us x = case toSubstParamsDTy d ts (argTy (argAt us x)) of
    Refl -> case substParamsArgTyAt d ts us x of Refl -> Refl
substParamsCompVar4 VCo d ts us x = case toSubstParamsDCo d ts (coVarBelow d us x) of
    Refl -> case coVarBelowIdem d ts us x of Refl -> Refl
substParamsCompVar4 VRCo d ts us x = case toSubstParamsDRCo d ts (rcoVarBelow d us x) of
    Refl -> case rcoVarBelowIdem d ts us x of Refl -> Refl
substParamsCompVar4 VEx d ts us x = case toSubstParamsDE d ts (unreflect (argTy (argAt us x))) of
    Refl -> case substParamsUnreflectD d ts (argTy (argAt us x)) of
        Refl -> case substParamsArgTyAt d ts us x of Refl -> Refl

substParamsCompTm4 ::
    foreach (d :: Nat) (ts :: List Arg) (us :: List Arg) (t :: Tm4 SynTag) ->
    substParamsTm4 d ts (substParamsTm4 d us t) :~: substParamsTm4 d (substParamsArgsD d ts us) t
substParamsCompTm4 d ts us (DVar v x) = substParamsCompVar4 v d ts us x
substParamsCompTm4 d ts us (DCon _ as) = case substParamsCompArgs4 d ts us as of Refl -> Refl

substParamsCompTms4 ::
    foreach (d :: Nat) (ts :: List Arg) (us :: List Arg) (vs :: List (Tm4 SynTag)) ->
    substParamsTms4 d ts (substParamsTms4 d us vs) :~: substParamsTms4 d (substParamsArgsD d ts us) vs
substParamsCompTms4 _ _ _ [] = Refl
substParamsCompTms4 d ts us (t : vs) = case substParamsCompTm4 d ts us t of
    Refl -> case substParamsCompTms4 d ts us vs of Refl -> Refl

substParamsCompArg4 ::
    foreach (d :: Nat) (ts :: List Arg) (us :: List Arg) (a :: Arg4 SynTag) ->
    substParamsArg4 d ts (substParamsArg4 d us a) :~: substParamsArg4 d (substParamsArgsD d ts us) a
substParamsCompArg4 d ts us (AOne t) = case substParamsCompTm4 d ts us t of Refl -> Refl
substParamsCompArg4 d ts us (AMany vs) = case substParamsCompTms4 d ts us vs of Refl -> Refl
substParamsCompArg4 d ts us (AUnder a) =
    case substParamsCompArg4 (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero us) a of
        Refl -> case substParamsShiftCompDArgs Zero d LEZero ts (ArgTy (TVar Zero) : shiftArgs Zero ts) us SIZ of
            Refl -> Refl

substParamsCompArgs4 ::
    foreach (d :: Nat) (ts :: List Arg) (us :: List Arg) (as :: List (Arg4 SynTag)) ->
    substParamsArgs4 d ts (substParamsArgs4 d us as) :~: substParamsArgs4 d (substParamsArgsD d ts us) as
substParamsCompArgs4 _ _ _ [] = Refl
substParamsCompArgs4 d ts us (a : as) = case substParamsCompArg4 d ts us a of
    Refl -> case substParamsCompArgs4 d ts us as of Refl -> Refl

-- | Composition of parameter substitutions on 'Kind'.
substParamsKindComp ::
    foreach (ts :: List Arg) (us :: List Arg) (k :: Kind) ->
    substParamsKindD Zero ts (substParamsKindD Zero us k) :~: substParamsKindD Zero (substParamsArgsD Zero ts us) k
substParamsKindComp ts us k =
    toDescKInj
        (substParamsKindD Zero ts (substParamsKindD Zero us k))
        (substParamsKindD Zero (substParamsArgsD Zero ts us) k)
        ( case toSubstParamsDK Zero ts (substParamsKindD Zero us k) of
            Refl -> case toSubstParamsDK Zero us k of
                Refl -> case toSubstParamsDK Zero (substParamsArgsD Zero ts us) k of
                    Refl -> substParamsCompTm4 Zero ts us (toDescK k)
        )

-- | Composition of parameter substitutions on 'Ty'.
substParamsComp ::
    foreach (ts :: List Arg) (us :: List Arg) (f :: Ty) ->
    substParamsD Zero ts (substParamsD Zero us f) :~: substParamsD Zero (substParamsArgsD Zero ts us) f
substParamsComp ts us f =
    toDescTyInj
        (substParamsD Zero ts (substParamsD Zero us f))
        (substParamsD Zero (substParamsArgsD Zero ts us) f)
        ( case toSubstParamsDTy Zero ts (substParamsD Zero us f) of
            Refl -> case toSubstParamsDTy Zero us f of
                Refl -> case toSubstParamsDTy Zero (substParamsArgsD Zero ts us) f of
                    Refl -> substParamsCompTm4 Zero ts us (toDescTy f)
        )

-- | Composition of parameter substitutions on 'List Ty'.
substParamsListComp ::
    foreach (ts :: List Arg) (us :: List Arg) (vs :: List Ty) ->
    substParamsListD Zero ts (substParamsListD Zero us vs) :~: substParamsListD Zero (substParamsArgsD Zero ts us) vs
substParamsListComp ts us vs =
    toDescTysInj
        (substParamsListD Zero ts (substParamsListD Zero us vs))
        (substParamsListD Zero (substParamsArgsD Zero ts us) vs)
        ( case toSubstParamsDTys Zero ts (substParamsListD Zero us vs) of
            Refl -> case toSubstParamsDTys Zero us vs of
                Refl -> case toSubstParamsDTys Zero (substParamsArgsD Zero ts us) vs of
                    Refl -> substParamsCompTms4 Zero ts us (toDescTys vs)
        )

-- | Generic bound witnessing that every free variable in a 'Tm4' is below @n@.
type BoundedTm4 :: Nat -> Tm4 SynTag -> Type
data BoundedTm4 n t where
    BVar4 :: LTNat x n -> BoundedTm4 n (DVar v x)
    BCon4 :: BoundedArgs4 n as -> BoundedTm4 n (DCon tag as)

type BoundedTms4 :: Nat -> List (Tm4 SynTag) -> Type
data BoundedTms4 n ts where
    BTmsNil4 :: BoundedTms4 n []
    BTmsCons4 :: BoundedTm4 n t -> BoundedTms4 n ts -> BoundedTms4 n (t : ts)

type BoundedArg4 :: Nat -> Arg4 SynTag -> Type
data BoundedArg4 n a where
    BOne4 :: BoundedTm4 n t -> BoundedArg4 n (AOne t)
    BMany4 :: BoundedTms4 n ts -> BoundedArg4 n (AMany ts)
    BUnder4 :: BoundedArg4 (Succ n) a -> BoundedArg4 n (AUnder a)

type BoundedArgs4 :: Nat -> List (Arg4 SynTag) -> Type
data BoundedArgs4 n as where
    BArgsNil4 :: BoundedArgs4 n []
    BArgsCons4 :: BoundedArg4 n a -> BoundedArgs4 n as -> BoundedArgs4 n (a : as)

iterDistCon4 ::
    foreach (d :: Nat) (ts :: List Arg) (tag :: SynTag) (as :: List (Arg4 SynTag)) ->
    iterSubstTm4 d ts (DCon tag as) :~: DCon tag (iterSubstArgs4 d ts as)
iterDistCon4 _ [] _ _ = Refl
iterDistCon4 d (_ : ts) tag as = case iterDistCon4 (Succ d) ts tag as of Refl -> Refl

iterDistNil4 :: foreach (d :: Nat) (ts :: List Arg) -> iterSubstTms4 d ts [] :~: []
iterDistNil4 _ [] = Refl
iterDistNil4 d (_ : ts) = case iterDistNil4 (Succ d) ts of Refl -> Refl

iterDistCons4 ::
    foreach (d :: Nat) (ts :: List Arg) (t :: Tm4 SynTag) (us :: List (Tm4 SynTag)) ->
    iterSubstTms4 d ts (t : us) :~: iterSubstTm4 d ts t : iterSubstTms4 d ts us
iterDistCons4 _ [] _ _ = Refl
iterDistCons4 d (_ : ts) t us = case iterDistCons4 (Succ d) ts t us of Refl -> Refl

iterDistOne4 ::
    foreach (d :: Nat) (ts :: List Arg) (t :: Tm4 SynTag) ->
    iterSubstArg4 d ts (AOne t) :~: AOne (iterSubstTm4 d ts t)
iterDistOne4 _ [] _ = Refl
iterDistOne4 d (_ : ts) t = case iterDistOne4 (Succ d) ts t of Refl -> Refl

iterDistMany4 ::
    foreach (d :: Nat) (ts :: List Arg) (us :: List (Tm4 SynTag)) ->
    iterSubstArg4 d ts (AMany us) :~: AMany (iterSubstTms4 d ts us)
iterDistMany4 _ [] _ = Refl
iterDistMany4 d (_ : ts) us = case iterDistMany4 (Succ d) ts us of Refl -> Refl

iterDistUnder4 ::
    foreach (d :: Nat) (ts :: List Arg) (a :: Arg4 SynTag) ->
    iterSubstArg4 d ts (AUnder a) :~: AUnder (iterSubstArg4 (Succ d) ts a)
iterDistUnder4 _ [] _ = Refl
iterDistUnder4 d (_ : ts) a = case iterDistUnder4 (Succ d) ts a of Refl -> Refl

iterDistArgsNil4 :: foreach (d :: Nat) (ts :: List Arg) -> iterSubstArgs4 d ts [] :~: []
iterDistArgsNil4 _ [] = Refl
iterDistArgsNil4 d (_ : ts) = case iterDistArgsNil4 (Succ d) ts of Refl -> Refl

iterDistArgsCons4 ::
    foreach (d :: Nat) (ts :: List Arg) (a :: Arg4 SynTag) (as :: List (Arg4 SynTag)) ->
    iterSubstArgs4 d ts (a : as) :~: iterSubstArg4 d ts a : iterSubstArgs4 d ts as
iterDistArgsCons4 _ [] _ _ = Refl
iterDistArgsCons4 d (_ : ts) a as = case iterDistArgsCons4 (Succ d) ts a as of Refl -> Refl

substParamsEqIterVar4 ::
    foreach (v :: VarSort) (d :: Nat) (ts :: List Arg) (x :: Nat) ->
    AllCanonArgs ts ->
    LTNat x (addNat d (lenArgs ts)) ->
    substParamsVar4 v d (idVarsPrefix d ts) x :~: iterSubstTm4 d ts (DVar v x)
substParamsEqIterVar4 VTy d ts x ac lt = case toIterSubstTy d ts (TVar x) of
    Refl -> case substParamsEqIterVar d ts x ac lt of Refl -> Refl
substParamsEqIterVar4 VCo d ts x _ lt = case toIterSubstCo d ts (CoVar x) of
    Refl -> case substParamsEqIterCoVar d ts x lt of Refl -> Refl
substParamsEqIterVar4 VRCo d ts x _ lt = case toIterSubstRCo d ts (RCoVar x) of
    Refl -> case substParamsEqIterRCoVar d ts x lt of Refl -> Refl
substParamsEqIterVar4 VEx d ts x _ lt = case toIterSubstE d ts (EVar x) of
    Refl -> case substParamsEqIterEVar d ts x lt of Refl -> Refl

substParamsEqIterTm4 ::
    foreach (d :: Nat) (ts :: List Arg) (t :: Tm4 SynTag) ->
    AllCanonArgs ts ->
    BoundedTm4 (addNat d (lenArgs ts)) t ->
    substParamsTm4 d (idVarsPrefix d ts) t :~: iterSubstTm4 d ts t
substParamsEqIterTm4 d ts (DVar v x) ac (BVar4 lt) = substParamsEqIterVar4 v d ts x ac lt
substParamsEqIterTm4 d ts (DCon tag as) ac (BCon4 bas) =
    case substParamsEqIterArgs4 d ts as ac bas of
        Refl -> case iterDistCon4 d ts tag as of Refl -> Refl

substParamsEqIterTms4 ::
    foreach (d :: Nat) (ts :: List Arg) (us :: List (Tm4 SynTag)) ->
    AllCanonArgs ts ->
    BoundedTms4 (addNat d (lenArgs ts)) us ->
    substParamsTms4 d (idVarsPrefix d ts) us :~: iterSubstTms4 d ts us
substParamsEqIterTms4 d ts [] _ BTmsNil4 = case iterDistNil4 d ts of Refl -> Refl
substParamsEqIterTms4 d ts (t : us) ac (BTmsCons4 bt bus) =
    case substParamsEqIterTm4 d ts t ac bt of
        Refl -> case substParamsEqIterTms4 d ts us ac bus of
            Refl -> case iterDistCons4 d ts t us of Refl -> Refl

substParamsEqIterArg4 ::
    foreach (d :: Nat) (ts :: List Arg) (a :: Arg4 SynTag) ->
    AllCanonArgs ts ->
    BoundedArg4 (addNat d (lenArgs ts)) a ->
    substParamsArg4 d (idVarsPrefix d ts) a :~: iterSubstArg4 d ts a
substParamsEqIterArg4 d ts (AOne t) ac (BOne4 bt) =
    case substParamsEqIterTm4 d ts t ac bt of
        Refl -> case iterDistOne4 d ts t of Refl -> Refl
substParamsEqIterArg4 d ts (AMany us) ac (BMany4 bus) =
    case substParamsEqIterTms4 d ts us ac bus of
        Refl -> case iterDistMany4 d ts us of Refl -> Refl
substParamsEqIterArg4 d ts (AUnder a) ac (BUnder4 ba) =
    case substParamsEqIterArg4 (Succ d) ts a ac ba of
        Refl -> case iterDistUnder4 d ts a of Refl -> Refl

substParamsEqIterArgs4 ::
    foreach (d :: Nat) (ts :: List Arg) (as :: List (Arg4 SynTag)) ->
    AllCanonArgs ts ->
    BoundedArgs4 (addNat d (lenArgs ts)) as ->
    substParamsArgs4 d (idVarsPrefix d ts) as :~: iterSubstArgs4 d ts as
substParamsEqIterArgs4 d ts [] _ BArgsNil4 = case iterDistArgsNil4 d ts of Refl -> Refl
substParamsEqIterArgs4 d ts (a : as) ac (BArgsCons4 ba bas) =
    case substParamsEqIterArg4 d ts a ac ba of
        Refl -> case substParamsEqIterArgs4 d ts as ac bas of
            Refl -> case iterDistArgsCons4 d ts a as of Refl -> Refl

indexedBoundedK :: foreach (n :: Nat) (t :: I.Kind (I.Bounds n n)) -> BoundedTm4 n (toDescK (I.forgetK t))
indexedBoundedK _ I.KType = BCon4 (BArgsNil4)
indexedBoundedK _ (I.KUnboxed _) = BCon4 (BArgsNil4)
indexedBoundedK n (I.KTy a0) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsNil4))
indexedBoundedK n (I.KFun a0 a1 a2) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsCons4 (BOne4 (indexedBoundedK n a1)) (BArgsCons4 (BUnder4 (BOne4 (indexedBoundedK (Succ n) a2))) (BArgsNil4))))

indexedBoundedTy :: foreach (n :: Nat) (t :: I.Ty (I.Bounds n n)) -> BoundedTm4 n (toDescTy (I.forgetTy t))
indexedBoundedTy _ (I.TVar i) = BVar4 (I.finiteBound i)
indexedBoundedTy _ I.TMatchability = BCon4 (BArgsNil4)
indexedBoundedTy n (I.THidden a0) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedE n a0)) (BArgsNil4))
indexedBoundedTy n (I.TArr a0 a1 a2) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsCons4 (BOne4 (indexedBoundedTy n a1)) (BArgsCons4 (BOne4 (indexedBoundedTy n a2)) (BArgsNil4))))
indexedBoundedTy n (I.TAll a0 a1 a2) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsCons4 (BOne4 (indexedBoundedK n a1)) (BArgsCons4 (BUnder4 (BOne4 (indexedBoundedTy (Succ n) a2))) (BArgsNil4))))
indexedBoundedTy n (I.TExists _ a1 a2) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedK n a1)) (BArgsCons4 (BUnder4 (BOne4 (indexedBoundedTy (Succ n) a2))) (BArgsNil4)))
indexedBoundedTy n (I.TPi _ a1 a2) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a1)) (BArgsCons4 (BUnder4 (BOne4 (indexedBoundedTy (Succ n) a2))) (BArgsNil4)))
indexedBoundedTy n (I.TCoArr a0 a1 a2) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsCons4 (BOne4 (indexedBoundedTy n a1)) (BArgsCons4 (BUnder4 (BOne4 (indexedBoundedTy (Succ n) a2))) (BArgsNil4))))
indexedBoundedTy n (I.TCoArrR a0 a1 a2) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsCons4 (BOne4 (indexedBoundedTy n a1)) (BArgsCons4 (BUnder4 (BOne4 (indexedBoundedTy (Succ n) a2))) (BArgsNil4))))
indexedBoundedTy _ (I.TCon _) = BCon4 (BArgsNil4)
indexedBoundedTy n (I.TFam _ a1) = BCon4 (BArgsCons4 (BMany4 (indexedBoundedTys n a1)) (BArgsNil4))
indexedBoundedTy _ (I.TPrim _) = BCon4 (BArgsNil4)
indexedBoundedTy n (I.TApp a0 a1) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsCons4 (BOne4 (indexedBoundedTy n a1)) (BArgsNil4)))
indexedBoundedTy n (I.TCast a0 a1) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsCons4 (BOne4 (indexedBoundedRCo n a1)) (BArgsNil4)))
indexedBoundedTy n (I.TCo a0) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedCo n a0)) (BArgsNil4))
indexedBoundedTy n (I.TPro _ _ a2 a3) = BCon4 (BArgsCons4 (BMany4 (indexedBoundedTys n a2)) (BArgsCons4 (BMany4 (indexedBoundedTys n a3)) (BArgsNil4)))
indexedBoundedTy n (I.TTm a0) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedE n a0)) (BArgsNil4))

indexedBoundedTys :: foreach (n :: Nat) (ts :: List (I.Ty (I.Bounds n n))) -> BoundedTms4 n (toDescTys (I.forgetTys ts))
indexedBoundedTys _ [] = BTmsNil4
indexedBoundedTys n (a : as) = BTmsCons4 (indexedBoundedTy n a) (indexedBoundedTys n as)

indexedBoundedCo :: foreach (n :: Nat) (t :: I.Co (I.Bounds n n)) -> BoundedTm4 n (toDescCo (I.forgetCo t))
indexedBoundedCo _ (I.CoVar i) = BVar4 (I.finiteBound i)
indexedBoundedCo n (I.CoRefl a0) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsNil4))
indexedBoundedCo n (I.CoSym a0) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedCo n a0)) (BArgsNil4))
indexedBoundedCo n (I.CoTrans a0 a1) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedCo n a0)) (BArgsCons4 (BOne4 (indexedBoundedCo n a1)) (BArgsNil4)))
indexedBoundedCo n (I.CoCon _ a1) = BCon4 (BArgsCons4 (BMany4 (indexedBoundedCos n a1)) (BArgsNil4))
indexedBoundedCo n (I.CoFamily _ _ a2 a3) = BCon4 (BArgsCons4 (BMany4 (indexedBoundedTys n a2)) (BArgsCons4 (BMany4 (indexedBoundedTys n a3)) (BArgsNil4)))
indexedBoundedCo n (I.CoFamilyCong _ a1) = BCon4 (BArgsCons4 (BMany4 (indexedBoundedCos n a1)) (BArgsNil4))
indexedBoundedCo n (I.CoApp a0 a1) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedCo n a0)) (BArgsCons4 (BOne4 (indexedBoundedCo n a1)) (BArgsNil4)))
indexedBoundedCo n (I.CoAppL a0) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedCo n a0)) (BArgsNil4))
indexedBoundedCo n (I.CoAppR a0) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedCo n a0)) (BArgsNil4))
indexedBoundedCo n (I.CoPro _ _ a2 a3) = BCon4 (BArgsCons4 (BMany4 (indexedBoundedTys n a2)) (BArgsCons4 (BMany4 (indexedBoundedCos n a3)) (BArgsNil4)))
indexedBoundedCo n (I.CoStep a0 a1) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedE n a0)) (BArgsCons4 (BOne4 (indexedBoundedE n a1)) (BArgsNil4)))
indexedBoundedCo n (I.CoNth _ a1) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedCo n a1)) (BArgsNil4))
indexedBoundedCo n (I.CoCall a0 a1) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedE n a0)) (BArgsCons4 (BMany4 (indexedBoundedCos n a1)) (BArgsNil4)))
indexedBoundedCo n (I.CoCase a0 a1 a2) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedCo n a0)) (BArgsCons4 (BOne4 (indexedBoundedCo n a1)) (BArgsCons4 (BMany4 (indexedBoundedCos n a2)) (BArgsNil4))))
indexedBoundedCo n (I.CoCaseR a0 a1 a2 a3 a4 a5) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedCo n a0)) (BArgsCons4 (BOne4 (indexedBoundedCo n a1)) (BArgsCons4 (BOne4 (indexedBoundedCo n a2)) (BArgsCons4 (BOne4 (indexedBoundedCo n a3)) (BArgsCons4 (BOne4 (indexedBoundedCo n a4)) (BArgsCons4 (BMany4 (indexedBoundedCos n a5)) (BArgsNil4)))))))
indexedBoundedCo n (I.CoFieldR _ _ a2 a3 a4 a5) = BCon4 (BArgsCons4 (BMany4 (indexedBoundedTys n a2)) (BArgsCons4 (BMany4 (indexedBoundedRArgs n a3)) (BArgsCons4 (BMany4 (indexedBoundedEs n a4)) (BArgsCons4 (BOne4 (indexedBoundedRCo n a5)) (BArgsNil4)))))
indexedBoundedCo n (I.CoCoArrL a0) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedRCo n a0)) (BArgsNil4))
indexedBoundedCo n (I.CoCoArrR a0) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedRCo n a0)) (BArgsNil4))
indexedBoundedCo n (I.CoAllDom a0) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedRCo n a0)) (BArgsNil4))
indexedBoundedCo n (I.CoArr a0 a1 a2) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsCons4 (BOne4 (indexedBoundedCo n a1)) (BArgsCons4 (BOne4 (indexedBoundedCo n a2)) (BArgsNil4))))
indexedBoundedCo n (I.CoAllIndexDom a0 a1 a2 a3) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsCons4 (BOne4 (indexedBoundedTy n a1)) (BArgsCons4 (BOne4 (indexedBoundedCo n a2)) (BArgsCons4 (BOne4 (indexedBoundedTy n a3)) (BArgsNil4)))))
indexedBoundedCo n (I.CoAllFunFlag a0 a1 a2 a3 a4) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsCons4 (BOne4 (indexedBoundedCo n a1)) (BArgsCons4 (BOne4 (indexedBoundedK n a2)) (BArgsCons4 (BUnder4 (BOne4 (indexedBoundedK (Succ n) a3))) (BArgsCons4 (BOne4 (indexedBoundedTy n a4)) (BArgsNil4))))))
indexedBoundedCo n (I.CoAllFunBody a0 a1 a2 a3 a4) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsCons4 (BOne4 (indexedBoundedCo n a1)) (BArgsCons4 (BOne4 (indexedBoundedK n a2)) (BArgsCons4 (BUnder4 (BOne4 (indexedBoundedK (Succ n) a3))) (BArgsCons4 (BUnder4 (BOne4 (indexedBoundedTy (Succ n) a4))) (BArgsNil4))))))
indexedBoundedCo n (I.CoAll a0 a1 a2) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsCons4 (BOne4 (indexedBoundedK n a1)) (BArgsCons4 (BUnder4 (BOne4 (indexedBoundedCo (Succ n) a2))) (BArgsNil4))))
indexedBoundedCo n (I.CoExists _ a1) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedCo n a1)) (BArgsNil4))
indexedBoundedCo n (I.CoPi _ _ a2 a3) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a2)) (BArgsCons4 (BUnder4 (BOne4 (indexedBoundedCo (Succ n) a3))) (BArgsNil4)))
indexedBoundedCo n (I.CoPiD _ _ a2 a3) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedCo n a2)) (BArgsCons4 (BUnder4 (BOne4 (indexedBoundedCo (Succ n) a3))) (BArgsNil4)))
indexedBoundedCo n (I.CoPiDom a0) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedCo n a0)) (BArgsNil4))
indexedBoundedCo n (I.CoDom a0) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedCo n a0)) (BArgsNil4))
indexedBoundedCo n (I.CoCod a0) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedCo n a0)) (BArgsNil4))
indexedBoundedCo n (I.CoInst a0 a1) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedCo n a0)) (BArgsCons4 (BOne4 (indexedBoundedCo n a1)) (BArgsNil4)))
indexedBoundedCo n (I.CoInstR a0 a1) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedCo n a0)) (BArgsCons4 (BOne4 (indexedBoundedCo n a1)) (BArgsNil4)))
indexedBoundedCo n (I.CoCoInst a0 a1 a2) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedCo n a0)) (BArgsCons4 (BOne4 (indexedBoundedCo n a1)) (BArgsCons4 (BOne4 (indexedBoundedCo n a2)) (BArgsNil4))))
indexedBoundedCo n (I.CoGRefl a0 a1) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsCons4 (BOne4 (indexedBoundedCo n a1)) (BArgsNil4)))
indexedBoundedCo n (I.CoGReflFun a0 a1) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsCons4 (BOne4 (indexedBoundedRCo n a1)) (BArgsNil4)))

indexedBoundedCos :: foreach (n :: Nat) (ts :: List (I.Co (I.Bounds n n))) -> BoundedTms4 n (toDescCos (I.forgetCos ts))
indexedBoundedCos _ [] = BTmsNil4
indexedBoundedCos n (a : as) = BTmsCons4 (indexedBoundedCo n a) (indexedBoundedCos n as)

indexedBoundedRCo :: foreach (n :: Nat) (t :: I.RCo (I.Bounds n n)) -> BoundedTm4 n (toDescRCo (I.forgetRCo t))
indexedBoundedRCo _ (I.RCoVar i) = BVar4 (I.finiteBound i)
indexedBoundedRCo n (I.RCoRefl a0) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsNil4))
indexedBoundedRCo n (I.RCoReplay a0 a1 a2 a3) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsCons4 (BOne4 (indexedBoundedTy n a1)) (BArgsCons4 (BOne4 (indexedBoundedE n a2)) (BArgsCons4 (BOne4 (indexedBoundedE n a3)) (BArgsNil4)))))
indexedBoundedRCo n (I.RCoPackPush a0 a1 a2 a3) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsCons4 (BOne4 (indexedBoundedTy n a1)) (BArgsCons4 (BOne4 (indexedBoundedE n a2)) (BArgsCons4 (BOne4 (indexedBoundedRCo n a3)) (BArgsNil4)))))
indexedBoundedRCo n (I.RCoSym a0) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedRCo n a0)) (BArgsNil4))
indexedBoundedRCo n (I.RCoTrans a0 a1) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedRCo n a0)) (BArgsCons4 (BOne4 (indexedBoundedRCo n a1)) (BArgsNil4)))
indexedBoundedRCo n (I.RCoSub a0) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedCo n a0)) (BArgsNil4))
indexedBoundedRCo n (I.RCoNew _ a1) = BCon4 (BArgsCons4 (BMany4 (indexedBoundedTys n a1)) (BArgsNil4))
indexedBoundedRCo n (I.RCoArr a0 a1 a2) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsCons4 (BOne4 (indexedBoundedRCo n a1)) (BArgsCons4 (BOne4 (indexedBoundedRCo n a2)) (BArgsNil4))))
indexedBoundedRCo n (I.RCoAll a0 a1 a2) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsCons4 (BOne4 (indexedBoundedK n a1)) (BArgsCons4 (BUnder4 (BOne4 (indexedBoundedRCo (Succ n) a2))) (BArgsNil4))))
indexedBoundedRCo n (I.RCoExists _ a1) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedRCo n a1)) (BArgsNil4))
indexedBoundedRCo n (I.RCoPi _ _ a2 a3) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a2)) (BArgsCons4 (BUnder4 (BOne4 (indexedBoundedRCo (Succ n) a3))) (BArgsNil4)))
indexedBoundedRCo n (I.RCoPiD _ _ a2 a3) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedCo n a2)) (BArgsCons4 (BUnder4 (BOne4 (indexedBoundedRCo (Succ n) a3))) (BArgsNil4)))
indexedBoundedRCo n (I.RCoCon _ a1) = BCon4 (BArgsCons4 (BMany4 (indexedBoundedRArgs n a1)) (BArgsNil4))
indexedBoundedRCo n (I.RCoApp a0 a1) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedRCo n a0)) (BArgsCons4 (BOne4 (indexedBoundedCo n a1)) (BArgsNil4)))
indexedBoundedRCo n (I.RCoDom a0) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedRCo n a0)) (BArgsNil4))
indexedBoundedRCo n (I.RCoCod a0) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedRCo n a0)) (BArgsNil4))
indexedBoundedRCo n (I.RCoInst a0 a1) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedRCo n a0)) (BArgsCons4 (BOne4 (indexedBoundedTy n a1)) (BArgsNil4)))
indexedBoundedRCo n (I.RCoInstK a0 a1) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedRCo n a0)) (BArgsCons4 (BOne4 (indexedBoundedTy n a1)) (BArgsNil4)))
indexedBoundedRCo n (I.RCoInstArr a0 a1) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedRCo n a0)) (BArgsCons4 (BOne4 (indexedBoundedTy n a1)) (BArgsNil4)))
indexedBoundedRCo n (I.RCoFunDom a0) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedRCo n a0)) (BArgsNil4))
indexedBoundedRCo n (I.RCoFunInst a0 a1) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedRCo n a0)) (BArgsCons4 (BOne4 (indexedBoundedE n a1)) (BArgsNil4)))
indexedBoundedRCo n (I.RCoPiDom a0) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedRCo n a0)) (BArgsNil4))
indexedBoundedRCo n (I.RCoInstR a0 a1) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedRCo n a0)) (BArgsCons4 (BOne4 (indexedBoundedE n a1)) (BArgsNil4)))
indexedBoundedRCo n (I.RCoCoInst a0 a1) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedRCo n a0)) (BArgsCons4 (BOne4 (indexedBoundedCo n a1)) (BArgsNil4)))
indexedBoundedRCo n (I.RCoRCoArrL a0) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedRCo n a0)) (BArgsNil4))
indexedBoundedRCo n (I.RCoRCoArrR a0) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedRCo n a0)) (BArgsNil4))
indexedBoundedRCo n (I.RCoRCoInst a0 a1) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedRCo n a0)) (BArgsCons4 (BOne4 (indexedBoundedRCo n a1)) (BArgsNil4)))
indexedBoundedRCo n (I.RCoField _ _ a2 a3 a4 a5) = BCon4 (BArgsCons4 (BMany4 (indexedBoundedTys n a2)) (BArgsCons4 (BMany4 (indexedBoundedRArgs n a3)) (BArgsCons4 (BMany4 (indexedBoundedEs n a4)) (BArgsCons4 (BOne4 (indexedBoundedRCo n a5)) (BArgsNil4)))))

indexedBoundedRArg :: foreach (n :: Nat) (t :: I.RArg (I.Bounds n n)) -> BoundedTm4 n (toDescRArg (I.forgetRArg t))
indexedBoundedRArg n (I.RANom a0) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedCo n a0)) (BArgsNil4))
indexedBoundedRArg n (I.RARep a0) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedRCo n a0)) (BArgsNil4))
indexedBoundedRArg n (I.RAPhant a0 a1) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsCons4 (BOne4 (indexedBoundedTy n a1)) (BArgsNil4)))

indexedBoundedRArgs :: foreach (n :: Nat) (ts :: List (I.RArg (I.Bounds n n))) -> BoundedTms4 n (toDescRArgs (I.forgetRArgs ts))
indexedBoundedRArgs _ [] = BTmsNil4
indexedBoundedRArgs n (a : as) = BTmsCons4 (indexedBoundedRArg n a) (indexedBoundedRArgs n as)

indexedBoundedE :: foreach (n :: Nat) (t :: I.Expr (I.Bounds n n)) -> BoundedTm4 n (toDescE (I.forgetE t))
indexedBoundedE _ (I.EVar i) = BVar4 (I.finiteBound i)
indexedBoundedE _ (I.EMatch _) = BCon4 (BArgsNil4)
indexedBoundedE n (I.ELam a0 a1) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsCons4 (BUnder4 (BOne4 (indexedBoundedE (Succ n) a1))) (BArgsNil4)))
indexedBoundedE n (I.ELamR _ a1 a2) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a1)) (BArgsCons4 (BUnder4 (BOne4 (indexedBoundedE (Succ n) a2))) (BArgsNil4)))
indexedBoundedE n (I.EApp a0 a1) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedE n a0)) (BArgsCons4 (BOne4 (indexedBoundedE n a1)) (BArgsNil4)))
indexedBoundedE n (I.ETLam a0 a1) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedK n a0)) (BArgsCons4 (BUnder4 (BOne4 (indexedBoundedE (Succ n) a1))) (BArgsNil4)))
indexedBoundedE n (I.ETApp a0 a1) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedE n a0)) (BArgsCons4 (BOne4 (indexedBoundedTy n a1)) (BArgsNil4)))
indexedBoundedE n (I.ECoLam a0 a1 a2) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsCons4 (BOne4 (indexedBoundedTy n a1)) (BArgsCons4 (BUnder4 (BOne4 (indexedBoundedE (Succ n) a2))) (BArgsNil4))))
indexedBoundedE n (I.ECoLamR a0 a1 a2) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsCons4 (BOne4 (indexedBoundedTy n a1)) (BArgsCons4 (BUnder4 (BOne4 (indexedBoundedE (Succ n) a2))) (BArgsNil4))))
indexedBoundedE n (I.EPack a0 a1 a2) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsCons4 (BOne4 (indexedBoundedTy n a1)) (BArgsCons4 (BOne4 (indexedBoundedE n a2)) (BArgsNil4))))
indexedBoundedE n (I.EUnpack a0 a1 a2 a3) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsCons4 (BOne4 (indexedBoundedE n a1)) (BArgsCons4 (BOne4 (indexedBoundedTy n a2)) (BArgsCons4 (BUnder4 (BUnder4 (BOne4 (indexedBoundedE (Succ (Succ n)) a3)))) (BArgsNil4)))))
indexedBoundedE n (I.EObservedCase a0 a1 a2 a3 a4) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsCons4 (BOne4 (indexedBoundedE n a1)) (BArgsCons4 (BOne4 (indexedBoundedE n a2)) (BArgsCons4 (BOne4 (indexedBoundedTy n a3)) (BArgsCons4 (BUnder4 (BUnder4 (BMany4 (indexedBoundedEs (Succ (Succ n)) a4)))) (BArgsNil4))))))
indexedBoundedE n (I.EObservedField a0 a1 a2) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsCons4 (BOne4 (indexedBoundedE n a1)) (BArgsCons4 (BOne4 (indexedBoundedE n a2)) (BArgsNil4))))
indexedBoundedE n (I.EPrivateField a0 a1 a2) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsCons4 (BOne4 (indexedBoundedE n a1)) (BArgsCons4 (BOne4 (indexedBoundedE n a2)) (BArgsNil4))))
indexedBoundedE n (I.EUnpackNested a0 a1 a2 a3) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsCons4 (BOne4 (indexedBoundedE n a1)) (BArgsCons4 (BOne4 (indexedBoundedTy n a2)) (BArgsCons4 (BUnder4 (BUnder4 (BMany4 (indexedBoundedEs (Succ (Succ n)) a3)))) (BArgsNil4)))))
indexedBoundedE n (I.EUnpackCase a0 a1 a2 a3) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsCons4 (BOne4 (indexedBoundedE n a1)) (BArgsCons4 (BOne4 (indexedBoundedTy n a2)) (BArgsCons4 (BUnder4 (BMany4 (indexedBoundedEs (Succ n) a3))) (BArgsNil4)))))
indexedBoundedE n (I.EUnpackPack a0 a1 a2 a3) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsCons4 (BOne4 (indexedBoundedTy n a1)) (BArgsCons4 (BOne4 (indexedBoundedE n a2)) (BArgsCons4 (BUnder4 (BUnder4 (BOne4 (indexedBoundedE (Succ (Succ n)) a3)))) (BArgsNil4)))))
indexedBoundedE n (I.ECoApp a0 a1) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedE n a0)) (BArgsCons4 (BOne4 (indexedBoundedCo n a1)) (BArgsNil4)))
indexedBoundedE n (I.ECoAppR a0 a1) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedE n a0)) (BArgsCons4 (BOne4 (indexedBoundedRCo n a1)) (BArgsNil4)))
indexedBoundedE n (I.ECast a0 a1) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedE n a0)) (BArgsCons4 (BOne4 (indexedBoundedCo n a1)) (BArgsNil4)))
indexedBoundedE n (I.ECastR a0 a1) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedE n a0)) (BArgsCons4 (BOne4 (indexedBoundedRCo n a1)) (BArgsNil4)))
indexedBoundedE n (I.ECon _ _ a2 _ a4 a5 a6) = BCon4 (BArgsCons4 (BMany4 (indexedBoundedTys n a2)) (BArgsCons4 (BMany4 (indexedBoundedTys n a4)) (BArgsCons4 (BMany4 (indexedBoundedRArgs n a5)) (BArgsCons4 (BMany4 (indexedBoundedEs n a6)) (BArgsNil4)))))
indexedBoundedE n (I.ECaseLit a0 a1 _ a3 a4) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedE n a0)) (BArgsCons4 (BOne4 (indexedBoundedTy n a1)) (BArgsCons4 (BUnder4 (BMany4 (indexedBoundedEs (Succ n) a3))) (BArgsCons4 (BUnder4 (BOne4 (indexedBoundedE (Succ n) a4))) (BArgsNil4)))))
indexedBoundedE n (I.ECase a0 a1 a2) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedE n a0)) (BArgsCons4 (BOne4 (indexedBoundedTy n a1)) (BArgsCons4 (BMany4 (indexedBoundedEs n a2)) (BArgsNil4))))
indexedBoundedE n (I.ECaseMatch a0 a1 a2 a3) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedE n a0)) (BArgsCons4 (BOne4 (indexedBoundedTy n a1)) (BArgsCons4 (BOne4 (indexedBoundedE n a2)) (BArgsCons4 (BOne4 (indexedBoundedE n a3)) (BArgsNil4)))))
indexedBoundedE n (I.ECaseR a0 a1 a2 a3 a4) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsCons4 (BOne4 (indexedBoundedE n a1)) (BArgsCons4 (BOne4 (indexedBoundedCo n a2)) (BArgsCons4 (BOne4 (indexedBoundedTy n a3)) (BArgsCons4 (BMany4 (indexedBoundedEs n a4)) (BArgsNil4))))))
indexedBoundedE n (I.ELet a0 a1 a2) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsCons4 (BOne4 (indexedBoundedE n a1)) (BArgsCons4 (BUnder4 (BOne4 (indexedBoundedE (Succ n) a2))) (BArgsNil4))))
indexedBoundedE n (I.EFix a0 a1) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsCons4 (BUnder4 (BOne4 (indexedBoundedE (Succ n) a1))) (BArgsNil4)))
indexedBoundedE _ (I.ELit _) = BCon4 (BArgsNil4)
indexedBoundedE n (I.ETy a0) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsNil4))
indexedBoundedE n (I.EAbsurd a0 a1) = BCon4 (BArgsCons4 (BOne4 (indexedBoundedTy n a0)) (BArgsCons4 (BOne4 (indexedBoundedCo n a1)) (BArgsNil4)))

indexedBoundedEs :: foreach (n :: Nat) (ts :: List (I.Expr (I.Bounds n n))) -> BoundedTms4 n (toDescEs (I.forgetEs ts))
indexedBoundedEs _ [] = BTmsNil4
indexedBoundedEs n (a : as) = BTmsCons4 (indexedBoundedE n a) (indexedBoundedEs n as)

-- | Top-level equivalence of 'substParamsKindD' and 'iterSubstKind' on scoped kinds.
substParamsEqIterKind ::
    foreach (ts :: List Arg) (k :: Kind) ->
    AllCanonArgs ts ->
    I.ImageK (I.Bounds (lenArgs ts) (lenArgs ts)) k ->
    substParamsKindD Zero ts k :~: iterSubstKind Zero ts k
substParamsEqIterKind ts _ ac (I.ImageK (Is k) Refl) =
    toDescKInj
        (substParamsKindD Zero ts (I.forgetK k))
        (iterSubstKind Zero ts (I.forgetK k))
        ( case toSubstParamsDK Zero ts (I.forgetK k) of
            Refl -> case toIterSubstK Zero ts (I.forgetK k) of
                Refl -> substParamsEqIterTm4 Zero ts (toDescK (I.forgetK k)) ac (indexedBoundedK (lenArgs ts) k)
        )

-- | Top-level equivalence of 'substParamsD' and 'iterSubstTy' on scoped types.
substParamsEqIterTy ::
    foreach (ts :: List Arg) (t :: Ty) ->
    AllCanonArgs ts ->
    I.ImageTy (I.Bounds (lenArgs ts) (lenArgs ts)) t ->
    substParamsD Zero ts t :~: iterSubstTy Zero ts t
substParamsEqIterTy ts _ ac (I.ImageTy (Is t) Refl) =
    toDescTyInj
        (substParamsD Zero ts (I.forgetTy t))
        (iterSubstTy Zero ts (I.forgetTy t))
        ( case toSubstParamsDTy Zero ts (I.forgetTy t) of
            Refl -> case toIterSubstTy Zero ts (I.forgetTy t) of
                Refl -> substParamsEqIterTm4 Zero ts (toDescTy (I.forgetTy t)) ac (indexedBoundedTy (lenArgs ts) t)
        )
