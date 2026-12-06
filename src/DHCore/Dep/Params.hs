{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Commutation lemmas for parameter substitution ('substParamsD') across
all syntax categories, and equivalence with iterated single-variable
substitution ('iterSubstTy') on finite syntax ('DHCore.Dep.Indexed').

scripts/gen-dep.hs params generates this module from the table of
constructors.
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
import qualified DHCore.Dep.Indexed as I
import DHCore.Dep.Lemmas
import DHCore.Dep.Reflect (shiftCohEvidence (..), shiftCohRepl (..), shiftReflect (..))
import DHCore.Dep.Sig (Is (..))
import DHCore.Dep.Syntax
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

-- | Retained copy of a parameter environment.
type IsList :: List Arg -> Type
data IsList ts where
    IsList :: foreach (ts :: List Arg) -> IsList ts

-- | Extension of a parameter environment by shifting at @c@ and inserting @TVar c@.
type ShiftIns :: Nat -> List Arg -> List Arg -> Type
data ShiftIns c ts ts' where
    SIZ :: ShiftIns Zero ts (ArgTy (TVar Zero) : shiftArgs Zero ts)
    SIS ::
        IsList ts ->
        IsList ts' ->
        ShiftIns c ts ts' ->
        ShiftIns (Succ c) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts')

-- | Lookup law for 'ShiftIns'.
shiftInsArgAt ::
    foreach (c :: Nat) (ts :: List Arg) (ts' :: List Arg) (x :: Nat) ->
    ShiftIns c ts ts' ->
    argAt ts' (shiftVar c x) :~: shiftArg c (argAt ts x)
shiftInsArgAt Zero ts _ x SIZ = shiftArgAt Zero ts x
shiftInsArgAt (Succ _) _ _ Zero (SIS _ _ _) = Refl
shiftInsArgAt (Succ c) _ _ (Succ x) (SIS (IsList ts) (IsList ts') si) =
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

shiftParamsDK :: foreach (d :: Nat) (c :: Nat) (ts :: List Arg) (t :: Kind) -> shiftKind (addNat d c) (substParamsKindD d ts t) :~: substParamsKindD d (shiftArgs (addNat d c) ts) t
shiftParamsDK _ _ _ KType = Refl
shiftParamsDK _ _ _ (KUnboxed _) = Refl
shiftParamsDK d c ts (KTy a0) = case shiftParamsDTy d c ts a0 of
    Refl -> Refl
shiftParamsDK d c ts (KFun a0 a1 a2) = case shiftShiftArgs (LEZero :: LE Zero (addNat d c)) ts of
    Refl -> case shiftParamsDTy d c ts a0 of
        Refl -> case shiftParamsDK d c ts a1 of
            Refl -> case shiftParamsDK (Succ d) c (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of
                Refl -> Refl

shiftParamsDTy :: foreach (d :: Nat) (c :: Nat) (ts :: List Arg) (t :: Ty) -> shiftTy (addNat d c) (substParamsD d ts t) :~: substParamsD d (shiftArgs (addNat d c) ts) t
shiftParamsDTy d c ts (TVar x) = shiftArgTyAt (addNat d c) ts x
shiftParamsDTy _ _ _ TMatchability = Refl
shiftParamsDTy d c ts (THidden a0) = case shiftParamsDE d c ts a0 of
    Refl -> Refl
shiftParamsDTy d c ts (TArr a0 a1 a2) = case shiftParamsDTy d c ts a0 of
    Refl -> case shiftParamsDTy d c ts a1 of
        Refl -> case shiftParamsDTy d c ts a2 of
            Refl -> Refl
shiftParamsDTy d c ts (TAll a0 a1 a2) = case shiftShiftArgs (LEZero :: LE Zero (addNat d c)) ts of
    Refl -> case shiftParamsDTy d c ts a0 of
        Refl -> case shiftParamsDK d c ts a1 of
            Refl -> case shiftParamsDTy (Succ d) c (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of
                Refl -> Refl
shiftParamsDTy d c ts (TExists _ a1 a2) = case shiftShiftArgs (LEZero :: LE Zero (addNat d c)) ts of
    Refl -> case shiftParamsDK d c ts a1 of
        Refl -> case shiftParamsDTy (Succ d) c (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of
            Refl -> Refl
shiftParamsDTy d c ts (TPi _ a1 a2) = case shiftShiftArgs (LEZero :: LE Zero (addNat d c)) ts of
    Refl -> case shiftParamsDTy d c ts a1 of
        Refl -> case shiftParamsDTy (Succ d) c (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of
            Refl -> Refl
shiftParamsDTy d c ts (TCoArr a0 a1 a2) = case shiftShiftArgs (LEZero :: LE Zero (addNat d c)) ts of
    Refl -> case shiftParamsDTy d c ts a0 of
        Refl -> case shiftParamsDTy d c ts a1 of
            Refl -> case shiftParamsDTy (Succ d) c (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of
                Refl -> Refl
shiftParamsDTy d c ts (TCoArrR a0 a1 a2) = case shiftShiftArgs (LEZero :: LE Zero (addNat d c)) ts of
    Refl -> case shiftParamsDTy d c ts a0 of
        Refl -> case shiftParamsDTy d c ts a1 of
            Refl -> case shiftParamsDTy (Succ d) c (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of
                Refl -> Refl
shiftParamsDTy _ _ _ (TCon _) = Refl
shiftParamsDTy d c ts (TFam _ a1) = case shiftParamsDTys d c ts a1 of
    Refl -> Refl
shiftParamsDTy _ _ _ (TPrim _) = Refl
shiftParamsDTy d c ts (TApp a0 a1) = case shiftParamsDTy d c ts a0 of
    Refl -> case shiftParamsDTy d c ts a1 of
        Refl -> Refl
shiftParamsDTy d c ts (TCast a0 a1) = case shiftParamsDTy d c ts a0 of
    Refl -> case shiftParamsDRCo d c ts a1 of
        Refl -> Refl
shiftParamsDTy d c ts (TCo a0) = case shiftParamsDCo d c ts a0 of
    Refl -> Refl
shiftParamsDTy d c ts (TPro _ _ a2 a3) = case shiftParamsDTys d c ts a2 of
    Refl -> case shiftParamsDTys d c ts a3 of
        Refl -> Refl
shiftParamsDTy d c ts (TTm a0) = case shiftParamsDE d c ts a0 of
    Refl -> Refl

shiftParamsDTys :: foreach (d :: Nat) (c :: Nat) (ts :: List Arg) (t :: List Ty) -> shiftTys (addNat d c) (substParamsListD d ts t) :~: substParamsListD d (shiftArgs (addNat d c) ts) t
shiftParamsDTys _ _ _ [] = Refl
shiftParamsDTys d c ts (a : as) = case shiftParamsDTy d c ts a of
    Refl -> case shiftParamsDTys d c ts as of
        Refl -> Refl

shiftParamsDCo :: foreach (d :: Nat) (c :: Nat) (ts :: List Arg) (t :: Co) -> shiftCo (addNat d c) (substParamsCoD d ts t) :~: substParamsCoD d (shiftArgs (addNat d c) ts) t
shiftParamsDCo d c ts (CoVar x) = shiftCoVarBelow d c ts x
shiftParamsDCo d c ts (CoRefl a0) = case shiftParamsDTy d c ts a0 of
    Refl -> Refl
shiftParamsDCo d c ts (CoSym a0) = case shiftParamsDCo d c ts a0 of
    Refl -> Refl
shiftParamsDCo d c ts (CoTrans a0 a1) = case shiftParamsDCo d c ts a0 of
    Refl -> case shiftParamsDCo d c ts a1 of
        Refl -> Refl
shiftParamsDCo d c ts (CoCon _ a1) = case shiftParamsDCos d c ts a1 of
    Refl -> Refl
shiftParamsDCo d c ts (CoFamily _ _ a2 a3) = case shiftParamsDTys d c ts a2 of
    Refl -> case shiftParamsDTys d c ts a3 of
        Refl -> Refl
shiftParamsDCo d c ts (CoFamilyCong _ a1) = case shiftParamsDCos d c ts a1 of
    Refl -> Refl
shiftParamsDCo d c ts (CoApp a0 a1) = case shiftParamsDCo d c ts a0 of
    Refl -> case shiftParamsDCo d c ts a1 of
        Refl -> Refl
shiftParamsDCo d c ts (CoAppL a0) = case shiftParamsDCo d c ts a0 of
    Refl -> Refl
shiftParamsDCo d c ts (CoAppR a0) = case shiftParamsDCo d c ts a0 of
    Refl -> Refl
shiftParamsDCo d c ts (CoPro _ _ a2 a3) = case shiftParamsDTys d c ts a2 of
    Refl -> case shiftParamsDCos d c ts a3 of
        Refl -> Refl
shiftParamsDCo d c ts (CoStep a0 a1) = case shiftParamsDE d c ts a0 of
    Refl -> case shiftParamsDE d c ts a1 of
        Refl -> Refl
shiftParamsDCo d c ts (CoNth _ a1) = case shiftParamsDCo d c ts a1 of
    Refl -> Refl
shiftParamsDCo d c ts (CoField _ _ a2 a3 a4 a5) = case shiftParamsDTys d c ts a2 of
    Refl -> case shiftParamsDRArgs d c ts a3 of
        Refl -> case shiftParamsDEs d c ts a4 of
            Refl -> case shiftParamsDCo d c ts a5 of
                Refl -> Refl
shiftParamsDCo d c ts (CoCall a0 a1) = case shiftParamsDE d c ts a0 of
    Refl -> case shiftParamsDCos d c ts a1 of
        Refl -> Refl
shiftParamsDCo d c ts (CoCase a0 a1 a2) = case shiftParamsDCo d c ts a0 of
    Refl -> case shiftParamsDCo d c ts a1 of
        Refl -> case shiftParamsDCos d c ts a2 of
            Refl -> Refl
shiftParamsDCo d c ts (CoCaseR a0 a1 a2 a3 a4 a5) = case shiftParamsDCo d c ts a0 of
    Refl -> case shiftParamsDCo d c ts a1 of
        Refl -> case shiftParamsDCo d c ts a2 of
            Refl -> case shiftParamsDCo d c ts a3 of
                Refl -> case shiftParamsDCo d c ts a4 of
                    Refl -> case shiftParamsDCos d c ts a5 of
                        Refl -> Refl
shiftParamsDCo d c ts (CoFieldR _ _ a2 a3 a4 a5) = case shiftParamsDTys d c ts a2 of
    Refl -> case shiftParamsDRArgs d c ts a3 of
        Refl -> case shiftParamsDEs d c ts a4 of
            Refl -> case shiftParamsDRCo d c ts a5 of
                Refl -> Refl
shiftParamsDCo d c ts (CoCoArrL a0) = case shiftParamsDRCo d c ts a0 of
    Refl -> Refl
shiftParamsDCo d c ts (CoCoArrR a0) = case shiftParamsDRCo d c ts a0 of
    Refl -> Refl
shiftParamsDCo d c ts (CoAllDom a0) = case shiftParamsDRCo d c ts a0 of
    Refl -> Refl
shiftParamsDCo d c ts (CoArr a0 a1 a2) = case shiftParamsDTy d c ts a0 of
    Refl -> case shiftParamsDCo d c ts a1 of
        Refl -> case shiftParamsDCo d c ts a2 of
            Refl -> Refl
shiftParamsDCo d c ts (CoAllIndexDom a0 a1 a2 a3) = case shiftParamsDTy d c ts a0 of
    Refl -> case shiftParamsDTy d c ts a1 of
        Refl -> case shiftParamsDCo d c ts a2 of
            Refl -> case shiftParamsDTy d c ts a3 of
                Refl -> Refl
shiftParamsDCo d c ts (CoAllFunFlag a0 a1 a2 a3 a4) = case shiftShiftArgs (LEZero :: LE Zero (addNat d c)) ts of
    Refl -> case shiftParamsDTy d c ts a0 of
        Refl -> case shiftParamsDCo d c ts a1 of
            Refl -> case shiftParamsDK d c ts a2 of
                Refl -> case shiftParamsDK (Succ d) c (ArgTy (TVar Zero) : shiftArgs Zero ts) a3 of
                    Refl -> case shiftParamsDTy d c ts a4 of
                        Refl -> Refl
shiftParamsDCo d c ts (CoAllFunBody a0 a1 a2 a3 a4) = case shiftShiftArgs (LEZero :: LE Zero (addNat d c)) ts of
    Refl -> case shiftParamsDTy d c ts a0 of
        Refl -> case shiftParamsDCo d c ts a1 of
            Refl -> case shiftParamsDK d c ts a2 of
                Refl -> case shiftParamsDK (Succ d) c (ArgTy (TVar Zero) : shiftArgs Zero ts) a3 of
                    Refl -> case shiftParamsDTy (Succ d) c (ArgTy (TVar Zero) : shiftArgs Zero ts) a4 of
                        Refl -> Refl
shiftParamsDCo d c ts (CoAll a0 a1 a2) = case shiftShiftArgs (LEZero :: LE Zero (addNat d c)) ts of
    Refl -> case shiftParamsDTy d c ts a0 of
        Refl -> case shiftParamsDK d c ts a1 of
            Refl -> case shiftParamsDCo (Succ d) c (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of
                Refl -> Refl
shiftParamsDCo d c ts (CoExists _ a1) = case shiftParamsDCo d c ts a1 of
    Refl -> Refl
shiftParamsDCo d c ts (CoPi _ _ a2 a3) = case shiftShiftArgs (LEZero :: LE Zero (addNat d c)) ts of
    Refl -> case shiftParamsDTy d c ts a2 of
        Refl -> case shiftParamsDCo (Succ d) c (ArgTy (TVar Zero) : shiftArgs Zero ts) a3 of
            Refl -> Refl
shiftParamsDCo d c ts (CoPiD _ _ a2 a3) = case shiftShiftArgs (LEZero :: LE Zero (addNat d c)) ts of
    Refl -> case shiftParamsDCo d c ts a2 of
        Refl -> case shiftParamsDCo (Succ d) c (ArgTy (TVar Zero) : shiftArgs Zero ts) a3 of
            Refl -> Refl
shiftParamsDCo d c ts (CoPiDom a0) = case shiftParamsDCo d c ts a0 of
    Refl -> Refl
shiftParamsDCo d c ts (CoDom a0) = case shiftParamsDCo d c ts a0 of
    Refl -> Refl
shiftParamsDCo d c ts (CoCod a0) = case shiftParamsDCo d c ts a0 of
    Refl -> Refl
shiftParamsDCo d c ts (CoInst a0 a1) = case shiftParamsDCo d c ts a0 of
    Refl -> case shiftParamsDCo d c ts a1 of
        Refl -> Refl
shiftParamsDCo d c ts (CoInstR a0 a1) = case shiftParamsDCo d c ts a0 of
    Refl -> case shiftParamsDCo d c ts a1 of
        Refl -> Refl
shiftParamsDCo d c ts (CoCoInst a0 a1 a2) = case shiftParamsDCo d c ts a0 of
    Refl -> case shiftParamsDCo d c ts a1 of
        Refl -> case shiftParamsDCo d c ts a2 of
            Refl -> Refl
shiftParamsDCo d c ts (CoGRefl a0 a1) = case shiftParamsDTy d c ts a0 of
    Refl -> case shiftParamsDCo d c ts a1 of
        Refl -> Refl
shiftParamsDCo d c ts (CoGReflFun a0 a1) = case shiftParamsDTy d c ts a0 of
    Refl -> case shiftParamsDRCo d c ts a1 of
        Refl -> Refl

shiftParamsDCos :: foreach (d :: Nat) (c :: Nat) (ts :: List Arg) (t :: List Co) -> shiftCos (addNat d c) (substParamsCosD d ts t) :~: substParamsCosD d (shiftArgs (addNat d c) ts) t
shiftParamsDCos _ _ _ [] = Refl
shiftParamsDCos d c ts (a : as) = case shiftParamsDCo d c ts a of
    Refl -> case shiftParamsDCos d c ts as of
        Refl -> Refl

shiftParamsDRCo :: foreach (d :: Nat) (c :: Nat) (ts :: List Arg) (t :: RCo) -> shiftRCo (addNat d c) (substParamsRCoD d ts t) :~: substParamsRCoD d (shiftArgs (addNat d c) ts) t
shiftParamsDRCo d c ts (RCoVar x) = shiftRCoVarBelow d c ts x
shiftParamsDRCo d c ts (RCoRefl a0) = case shiftParamsDTy d c ts a0 of
    Refl -> Refl
shiftParamsDRCo d c ts (RCoReplay a0 a1 a2 a3) = case shiftParamsDTy d c ts a0 of
    Refl -> case shiftParamsDTy d c ts a1 of
        Refl -> case shiftParamsDE d c ts a2 of
            Refl -> case shiftParamsDE d c ts a3 of
                Refl -> Refl
shiftParamsDRCo d c ts (RCoPackPush a0 a1 a2 a3) = case shiftParamsDTy d c ts a0 of
    Refl -> case shiftParamsDTy d c ts a1 of
        Refl -> case shiftParamsDE d c ts a2 of
            Refl -> case shiftParamsDRCo d c ts a3 of
                Refl -> Refl
shiftParamsDRCo d c ts (RCoSym a0) = case shiftParamsDRCo d c ts a0 of
    Refl -> Refl
shiftParamsDRCo d c ts (RCoTrans a0 a1) = case shiftParamsDRCo d c ts a0 of
    Refl -> case shiftParamsDRCo d c ts a1 of
        Refl -> Refl
shiftParamsDRCo d c ts (RCoSub a0) = case shiftParamsDCo d c ts a0 of
    Refl -> Refl
shiftParamsDRCo d c ts (RCoNew _ a1) = case shiftParamsDTys d c ts a1 of
    Refl -> Refl
shiftParamsDRCo d c ts (RCoArr a0 a1 a2) = case shiftParamsDTy d c ts a0 of
    Refl -> case shiftParamsDRCo d c ts a1 of
        Refl -> case shiftParamsDRCo d c ts a2 of
            Refl -> Refl
shiftParamsDRCo d c ts (RCoAll a0 a1 a2) = case shiftShiftArgs (LEZero :: LE Zero (addNat d c)) ts of
    Refl -> case shiftParamsDTy d c ts a0 of
        Refl -> case shiftParamsDK d c ts a1 of
            Refl -> case shiftParamsDRCo (Succ d) c (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of
                Refl -> Refl
shiftParamsDRCo d c ts (RCoExists _ a1) = case shiftParamsDRCo d c ts a1 of
    Refl -> Refl
shiftParamsDRCo d c ts (RCoPi _ _ a2 a3) = case shiftShiftArgs (LEZero :: LE Zero (addNat d c)) ts of
    Refl -> case shiftParamsDTy d c ts a2 of
        Refl -> case shiftParamsDRCo (Succ d) c (ArgTy (TVar Zero) : shiftArgs Zero ts) a3 of
            Refl -> Refl
shiftParamsDRCo d c ts (RCoPiD _ _ a2 a3) = case shiftShiftArgs (LEZero :: LE Zero (addNat d c)) ts of
    Refl -> case shiftParamsDCo d c ts a2 of
        Refl -> case shiftParamsDRCo (Succ d) c (ArgTy (TVar Zero) : shiftArgs Zero ts) a3 of
            Refl -> Refl
shiftParamsDRCo d c ts (RCoCon _ a1) = case shiftParamsDRArgs d c ts a1 of
    Refl -> Refl
shiftParamsDRCo d c ts (RCoApp a0 a1) = case shiftParamsDRCo d c ts a0 of
    Refl -> case shiftParamsDCo d c ts a1 of
        Refl -> Refl
shiftParamsDRCo d c ts (RCoDom a0) = case shiftParamsDRCo d c ts a0 of
    Refl -> Refl
shiftParamsDRCo d c ts (RCoCod a0) = case shiftParamsDRCo d c ts a0 of
    Refl -> Refl
shiftParamsDRCo d c ts (RCoInst a0 a1) = case shiftParamsDRCo d c ts a0 of
    Refl -> case shiftParamsDTy d c ts a1 of
        Refl -> Refl
shiftParamsDRCo d c ts (RCoInstK a0 a1) = case shiftParamsDRCo d c ts a0 of
    Refl -> case shiftParamsDTy d c ts a1 of
        Refl -> Refl
shiftParamsDRCo d c ts (RCoInstArr a0 a1) = case shiftParamsDRCo d c ts a0 of
    Refl -> case shiftParamsDTy d c ts a1 of
        Refl -> Refl
shiftParamsDRCo d c ts (RCoFunDom a0) = case shiftParamsDRCo d c ts a0 of
    Refl -> Refl
shiftParamsDRCo d c ts (RCoFunInst a0 a1) = case shiftParamsDRCo d c ts a0 of
    Refl -> case shiftParamsDE d c ts a1 of
        Refl -> Refl
shiftParamsDRCo d c ts (RCoPiDom a0) = case shiftParamsDRCo d c ts a0 of
    Refl -> Refl
shiftParamsDRCo d c ts (RCoInstR a0 a1) = case shiftParamsDRCo d c ts a0 of
    Refl -> case shiftParamsDE d c ts a1 of
        Refl -> Refl
shiftParamsDRCo d c ts (RCoCoInst a0 a1) = case shiftParamsDRCo d c ts a0 of
    Refl -> case shiftParamsDCo d c ts a1 of
        Refl -> Refl
shiftParamsDRCo d c ts (RCoRCoArrL a0) = case shiftParamsDRCo d c ts a0 of
    Refl -> Refl
shiftParamsDRCo d c ts (RCoRCoArrR a0) = case shiftParamsDRCo d c ts a0 of
    Refl -> Refl
shiftParamsDRCo d c ts (RCoRCoInst a0 a1) = case shiftParamsDRCo d c ts a0 of
    Refl -> case shiftParamsDRCo d c ts a1 of
        Refl -> Refl
shiftParamsDRCo d c ts (RCoField _ _ a2 a3 a4 a5) = case shiftParamsDTys d c ts a2 of
    Refl -> case shiftParamsDRArgs d c ts a3 of
        Refl -> case shiftParamsDEs d c ts a4 of
            Refl -> case shiftParamsDRCo d c ts a5 of
                Refl -> Refl

shiftParamsDRArg :: foreach (d :: Nat) (c :: Nat) (ts :: List Arg) (t :: RArg) -> shiftRArg (addNat d c) (substParamsRArgD d ts t) :~: substParamsRArgD d (shiftArgs (addNat d c) ts) t
shiftParamsDRArg d c ts (RANom a0) = case shiftParamsDCo d c ts a0 of
    Refl -> Refl
shiftParamsDRArg d c ts (RARep a0) = case shiftParamsDRCo d c ts a0 of
    Refl -> Refl
shiftParamsDRArg d c ts (RAPhant a0 a1) = case shiftParamsDTy d c ts a0 of
    Refl -> case shiftParamsDTy d c ts a1 of
        Refl -> Refl

shiftParamsDRArgs :: foreach (d :: Nat) (c :: Nat) (ts :: List Arg) (t :: List RArg) -> shiftRArgs (addNat d c) (substParamsRArgsD d ts t) :~: substParamsRArgsD d (shiftArgs (addNat d c) ts) t
shiftParamsDRArgs _ _ _ [] = Refl
shiftParamsDRArgs d c ts (a : as) = case shiftParamsDRArg d c ts a of
    Refl -> case shiftParamsDRArgs d c ts as of
        Refl -> Refl

shiftParamsDE :: foreach (d :: Nat) (c :: Nat) (ts :: List Arg) (t :: Expr) -> shiftE (addNat d c) (substParamsED d ts t) :~: substParamsED d (shiftArgs (addNat d c) ts) t
shiftParamsDE d c ts (EVar x) = case shiftUnreflect (addNat d c) (argTy (argAt ts x)) of
    Refl -> case shiftArgTyAt (addNat d c) ts x of
        Refl -> Refl
shiftParamsDE _ _ _ (EMatch _) = Refl
shiftParamsDE d c ts (ELam a0 a1) = case shiftShiftArgs (LEZero :: LE Zero (addNat d c)) ts of
    Refl -> case shiftParamsDTy d c ts a0 of
        Refl -> case shiftParamsDE (Succ d) c (ArgTy (TVar Zero) : shiftArgs Zero ts) a1 of
            Refl -> Refl
shiftParamsDE d c ts (ELamR _ a1 a2) = case shiftShiftArgs (LEZero :: LE Zero (addNat d c)) ts of
    Refl -> case shiftParamsDTy d c ts a1 of
        Refl -> case shiftParamsDE (Succ d) c (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of
            Refl -> Refl
shiftParamsDE d c ts (EApp a0 a1) = case shiftParamsDE d c ts a0 of
    Refl -> case shiftParamsDE d c ts a1 of
        Refl -> Refl
shiftParamsDE d c ts (ETLam a0 a1) = case shiftShiftArgs (LEZero :: LE Zero (addNat d c)) ts of
    Refl -> case shiftParamsDK d c ts a0 of
        Refl -> case shiftParamsDE (Succ d) c (ArgTy (TVar Zero) : shiftArgs Zero ts) a1 of
            Refl -> Refl
shiftParamsDE d c ts (ETApp a0 a1) = case shiftParamsDE d c ts a0 of
    Refl -> case shiftParamsDTy d c ts a1 of
        Refl -> Refl
shiftParamsDE d c ts (ECoLam a0 a1 a2) = case shiftShiftArgs (LEZero :: LE Zero (addNat d c)) ts of
    Refl -> case shiftParamsDTy d c ts a0 of
        Refl -> case shiftParamsDTy d c ts a1 of
            Refl -> case shiftParamsDE (Succ d) c (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of
                Refl -> Refl
shiftParamsDE d c ts (ECoLamR a0 a1 a2) = case shiftShiftArgs (LEZero :: LE Zero (addNat d c)) ts of
    Refl -> case shiftParamsDTy d c ts a0 of
        Refl -> case shiftParamsDTy d c ts a1 of
            Refl -> case shiftParamsDE (Succ d) c (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of
                Refl -> Refl
shiftParamsDE d c ts (EPack a0 a1 a2) = case shiftParamsDTy d c ts a0 of
    Refl -> case shiftParamsDTy d c ts a1 of
        Refl -> case shiftParamsDE d c ts a2 of
            Refl -> Refl
shiftParamsDE d c ts (EUnpack a0 a1 a2 a3) = case shiftShiftArgs (LEZero :: LE Zero (addNat d c)) ts of
    Refl -> case shiftShiftArgs (LEZero :: LE Zero (addNat (Succ d) c)) (ArgTy (TVar Zero) : shiftArgs Zero ts) of
        Refl -> case shiftParamsDTy d c ts a0 of
            Refl -> case shiftParamsDE d c ts a1 of
                Refl -> case shiftParamsDTy d c ts a2 of
                    Refl -> case shiftParamsDE (Succ (Succ d)) c (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) a3 of
                        Refl -> Refl
shiftParamsDE d c ts (EObservedCase a0 a1 a2 a3 a4) = case shiftShiftArgs (LEZero :: LE Zero (addNat d c)) ts of
    Refl -> case shiftShiftArgs (LEZero :: LE Zero (addNat (Succ d) c)) (ArgTy (TVar Zero) : shiftArgs Zero ts) of
        Refl -> case shiftParamsDTy d c ts a0 of
            Refl -> case shiftParamsDE d c ts a1 of
                Refl -> case shiftParamsDE d c ts a2 of
                    Refl -> case shiftParamsDTy d c ts a3 of
                        Refl -> case shiftParamsDEs (Succ (Succ d)) c (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) a4 of
                            Refl -> Refl
shiftParamsDE d c ts (EObservedField a0 a1 a2) = case shiftParamsDTy d c ts a0 of
    Refl -> case shiftParamsDE d c ts a1 of
        Refl -> case shiftParamsDE d c ts a2 of
            Refl -> Refl
shiftParamsDE d c ts (EPrivateField a0 a1 a2) = case shiftParamsDTy d c ts a0 of
    Refl -> case shiftParamsDE d c ts a1 of
        Refl -> case shiftParamsDE d c ts a2 of
            Refl -> Refl
shiftParamsDE d c ts (EUnpackNested a0 a1 a2 a3) = case shiftShiftArgs (LEZero :: LE Zero (addNat d c)) ts of
    Refl -> case shiftShiftArgs (LEZero :: LE Zero (addNat (Succ d) c)) (ArgTy (TVar Zero) : shiftArgs Zero ts) of
        Refl -> case shiftParamsDTy d c ts a0 of
            Refl -> case shiftParamsDE d c ts a1 of
                Refl -> case shiftParamsDTy d c ts a2 of
                    Refl -> case shiftParamsDEs (Succ (Succ d)) c (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) a3 of
                        Refl -> Refl
shiftParamsDE d c ts (EUnpackCase a0 a1 a2 a3) = case shiftShiftArgs (LEZero :: LE Zero (addNat d c)) ts of
    Refl -> case shiftParamsDTy d c ts a0 of
        Refl -> case shiftParamsDE d c ts a1 of
            Refl -> case shiftParamsDTy d c ts a2 of
                Refl -> case shiftParamsDEs (Succ d) c (ArgTy (TVar Zero) : shiftArgs Zero ts) a3 of
                    Refl -> Refl
shiftParamsDE d c ts (EUnpackPack a0 a1 a2 a3) = case shiftShiftArgs (LEZero :: LE Zero (addNat d c)) ts of
    Refl -> case shiftShiftArgs (LEZero :: LE Zero (addNat (Succ d) c)) (ArgTy (TVar Zero) : shiftArgs Zero ts) of
        Refl -> case shiftParamsDTy d c ts a0 of
            Refl -> case shiftParamsDTy d c ts a1 of
                Refl -> case shiftParamsDE d c ts a2 of
                    Refl -> case shiftParamsDE (Succ (Succ d)) c (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) a3 of
                        Refl -> Refl
shiftParamsDE d c ts (ECoApp a0 a1) = case shiftParamsDE d c ts a0 of
    Refl -> case shiftParamsDCo d c ts a1 of
        Refl -> Refl
shiftParamsDE d c ts (ECoAppR a0 a1) = case shiftParamsDE d c ts a0 of
    Refl -> case shiftParamsDRCo d c ts a1 of
        Refl -> Refl
shiftParamsDE d c ts (ECast a0 a1) = case shiftParamsDE d c ts a0 of
    Refl -> case shiftParamsDCo d c ts a1 of
        Refl -> Refl
shiftParamsDE d c ts (ECastR a0 a1) = case shiftParamsDE d c ts a0 of
    Refl -> case shiftParamsDRCo d c ts a1 of
        Refl -> Refl
shiftParamsDE d c ts (ECon _ _ a2 _ a4 a5 a6) = case shiftParamsDTys d c ts a2 of
    Refl -> case shiftParamsDTys d c ts a4 of
        Refl -> case shiftParamsDRArgs d c ts a5 of
            Refl -> case shiftParamsDEs d c ts a6 of
                Refl -> Refl
shiftParamsDE d c ts (ECaseLit a0 a1 _ a3 a4) = case shiftShiftArgs (LEZero :: LE Zero (addNat d c)) ts of
    Refl -> case shiftParamsDE d c ts a0 of
        Refl -> case shiftParamsDTy d c ts a1 of
            Refl -> case shiftParamsDEs (Succ d) c (ArgTy (TVar Zero) : shiftArgs Zero ts) a3 of
                Refl -> case shiftParamsDE (Succ d) c (ArgTy (TVar Zero) : shiftArgs Zero ts) a4 of
                    Refl -> Refl
shiftParamsDE d c ts (ECase a0 a1 a2) = case shiftParamsDE d c ts a0 of
    Refl -> case shiftParamsDTy d c ts a1 of
        Refl -> case shiftParamsDEs d c ts a2 of
            Refl -> Refl
shiftParamsDE d c ts (ECaseMatch a0 a1 a2 a3) = case shiftParamsDE d c ts a0 of
    Refl -> case shiftParamsDTy d c ts a1 of
        Refl -> case shiftParamsDE d c ts a2 of
            Refl -> case shiftParamsDE d c ts a3 of
                Refl -> Refl
shiftParamsDE d c ts (ECaseR a0 a1 a2 a3 a4) = case shiftParamsDTy d c ts a0 of
    Refl -> case shiftParamsDE d c ts a1 of
        Refl -> case shiftParamsDCo d c ts a2 of
            Refl -> case shiftParamsDTy d c ts a3 of
                Refl -> case shiftParamsDEs d c ts a4 of
                    Refl -> Refl
shiftParamsDE d c ts (ELet a0 a1 a2) = case shiftShiftArgs (LEZero :: LE Zero (addNat d c)) ts of
    Refl -> case shiftParamsDTy d c ts a0 of
        Refl -> case shiftParamsDE d c ts a1 of
            Refl -> case shiftParamsDE (Succ d) c (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of
                Refl -> Refl
shiftParamsDE d c ts (EFix a0 a1) = case shiftShiftArgs (LEZero :: LE Zero (addNat d c)) ts of
    Refl -> case shiftParamsDTy d c ts a0 of
        Refl -> case shiftParamsDE (Succ d) c (ArgTy (TVar Zero) : shiftArgs Zero ts) a1 of
            Refl -> Refl
shiftParamsDE _ _ _ (ELit _) = Refl
shiftParamsDE d c ts (ETy a0) = case shiftParamsDTy d c ts a0 of
    Refl -> Refl
shiftParamsDE d c ts (EAbsurd a0 a1) = case shiftParamsDTy d c ts a0 of
    Refl -> case shiftParamsDCo d c ts a1 of
        Refl -> Refl

shiftParamsDEs :: foreach (d :: Nat) (c :: Nat) (ts :: List Arg) (t :: List Expr) -> shiftEs (addNat d c) (substParamsEsD d ts t) :~: substParamsEsD d (shiftArgs (addNat d c) ts) t
shiftParamsDEs _ _ _ [] = Refl
shiftParamsDEs d c ts (a : as) = case shiftParamsDE d c ts a of
    Refl -> case shiftParamsDEs d c ts as of
        Refl -> Refl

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
substParamsDUK :: foreach (d :: Nat) (c :: Nat) (k0 :: RArg) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Arg) (t :: Kind) -> substKind (addNat d c) (cohEvidence k0 e0) (substParamsKindD d ts t) :~: substParamsKindD d (substArgs (addNat d c) (cohEvidence k0 e0) ts) t
substParamsDUK _ _ _ _ _ _ KType = Refl
substParamsDUK _ _ _ _ _ _ (KUnboxed _) = Refl
substParamsDUK d c k0 e0 ur ts (KTy a0) = case substParamsDUTy d c k0 e0 ur ts a0 of
    Refl -> Refl
substParamsDUK d c k0 e0 ur ts (KFun a0 a1 a2) = case shiftCohEvidence Zero k0 e0 of
    Refl -> case shiftSubstArgs Zero (addNat d c) LEZero (cohEvidence k0 e0) ts of
        Refl -> case substParamsDUTy d c k0 e0 ur ts a0 of
            Refl -> case substParamsDUK d c k0 e0 ur ts a1 of
                Refl -> case substParamsDUK (Succ d) c (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of
                    Refl -> Refl

substParamsDUTy :: foreach (d :: Nat) (c :: Nat) (k0 :: RArg) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Arg) (t :: Ty) -> substTy (addNat d c) (cohEvidence k0 e0) (substParamsD d ts t) :~: substParamsD d (substArgs (addNat d c) (cohEvidence k0 e0) ts) t
substParamsDUTy d c k0 e0 _ ts (TVar x) = substArgTyAt (addNat d c) (cohEvidence k0 e0) ts x
substParamsDUTy _ _ _ _ _ _ TMatchability = Refl
substParamsDUTy d c k0 e0 ur ts (THidden a0) = case substParamsDUE d c k0 e0 ur ts a0 of
    Refl -> Refl
substParamsDUTy d c k0 e0 ur ts (TArr a0 a1 a2) = case substParamsDUTy d c k0 e0 ur ts a0 of
    Refl -> case substParamsDUTy d c k0 e0 ur ts a1 of
        Refl -> case substParamsDUTy d c k0 e0 ur ts a2 of
            Refl -> Refl
substParamsDUTy d c k0 e0 ur ts (TAll a0 a1 a2) = case shiftCohEvidence Zero k0 e0 of
    Refl -> case shiftSubstArgs Zero (addNat d c) LEZero (cohEvidence k0 e0) ts of
        Refl -> case substParamsDUTy d c k0 e0 ur ts a0 of
            Refl -> case substParamsDUK d c k0 e0 ur ts a1 of
                Refl -> case substParamsDUTy (Succ d) c (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of
                    Refl -> Refl
substParamsDUTy d c k0 e0 ur ts (TExists _ a1 a2) = case shiftCohEvidence Zero k0 e0 of
    Refl -> case shiftSubstArgs Zero (addNat d c) LEZero (cohEvidence k0 e0) ts of
        Refl -> case substParamsDUK d c k0 e0 ur ts a1 of
            Refl -> case substParamsDUTy (Succ d) c (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of
                Refl -> Refl
substParamsDUTy d c k0 e0 ur ts (TPi _ a1 a2) = case shiftCohEvidence Zero k0 e0 of
    Refl -> case shiftSubstArgs Zero (addNat d c) LEZero (cohEvidence k0 e0) ts of
        Refl -> case substParamsDUTy d c k0 e0 ur ts a1 of
            Refl -> case substParamsDUTy (Succ d) c (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of
                Refl -> Refl
substParamsDUTy d c k0 e0 ur ts (TCoArr a0 a1 a2) = case shiftCohEvidence Zero k0 e0 of
    Refl -> case shiftSubstArgs Zero (addNat d c) LEZero (cohEvidence k0 e0) ts of
        Refl -> case substParamsDUTy d c k0 e0 ur ts a0 of
            Refl -> case substParamsDUTy d c k0 e0 ur ts a1 of
                Refl -> case substParamsDUTy (Succ d) c (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of
                    Refl -> Refl
substParamsDUTy d c k0 e0 ur ts (TCoArrR a0 a1 a2) = case shiftCohEvidence Zero k0 e0 of
    Refl -> case shiftSubstArgs Zero (addNat d c) LEZero (cohEvidence k0 e0) ts of
        Refl -> case substParamsDUTy d c k0 e0 ur ts a0 of
            Refl -> case substParamsDUTy d c k0 e0 ur ts a1 of
                Refl -> case substParamsDUTy (Succ d) c (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of
                    Refl -> Refl
substParamsDUTy _ _ _ _ _ _ (TCon _) = Refl
substParamsDUTy d c k0 e0 ur ts (TFam _ a1) = case substParamsDUTys d c k0 e0 ur ts a1 of
    Refl -> Refl
substParamsDUTy _ _ _ _ _ _ (TPrim _) = Refl
substParamsDUTy d c k0 e0 ur ts (TApp a0 a1) = case substParamsDUTy d c k0 e0 ur ts a0 of
    Refl -> case substParamsDUTy d c k0 e0 ur ts a1 of
        Refl -> Refl
substParamsDUTy d c k0 e0 ur ts (TCast a0 a1) = case substParamsDUTy d c k0 e0 ur ts a0 of
    Refl -> case substParamsDURCo d c k0 e0 ur ts a1 of
        Refl -> Refl
substParamsDUTy d c k0 e0 ur ts (TCo a0) = case substParamsDUCo d c k0 e0 ur ts a0 of
    Refl -> Refl
substParamsDUTy d c k0 e0 ur ts (TPro _ _ a2 a3) = case substParamsDUTys d c k0 e0 ur ts a2 of
    Refl -> case substParamsDUTys d c k0 e0 ur ts a3 of
        Refl -> Refl
substParamsDUTy d c k0 e0 ur ts (TTm a0) = case substParamsDUE d c k0 e0 ur ts a0 of
    Refl -> Refl

substParamsDUTys :: foreach (d :: Nat) (c :: Nat) (k0 :: RArg) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Arg) (t :: List Ty) -> substTys (addNat d c) (cohEvidence k0 e0) (substParamsListD d ts t) :~: substParamsListD d (substArgs (addNat d c) (cohEvidence k0 e0) ts) t
substParamsDUTys _ _ _ _ _ _ [] = Refl
substParamsDUTys d c k0 e0 ur ts (a : as) = case substParamsDUTy d c k0 e0 ur ts a of
    Refl -> case substParamsDUTys d c k0 e0 ur ts as of
        Refl -> Refl

substParamsDUCo :: foreach (d :: Nat) (c :: Nat) (k0 :: RArg) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Arg) (t :: Co) -> substCo (addNat d c) (cohEvidence k0 e0) (substParamsCoD d ts t) :~: substParamsCoD d (substArgs (addNat d c) (cohEvidence k0 e0) ts) t
substParamsDUCo d c k0 e0 _ ts (CoVar x) = substCoVarBelow d c (cohEvidence k0 e0) ts x
substParamsDUCo d c k0 e0 ur ts (CoRefl a0) = case substParamsDUTy d c k0 e0 ur ts a0 of
    Refl -> Refl
substParamsDUCo d c k0 e0 ur ts (CoSym a0) = case substParamsDUCo d c k0 e0 ur ts a0 of
    Refl -> Refl
substParamsDUCo d c k0 e0 ur ts (CoTrans a0 a1) = case substParamsDUCo d c k0 e0 ur ts a0 of
    Refl -> case substParamsDUCo d c k0 e0 ur ts a1 of
        Refl -> Refl
substParamsDUCo d c k0 e0 ur ts (CoCon _ a1) = case substParamsDUCos d c k0 e0 ur ts a1 of
    Refl -> Refl
substParamsDUCo d c k0 e0 ur ts (CoFamily _ _ a2 a3) = case substParamsDUTys d c k0 e0 ur ts a2 of
    Refl -> case substParamsDUTys d c k0 e0 ur ts a3 of
        Refl -> Refl
substParamsDUCo d c k0 e0 ur ts (CoFamilyCong _ a1) = case substParamsDUCos d c k0 e0 ur ts a1 of
    Refl -> Refl
substParamsDUCo d c k0 e0 ur ts (CoApp a0 a1) = case substParamsDUCo d c k0 e0 ur ts a0 of
    Refl -> case substParamsDUCo d c k0 e0 ur ts a1 of
        Refl -> Refl
substParamsDUCo d c k0 e0 ur ts (CoAppL a0) = case substParamsDUCo d c k0 e0 ur ts a0 of
    Refl -> Refl
substParamsDUCo d c k0 e0 ur ts (CoAppR a0) = case substParamsDUCo d c k0 e0 ur ts a0 of
    Refl -> Refl
substParamsDUCo d c k0 e0 ur ts (CoPro _ _ a2 a3) = case substParamsDUTys d c k0 e0 ur ts a2 of
    Refl -> case substParamsDUCos d c k0 e0 ur ts a3 of
        Refl -> Refl
substParamsDUCo d c k0 e0 ur ts (CoStep a0 a1) = case substParamsDUE d c k0 e0 ur ts a0 of
    Refl -> case substParamsDUE d c k0 e0 ur ts a1 of
        Refl -> Refl
substParamsDUCo d c k0 e0 ur ts (CoNth _ a1) = case substParamsDUCo d c k0 e0 ur ts a1 of
    Refl -> Refl
substParamsDUCo d c k0 e0 ur ts (CoField _ _ a2 a3 a4 a5) = case substParamsDUTys d c k0 e0 ur ts a2 of
    Refl -> case substParamsDURArgs d c k0 e0 ur ts a3 of
        Refl -> case substParamsDUEs d c k0 e0 ur ts a4 of
            Refl -> case substParamsDUCo d c k0 e0 ur ts a5 of
                Refl -> Refl
substParamsDUCo d c k0 e0 ur ts (CoCall a0 a1) = case substParamsDUE d c k0 e0 ur ts a0 of
    Refl -> case substParamsDUCos d c k0 e0 ur ts a1 of
        Refl -> Refl
substParamsDUCo d c k0 e0 ur ts (CoCase a0 a1 a2) = case substParamsDUCo d c k0 e0 ur ts a0 of
    Refl -> case substParamsDUCo d c k0 e0 ur ts a1 of
        Refl -> case substParamsDUCos d c k0 e0 ur ts a2 of
            Refl -> Refl
substParamsDUCo d c k0 e0 ur ts (CoCaseR a0 a1 a2 a3 a4 a5) = case substParamsDUCo d c k0 e0 ur ts a0 of
    Refl -> case substParamsDUCo d c k0 e0 ur ts a1 of
        Refl -> case substParamsDUCo d c k0 e0 ur ts a2 of
            Refl -> case substParamsDUCo d c k0 e0 ur ts a3 of
                Refl -> case substParamsDUCo d c k0 e0 ur ts a4 of
                    Refl -> case substParamsDUCos d c k0 e0 ur ts a5 of
                        Refl -> Refl
substParamsDUCo d c k0 e0 ur ts (CoFieldR _ _ a2 a3 a4 a5) = case substParamsDUTys d c k0 e0 ur ts a2 of
    Refl -> case substParamsDURArgs d c k0 e0 ur ts a3 of
        Refl -> case substParamsDUEs d c k0 e0 ur ts a4 of
            Refl -> case substParamsDURCo d c k0 e0 ur ts a5 of
                Refl -> Refl
substParamsDUCo d c k0 e0 ur ts (CoCoArrL a0) = case substParamsDURCo d c k0 e0 ur ts a0 of
    Refl -> Refl
substParamsDUCo d c k0 e0 ur ts (CoCoArrR a0) = case substParamsDURCo d c k0 e0 ur ts a0 of
    Refl -> Refl
substParamsDUCo d c k0 e0 ur ts (CoAllDom a0) = case substParamsDURCo d c k0 e0 ur ts a0 of
    Refl -> Refl
substParamsDUCo d c k0 e0 ur ts (CoArr a0 a1 a2) = case substParamsDUTy d c k0 e0 ur ts a0 of
    Refl -> case substParamsDUCo d c k0 e0 ur ts a1 of
        Refl -> case substParamsDUCo d c k0 e0 ur ts a2 of
            Refl -> Refl
substParamsDUCo d c k0 e0 ur ts (CoAllIndexDom a0 a1 a2 a3) = case substParamsDUTy d c k0 e0 ur ts a0 of
    Refl -> case substParamsDUTy d c k0 e0 ur ts a1 of
        Refl -> case substParamsDUCo d c k0 e0 ur ts a2 of
            Refl -> case substParamsDUTy d c k0 e0 ur ts a3 of
                Refl -> Refl
substParamsDUCo d c k0 e0 ur ts (CoAllFunFlag a0 a1 a2 a3 a4) = case shiftCohEvidence Zero k0 e0 of
    Refl -> case shiftSubstArgs Zero (addNat d c) LEZero (cohEvidence k0 e0) ts of
        Refl -> case substParamsDUTy d c k0 e0 ur ts a0 of
            Refl -> case substParamsDUCo d c k0 e0 ur ts a1 of
                Refl -> case substParamsDUK d c k0 e0 ur ts a2 of
                    Refl -> case substParamsDUK (Succ d) c (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) a3 of
                        Refl -> case substParamsDUTy d c k0 e0 ur ts a4 of
                            Refl -> Refl
substParamsDUCo d c k0 e0 ur ts (CoAllFunBody a0 a1 a2 a3 a4) = case shiftCohEvidence Zero k0 e0 of
    Refl -> case shiftSubstArgs Zero (addNat d c) LEZero (cohEvidence k0 e0) ts of
        Refl -> case substParamsDUTy d c k0 e0 ur ts a0 of
            Refl -> case substParamsDUCo d c k0 e0 ur ts a1 of
                Refl -> case substParamsDUK d c k0 e0 ur ts a2 of
                    Refl -> case substParamsDUK (Succ d) c (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) a3 of
                        Refl -> case substParamsDUTy (Succ d) c (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) a4 of
                            Refl -> Refl
substParamsDUCo d c k0 e0 ur ts (CoAll a0 a1 a2) = case shiftCohEvidence Zero k0 e0 of
    Refl -> case shiftSubstArgs Zero (addNat d c) LEZero (cohEvidence k0 e0) ts of
        Refl -> case substParamsDUTy d c k0 e0 ur ts a0 of
            Refl -> case substParamsDUK d c k0 e0 ur ts a1 of
                Refl -> case substParamsDUCo (Succ d) c (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of
                    Refl -> Refl
substParamsDUCo d c k0 e0 ur ts (CoExists _ a1) = case substParamsDUCo d c k0 e0 ur ts a1 of
    Refl -> Refl
substParamsDUCo d c k0 e0 ur ts (CoPi _ _ a2 a3) = case shiftCohEvidence Zero k0 e0 of
    Refl -> case shiftSubstArgs Zero (addNat d c) LEZero (cohEvidence k0 e0) ts of
        Refl -> case substParamsDUTy d c k0 e0 ur ts a2 of
            Refl -> case substParamsDUCo (Succ d) c (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) a3 of
                Refl -> Refl
substParamsDUCo d c k0 e0 ur ts (CoPiD _ _ a2 a3) = case shiftCohEvidence Zero k0 e0 of
    Refl -> case shiftSubstArgs Zero (addNat d c) LEZero (cohEvidence k0 e0) ts of
        Refl -> case substParamsDUCo d c k0 e0 ur ts a2 of
            Refl -> case substParamsDUCo (Succ d) c (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) a3 of
                Refl -> Refl
substParamsDUCo d c k0 e0 ur ts (CoPiDom a0) = case substParamsDUCo d c k0 e0 ur ts a0 of
    Refl -> Refl
substParamsDUCo d c k0 e0 ur ts (CoDom a0) = case substParamsDUCo d c k0 e0 ur ts a0 of
    Refl -> Refl
substParamsDUCo d c k0 e0 ur ts (CoCod a0) = case substParamsDUCo d c k0 e0 ur ts a0 of
    Refl -> Refl
substParamsDUCo d c k0 e0 ur ts (CoInst a0 a1) = case substParamsDUCo d c k0 e0 ur ts a0 of
    Refl -> case substParamsDUCo d c k0 e0 ur ts a1 of
        Refl -> Refl
substParamsDUCo d c k0 e0 ur ts (CoInstR a0 a1) = case substParamsDUCo d c k0 e0 ur ts a0 of
    Refl -> case substParamsDUCo d c k0 e0 ur ts a1 of
        Refl -> Refl
substParamsDUCo d c k0 e0 ur ts (CoCoInst a0 a1 a2) = case substParamsDUCo d c k0 e0 ur ts a0 of
    Refl -> case substParamsDUCo d c k0 e0 ur ts a1 of
        Refl -> case substParamsDUCo d c k0 e0 ur ts a2 of
            Refl -> Refl
substParamsDUCo d c k0 e0 ur ts (CoGRefl a0 a1) = case substParamsDUTy d c k0 e0 ur ts a0 of
    Refl -> case substParamsDUCo d c k0 e0 ur ts a1 of
        Refl -> Refl
substParamsDUCo d c k0 e0 ur ts (CoGReflFun a0 a1) = case substParamsDUTy d c k0 e0 ur ts a0 of
    Refl -> case substParamsDURCo d c k0 e0 ur ts a1 of
        Refl -> Refl

substParamsDUCos :: foreach (d :: Nat) (c :: Nat) (k0 :: RArg) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Arg) (t :: List Co) -> substCos (addNat d c) (cohEvidence k0 e0) (substParamsCosD d ts t) :~: substParamsCosD d (substArgs (addNat d c) (cohEvidence k0 e0) ts) t
substParamsDUCos _ _ _ _ _ _ [] = Refl
substParamsDUCos d c k0 e0 ur ts (a : as) = case substParamsDUCo d c k0 e0 ur ts a of
    Refl -> case substParamsDUCos d c k0 e0 ur ts as of
        Refl -> Refl

substParamsDURCo :: foreach (d :: Nat) (c :: Nat) (k0 :: RArg) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Arg) (t :: RCo) -> substRCo (addNat d c) (cohEvidence k0 e0) (substParamsRCoD d ts t) :~: substParamsRCoD d (substArgs (addNat d c) (cohEvidence k0 e0) ts) t
substParamsDURCo d c k0 e0 _ ts (RCoVar x) = substRCoVarBelow d c (cohEvidence k0 e0) ts x
substParamsDURCo d c k0 e0 ur ts (RCoRefl a0) = case substParamsDUTy d c k0 e0 ur ts a0 of
    Refl -> Refl
substParamsDURCo d c k0 e0 ur ts (RCoReplay a0 a1 a2 a3) = case substParamsDUTy d c k0 e0 ur ts a0 of
    Refl -> case substParamsDUTy d c k0 e0 ur ts a1 of
        Refl -> case substParamsDUE d c k0 e0 ur ts a2 of
            Refl -> case substParamsDUE d c k0 e0 ur ts a3 of
                Refl -> Refl
substParamsDURCo d c k0 e0 ur ts (RCoPackPush a0 a1 a2 a3) = case substParamsDUTy d c k0 e0 ur ts a0 of
    Refl -> case substParamsDUTy d c k0 e0 ur ts a1 of
        Refl -> case substParamsDUE d c k0 e0 ur ts a2 of
            Refl -> case substParamsDURCo d c k0 e0 ur ts a3 of
                Refl -> Refl
substParamsDURCo d c k0 e0 ur ts (RCoSym a0) = case substParamsDURCo d c k0 e0 ur ts a0 of
    Refl -> Refl
substParamsDURCo d c k0 e0 ur ts (RCoTrans a0 a1) = case substParamsDURCo d c k0 e0 ur ts a0 of
    Refl -> case substParamsDURCo d c k0 e0 ur ts a1 of
        Refl -> Refl
substParamsDURCo d c k0 e0 ur ts (RCoSub a0) = case substParamsDUCo d c k0 e0 ur ts a0 of
    Refl -> Refl
substParamsDURCo d c k0 e0 ur ts (RCoNew _ a1) = case substParamsDUTys d c k0 e0 ur ts a1 of
    Refl -> Refl
substParamsDURCo d c k0 e0 ur ts (RCoArr a0 a1 a2) = case substParamsDUTy d c k0 e0 ur ts a0 of
    Refl -> case substParamsDURCo d c k0 e0 ur ts a1 of
        Refl -> case substParamsDURCo d c k0 e0 ur ts a2 of
            Refl -> Refl
substParamsDURCo d c k0 e0 ur ts (RCoAll a0 a1 a2) = case shiftCohEvidence Zero k0 e0 of
    Refl -> case shiftSubstArgs Zero (addNat d c) LEZero (cohEvidence k0 e0) ts of
        Refl -> case substParamsDUTy d c k0 e0 ur ts a0 of
            Refl -> case substParamsDUK d c k0 e0 ur ts a1 of
                Refl -> case substParamsDURCo (Succ d) c (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of
                    Refl -> Refl
substParamsDURCo d c k0 e0 ur ts (RCoExists _ a1) = case substParamsDURCo d c k0 e0 ur ts a1 of
    Refl -> Refl
substParamsDURCo d c k0 e0 ur ts (RCoPi _ _ a2 a3) = case shiftCohEvidence Zero k0 e0 of
    Refl -> case shiftSubstArgs Zero (addNat d c) LEZero (cohEvidence k0 e0) ts of
        Refl -> case substParamsDUTy d c k0 e0 ur ts a2 of
            Refl -> case substParamsDURCo (Succ d) c (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) a3 of
                Refl -> Refl
substParamsDURCo d c k0 e0 ur ts (RCoPiD _ _ a2 a3) = case shiftCohEvidence Zero k0 e0 of
    Refl -> case shiftSubstArgs Zero (addNat d c) LEZero (cohEvidence k0 e0) ts of
        Refl -> case substParamsDUCo d c k0 e0 ur ts a2 of
            Refl -> case substParamsDURCo (Succ d) c (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) a3 of
                Refl -> Refl
substParamsDURCo d c k0 e0 ur ts (RCoCon _ a1) = case substParamsDURArgs d c k0 e0 ur ts a1 of
    Refl -> Refl
substParamsDURCo d c k0 e0 ur ts (RCoApp a0 a1) = case substParamsDURCo d c k0 e0 ur ts a0 of
    Refl -> case substParamsDUCo d c k0 e0 ur ts a1 of
        Refl -> Refl
substParamsDURCo d c k0 e0 ur ts (RCoDom a0) = case substParamsDURCo d c k0 e0 ur ts a0 of
    Refl -> Refl
substParamsDURCo d c k0 e0 ur ts (RCoCod a0) = case substParamsDURCo d c k0 e0 ur ts a0 of
    Refl -> Refl
substParamsDURCo d c k0 e0 ur ts (RCoInst a0 a1) = case substParamsDURCo d c k0 e0 ur ts a0 of
    Refl -> case substParamsDUTy d c k0 e0 ur ts a1 of
        Refl -> Refl
substParamsDURCo d c k0 e0 ur ts (RCoInstK a0 a1) = case substParamsDURCo d c k0 e0 ur ts a0 of
    Refl -> case substParamsDUTy d c k0 e0 ur ts a1 of
        Refl -> Refl
substParamsDURCo d c k0 e0 ur ts (RCoInstArr a0 a1) = case substParamsDURCo d c k0 e0 ur ts a0 of
    Refl -> case substParamsDUTy d c k0 e0 ur ts a1 of
        Refl -> Refl
substParamsDURCo d c k0 e0 ur ts (RCoFunDom a0) = case substParamsDURCo d c k0 e0 ur ts a0 of
    Refl -> Refl
substParamsDURCo d c k0 e0 ur ts (RCoFunInst a0 a1) = case substParamsDURCo d c k0 e0 ur ts a0 of
    Refl -> case substParamsDUE d c k0 e0 ur ts a1 of
        Refl -> Refl
substParamsDURCo d c k0 e0 ur ts (RCoPiDom a0) = case substParamsDURCo d c k0 e0 ur ts a0 of
    Refl -> Refl
substParamsDURCo d c k0 e0 ur ts (RCoInstR a0 a1) = case substParamsDURCo d c k0 e0 ur ts a0 of
    Refl -> case substParamsDUE d c k0 e0 ur ts a1 of
        Refl -> Refl
substParamsDURCo d c k0 e0 ur ts (RCoCoInst a0 a1) = case substParamsDURCo d c k0 e0 ur ts a0 of
    Refl -> case substParamsDUCo d c k0 e0 ur ts a1 of
        Refl -> Refl
substParamsDURCo d c k0 e0 ur ts (RCoRCoArrL a0) = case substParamsDURCo d c k0 e0 ur ts a0 of
    Refl -> Refl
substParamsDURCo d c k0 e0 ur ts (RCoRCoArrR a0) = case substParamsDURCo d c k0 e0 ur ts a0 of
    Refl -> Refl
substParamsDURCo d c k0 e0 ur ts (RCoRCoInst a0 a1) = case substParamsDURCo d c k0 e0 ur ts a0 of
    Refl -> case substParamsDURCo d c k0 e0 ur ts a1 of
        Refl -> Refl
substParamsDURCo d c k0 e0 ur ts (RCoField _ _ a2 a3 a4 a5) = case substParamsDUTys d c k0 e0 ur ts a2 of
    Refl -> case substParamsDURArgs d c k0 e0 ur ts a3 of
        Refl -> case substParamsDUEs d c k0 e0 ur ts a4 of
            Refl -> case substParamsDURCo d c k0 e0 ur ts a5 of
                Refl -> Refl

substParamsDURArg :: foreach (d :: Nat) (c :: Nat) (k0 :: RArg) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Arg) (t :: RArg) -> substRArg (addNat d c) (cohEvidence k0 e0) (substParamsRArgD d ts t) :~: substParamsRArgD d (substArgs (addNat d c) (cohEvidence k0 e0) ts) t
substParamsDURArg d c k0 e0 ur ts (RANom a0) = case substParamsDUCo d c k0 e0 ur ts a0 of
    Refl -> Refl
substParamsDURArg d c k0 e0 ur ts (RARep a0) = case substParamsDURCo d c k0 e0 ur ts a0 of
    Refl -> Refl
substParamsDURArg d c k0 e0 ur ts (RAPhant a0 a1) = case substParamsDUTy d c k0 e0 ur ts a0 of
    Refl -> case substParamsDUTy d c k0 e0 ur ts a1 of
        Refl -> Refl

substParamsDURArgs :: foreach (d :: Nat) (c :: Nat) (k0 :: RArg) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Arg) (t :: List RArg) -> substRArgs (addNat d c) (cohEvidence k0 e0) (substParamsRArgsD d ts t) :~: substParamsRArgsD d (substArgs (addNat d c) (cohEvidence k0 e0) ts) t
substParamsDURArgs _ _ _ _ _ _ [] = Refl
substParamsDURArgs d c k0 e0 ur ts (a : as) = case substParamsDURArg d c k0 e0 ur ts a of
    Refl -> case substParamsDURArgs d c k0 e0 ur ts as of
        Refl -> Refl

substParamsDUE :: foreach (d :: Nat) (c :: Nat) (k0 :: RArg) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Arg) (t :: Expr) -> substE (addNat d c) (cohEvidence k0 e0) (substParamsED d ts t) :~: substParamsED d (substArgs (addNat d c) (cohEvidence k0 e0) ts) t
substParamsDUE d c k0 e0 ur ts (EVar x) = case substUnreflect (addNat d c) k0 e0 (argTy (argAt ts x)) ur of
    Refl -> case substArgTyAt (addNat d c) (cohEvidence k0 e0) ts x of
        Refl -> Refl
substParamsDUE _ _ _ _ _ _ (EMatch _) = Refl
substParamsDUE d c k0 e0 ur ts (ELam a0 a1) = case shiftCohEvidence Zero k0 e0 of
    Refl -> case shiftSubstArgs Zero (addNat d c) LEZero (cohEvidence k0 e0) ts of
        Refl -> case substParamsDUTy d c k0 e0 ur ts a0 of
            Refl -> case substParamsDUE (Succ d) c (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) a1 of
                Refl -> Refl
substParamsDUE d c k0 e0 ur ts (ELamR _ a1 a2) = case shiftCohEvidence Zero k0 e0 of
    Refl -> case shiftSubstArgs Zero (addNat d c) LEZero (cohEvidence k0 e0) ts of
        Refl -> case substParamsDUTy d c k0 e0 ur ts a1 of
            Refl -> case substParamsDUE (Succ d) c (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of
                Refl -> Refl
substParamsDUE d c k0 e0 ur ts (EApp a0 a1) = case substParamsDUE d c k0 e0 ur ts a0 of
    Refl -> case substParamsDUE d c k0 e0 ur ts a1 of
        Refl -> Refl
substParamsDUE d c k0 e0 ur ts (ETLam a0 a1) = case shiftCohEvidence Zero k0 e0 of
    Refl -> case shiftSubstArgs Zero (addNat d c) LEZero (cohEvidence k0 e0) ts of
        Refl -> case substParamsDUK d c k0 e0 ur ts a0 of
            Refl -> case substParamsDUE (Succ d) c (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) a1 of
                Refl -> Refl
substParamsDUE d c k0 e0 ur ts (ETApp a0 a1) = case substParamsDUE d c k0 e0 ur ts a0 of
    Refl -> case substParamsDUTy d c k0 e0 ur ts a1 of
        Refl -> Refl
substParamsDUE d c k0 e0 ur ts (ECoLam a0 a1 a2) = case shiftCohEvidence Zero k0 e0 of
    Refl -> case shiftSubstArgs Zero (addNat d c) LEZero (cohEvidence k0 e0) ts of
        Refl -> case substParamsDUTy d c k0 e0 ur ts a0 of
            Refl -> case substParamsDUTy d c k0 e0 ur ts a1 of
                Refl -> case substParamsDUE (Succ d) c (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of
                    Refl -> Refl
substParamsDUE d c k0 e0 ur ts (ECoLamR a0 a1 a2) = case shiftCohEvidence Zero k0 e0 of
    Refl -> case shiftSubstArgs Zero (addNat d c) LEZero (cohEvidence k0 e0) ts of
        Refl -> case substParamsDUTy d c k0 e0 ur ts a0 of
            Refl -> case substParamsDUTy d c k0 e0 ur ts a1 of
                Refl -> case substParamsDUE (Succ d) c (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of
                    Refl -> Refl
substParamsDUE d c k0 e0 ur ts (EPack a0 a1 a2) = case substParamsDUTy d c k0 e0 ur ts a0 of
    Refl -> case substParamsDUTy d c k0 e0 ur ts a1 of
        Refl -> case substParamsDUE d c k0 e0 ur ts a2 of
            Refl -> Refl
substParamsDUE d c k0 e0 ur ts (EUnpack a0 a1 a2 a3) = case shiftCohEvidence Zero k0 e0 of
    Refl -> case shiftSubstArgs Zero (addNat d c) LEZero (cohEvidence k0 e0) ts of
        Refl -> case shiftCohEvidence Zero (shiftRArg Zero k0) (shiftE Zero e0) of
            Refl -> case shiftSubstArgs Zero (addNat (Succ d) c) LEZero (cohEvidence (shiftRArg Zero k0) (shiftE Zero e0)) (ArgTy (TVar Zero) : shiftArgs Zero ts) of
                Refl -> case substParamsDUTy d c k0 e0 ur ts a0 of
                    Refl -> case substParamsDUE d c k0 e0 ur ts a1 of
                        Refl -> case substParamsDUTy d c k0 e0 ur ts a2 of
                            Refl -> case substParamsDUE (Succ (Succ d)) c (shiftRArg Zero (shiftRArg Zero k0)) (shiftE Zero (shiftE Zero e0)) (shiftUR Zero (shiftE Zero e0) (shiftUR Zero e0 ur)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) a3 of
                                Refl -> Refl
substParamsDUE d c k0 e0 ur ts (EObservedCase a0 a1 a2 a3 a4) = case shiftCohEvidence Zero k0 e0 of
    Refl -> case shiftSubstArgs Zero (addNat d c) LEZero (cohEvidence k0 e0) ts of
        Refl -> case shiftCohEvidence Zero (shiftRArg Zero k0) (shiftE Zero e0) of
            Refl -> case shiftSubstArgs Zero (addNat (Succ d) c) LEZero (cohEvidence (shiftRArg Zero k0) (shiftE Zero e0)) (ArgTy (TVar Zero) : shiftArgs Zero ts) of
                Refl -> case substParamsDUTy d c k0 e0 ur ts a0 of
                    Refl -> case substParamsDUE d c k0 e0 ur ts a1 of
                        Refl -> case substParamsDUE d c k0 e0 ur ts a2 of
                            Refl -> case substParamsDUTy d c k0 e0 ur ts a3 of
                                Refl -> case substParamsDUEs (Succ (Succ d)) c (shiftRArg Zero (shiftRArg Zero k0)) (shiftE Zero (shiftE Zero e0)) (shiftUR Zero (shiftE Zero e0) (shiftUR Zero e0 ur)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) a4 of
                                    Refl -> Refl
substParamsDUE d c k0 e0 ur ts (EObservedField a0 a1 a2) = case substParamsDUTy d c k0 e0 ur ts a0 of
    Refl -> case substParamsDUE d c k0 e0 ur ts a1 of
        Refl -> case substParamsDUE d c k0 e0 ur ts a2 of
            Refl -> Refl
substParamsDUE d c k0 e0 ur ts (EPrivateField a0 a1 a2) = case substParamsDUTy d c k0 e0 ur ts a0 of
    Refl -> case substParamsDUE d c k0 e0 ur ts a1 of
        Refl -> case substParamsDUE d c k0 e0 ur ts a2 of
            Refl -> Refl
substParamsDUE d c k0 e0 ur ts (EUnpackNested a0 a1 a2 a3) = case shiftCohEvidence Zero k0 e0 of
    Refl -> case shiftSubstArgs Zero (addNat d c) LEZero (cohEvidence k0 e0) ts of
        Refl -> case shiftCohEvidence Zero (shiftRArg Zero k0) (shiftE Zero e0) of
            Refl -> case shiftSubstArgs Zero (addNat (Succ d) c) LEZero (cohEvidence (shiftRArg Zero k0) (shiftE Zero e0)) (ArgTy (TVar Zero) : shiftArgs Zero ts) of
                Refl -> case substParamsDUTy d c k0 e0 ur ts a0 of
                    Refl -> case substParamsDUE d c k0 e0 ur ts a1 of
                        Refl -> case substParamsDUTy d c k0 e0 ur ts a2 of
                            Refl -> case substParamsDUEs (Succ (Succ d)) c (shiftRArg Zero (shiftRArg Zero k0)) (shiftE Zero (shiftE Zero e0)) (shiftUR Zero (shiftE Zero e0) (shiftUR Zero e0 ur)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) a3 of
                                Refl -> Refl
substParamsDUE d c k0 e0 ur ts (EUnpackCase a0 a1 a2 a3) = case shiftCohEvidence Zero k0 e0 of
    Refl -> case shiftSubstArgs Zero (addNat d c) LEZero (cohEvidence k0 e0) ts of
        Refl -> case substParamsDUTy d c k0 e0 ur ts a0 of
            Refl -> case substParamsDUE d c k0 e0 ur ts a1 of
                Refl -> case substParamsDUTy d c k0 e0 ur ts a2 of
                    Refl -> case substParamsDUEs (Succ d) c (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) a3 of
                        Refl -> Refl
substParamsDUE d c k0 e0 ur ts (EUnpackPack a0 a1 a2 a3) = case shiftCohEvidence Zero k0 e0 of
    Refl -> case shiftSubstArgs Zero (addNat d c) LEZero (cohEvidence k0 e0) ts of
        Refl -> case shiftCohEvidence Zero (shiftRArg Zero k0) (shiftE Zero e0) of
            Refl -> case shiftSubstArgs Zero (addNat (Succ d) c) LEZero (cohEvidence (shiftRArg Zero k0) (shiftE Zero e0)) (ArgTy (TVar Zero) : shiftArgs Zero ts) of
                Refl -> case substParamsDUTy d c k0 e0 ur ts a0 of
                    Refl -> case substParamsDUTy d c k0 e0 ur ts a1 of
                        Refl -> case substParamsDUE d c k0 e0 ur ts a2 of
                            Refl -> case substParamsDUE (Succ (Succ d)) c (shiftRArg Zero (shiftRArg Zero k0)) (shiftE Zero (shiftE Zero e0)) (shiftUR Zero (shiftE Zero e0) (shiftUR Zero e0 ur)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) a3 of
                                Refl -> Refl
substParamsDUE d c k0 e0 ur ts (ECoApp a0 a1) = case substParamsDUE d c k0 e0 ur ts a0 of
    Refl -> case substParamsDUCo d c k0 e0 ur ts a1 of
        Refl -> Refl
substParamsDUE d c k0 e0 ur ts (ECoAppR a0 a1) = case substParamsDUE d c k0 e0 ur ts a0 of
    Refl -> case substParamsDURCo d c k0 e0 ur ts a1 of
        Refl -> Refl
substParamsDUE d c k0 e0 ur ts (ECast a0 a1) = case substParamsDUE d c k0 e0 ur ts a0 of
    Refl -> case substParamsDUCo d c k0 e0 ur ts a1 of
        Refl -> Refl
substParamsDUE d c k0 e0 ur ts (ECastR a0 a1) = case substParamsDUE d c k0 e0 ur ts a0 of
    Refl -> case substParamsDURCo d c k0 e0 ur ts a1 of
        Refl -> Refl
substParamsDUE d c k0 e0 ur ts (ECon _ _ a2 _ a4 a5 a6) = case substParamsDUTys d c k0 e0 ur ts a2 of
    Refl -> case substParamsDUTys d c k0 e0 ur ts a4 of
        Refl -> case substParamsDURArgs d c k0 e0 ur ts a5 of
            Refl -> case substParamsDUEs d c k0 e0 ur ts a6 of
                Refl -> Refl
substParamsDUE d c k0 e0 ur ts (ECaseLit a0 a1 _ a3 a4) = case shiftCohEvidence Zero k0 e0 of
    Refl -> case shiftSubstArgs Zero (addNat d c) LEZero (cohEvidence k0 e0) ts of
        Refl -> case substParamsDUE d c k0 e0 ur ts a0 of
            Refl -> case substParamsDUTy d c k0 e0 ur ts a1 of
                Refl -> case substParamsDUEs (Succ d) c (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) a3 of
                    Refl -> case substParamsDUE (Succ d) c (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) a4 of
                        Refl -> Refl
substParamsDUE d c k0 e0 ur ts (ECase a0 a1 a2) = case substParamsDUE d c k0 e0 ur ts a0 of
    Refl -> case substParamsDUTy d c k0 e0 ur ts a1 of
        Refl -> case substParamsDUEs d c k0 e0 ur ts a2 of
            Refl -> Refl
substParamsDUE d c k0 e0 ur ts (ECaseMatch a0 a1 a2 a3) = case substParamsDUE d c k0 e0 ur ts a0 of
    Refl -> case substParamsDUTy d c k0 e0 ur ts a1 of
        Refl -> case substParamsDUE d c k0 e0 ur ts a2 of
            Refl -> case substParamsDUE d c k0 e0 ur ts a3 of
                Refl -> Refl
substParamsDUE d c k0 e0 ur ts (ECaseR a0 a1 a2 a3 a4) = case substParamsDUTy d c k0 e0 ur ts a0 of
    Refl -> case substParamsDUE d c k0 e0 ur ts a1 of
        Refl -> case substParamsDUCo d c k0 e0 ur ts a2 of
            Refl -> case substParamsDUTy d c k0 e0 ur ts a3 of
                Refl -> case substParamsDUEs d c k0 e0 ur ts a4 of
                    Refl -> Refl
substParamsDUE d c k0 e0 ur ts (ELet a0 a1 a2) = case shiftCohEvidence Zero k0 e0 of
    Refl -> case shiftSubstArgs Zero (addNat d c) LEZero (cohEvidence k0 e0) ts of
        Refl -> case substParamsDUTy d c k0 e0 ur ts a0 of
            Refl -> case substParamsDUE d c k0 e0 ur ts a1 of
                Refl -> case substParamsDUE (Succ d) c (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of
                    Refl -> Refl
substParamsDUE d c k0 e0 ur ts (EFix a0 a1) = case shiftCohEvidence Zero k0 e0 of
    Refl -> case shiftSubstArgs Zero (addNat d c) LEZero (cohEvidence k0 e0) ts of
        Refl -> case substParamsDUTy d c k0 e0 ur ts a0 of
            Refl -> case substParamsDUE (Succ d) c (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) a1 of
                Refl -> Refl
substParamsDUE _ _ _ _ _ _ (ELit _) = Refl
substParamsDUE d c k0 e0 ur ts (ETy a0) = case substParamsDUTy d c k0 e0 ur ts a0 of
    Refl -> Refl
substParamsDUE d c k0 e0 ur ts (EAbsurd a0 a1) = case substParamsDUTy d c k0 e0 ur ts a0 of
    Refl -> case substParamsDUCo d c k0 e0 ur ts a1 of
        Refl -> Refl

substParamsDUEs :: foreach (d :: Nat) (c :: Nat) (k0 :: RArg) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Arg) (t :: List Expr) -> substEs (addNat d c) (cohEvidence k0 e0) (substParamsEsD d ts t) :~: substParamsEsD d (substArgs (addNat d c) (cohEvidence k0 e0) ts) t
substParamsDUEs _ _ _ _ _ _ [] = Refl
substParamsDUEs d c k0 e0 ur ts (a : as) = case substParamsDUE d c k0 e0 ur ts a of
    Refl -> case substParamsDUEs d c k0 e0 ur ts as of
        Refl -> Refl

-- | Top-level wrappers for 'substParamsDU' with an environment of type entries.
substParamsKindU :: foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Ty) (k :: Kind) -> substKind c (cohEvidence k0 e0) (substParamsKind ts k) :~: substParamsKind (substTys c (cohEvidence k0 e0) ts) k
substParamsKindU c k0 e0 ur ts k = case substParamsDUK Zero c k0 e0 ur (tyArgs ts) k of
    Refl -> case substTyArgs c (cohEvidence k0 e0) ts of
        Refl -> Refl

substParamsU :: foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Ty) (f :: Ty) -> substTy c (cohEvidence k0 e0) (substParams ts f) :~: substParams (substTys c (cohEvidence k0 e0) ts) f
substParamsU c k0 e0 ur ts f = case substParamsDUTy Zero c k0 e0 ur (tyArgs ts) f of
    Refl -> case substTyArgs c (cohEvidence k0 e0) ts of
        Refl -> Refl
substParamsListU :: foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Ty) (us :: List Ty) -> substTys c (cohEvidence k0 e0) (substParamsList ts us) :~: substParamsList (substTys c (cohEvidence k0 e0) ts) us
substParamsListU c k0 e0 ur ts us = case substParamsDUTys Zero c k0 e0 ur (tyArgs ts) us of
    Refl -> case substTyArgs c (cohEvidence k0 e0) ts of
        Refl -> Refl
substParamsInstDK :: foreach (d :: Nat) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Arg) -> argCo (argAt ts d) :~: (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) -> foreach (t :: Kind) -> substKind d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) (substParamsKindD (Succ d) ts t) :~: substParamsKindD d (substArgs d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts) t
substParamsInstDK _ _ _ _ _ KType = Refl
substParamsInstDK _ _ _ _ _ (KUnboxed _) = Refl
substParamsInstDK d e0 ur ts te (KTy a0) = case substParamsInstDTy d e0 ur ts te a0 of
    Refl -> Refl
substParamsInstDK d e0 ur ts te (KFun a0 a1 a2) = case shiftCohRepl Zero (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0 of
    Refl -> case shiftSubstArgs Zero d LEZero (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts of
        Refl -> case substParamsInstDTy d e0 ur ts te a0 of
            Refl -> case substParamsInstDK d e0 ur ts te a1 of
                Refl -> case substParamsInstDK (Succ d) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) (typeEntryShift ts d te) a2 of
                    Refl -> Refl

substParamsInstDTy :: foreach (d :: Nat) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Arg) -> argCo (argAt ts d) :~: (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) -> foreach (t :: Ty) -> substTy d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) (substParamsD (Succ d) ts t) :~: substParamsD d (substArgs d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts) t
substParamsInstDTy d e0 _ ts _ (TVar x) = substArgTyAt d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts x
substParamsInstDTy _ _ _ _ _ TMatchability = Refl
substParamsInstDTy d e0 ur ts te (THidden a0) = case substParamsInstDE d e0 ur ts te a0 of
    Refl -> Refl
substParamsInstDTy d e0 ur ts te (TArr a0 a1 a2) = case substParamsInstDTy d e0 ur ts te a0 of
    Refl -> case substParamsInstDTy d e0 ur ts te a1 of
        Refl -> case substParamsInstDTy d e0 ur ts te a2 of
            Refl -> Refl
substParamsInstDTy d e0 ur ts te (TAll a0 a1 a2) = case shiftCohRepl Zero (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0 of
    Refl -> case shiftSubstArgs Zero d LEZero (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts of
        Refl -> case substParamsInstDTy d e0 ur ts te a0 of
            Refl -> case substParamsInstDK d e0 ur ts te a1 of
                Refl -> case substParamsInstDTy (Succ d) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) (typeEntryShift ts d te) a2 of
                    Refl -> Refl
substParamsInstDTy d e0 ur ts te (TExists _ a1 a2) = case shiftCohRepl Zero (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0 of
    Refl -> case shiftSubstArgs Zero d LEZero (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts of
        Refl -> case substParamsInstDK d e0 ur ts te a1 of
            Refl -> case substParamsInstDTy (Succ d) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) (typeEntryShift ts d te) a2 of
                Refl -> Refl
substParamsInstDTy d e0 ur ts te (TPi _ a1 a2) = case shiftCohRepl Zero (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0 of
    Refl -> case shiftSubstArgs Zero d LEZero (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts of
        Refl -> case substParamsInstDTy d e0 ur ts te a1 of
            Refl -> case substParamsInstDTy (Succ d) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) (typeEntryShift ts d te) a2 of
                Refl -> Refl
substParamsInstDTy d e0 ur ts te (TCoArr a0 a1 a2) = case shiftCohRepl Zero (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0 of
    Refl -> case shiftSubstArgs Zero d LEZero (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts of
        Refl -> case substParamsInstDTy d e0 ur ts te a0 of
            Refl -> case substParamsInstDTy d e0 ur ts te a1 of
                Refl -> case substParamsInstDTy (Succ d) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) (typeEntryShift ts d te) a2 of
                    Refl -> Refl
substParamsInstDTy d e0 ur ts te (TCoArrR a0 a1 a2) = case shiftCohRepl Zero (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0 of
    Refl -> case shiftSubstArgs Zero d LEZero (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts of
        Refl -> case substParamsInstDTy d e0 ur ts te a0 of
            Refl -> case substParamsInstDTy d e0 ur ts te a1 of
                Refl -> case substParamsInstDTy (Succ d) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) (typeEntryShift ts d te) a2 of
                    Refl -> Refl
substParamsInstDTy _ _ _ _ _ (TCon _) = Refl
substParamsInstDTy d e0 ur ts te (TFam _ a1) = case substParamsInstDTys d e0 ur ts te a1 of
    Refl -> Refl
substParamsInstDTy _ _ _ _ _ (TPrim _) = Refl
substParamsInstDTy d e0 ur ts te (TApp a0 a1) = case substParamsInstDTy d e0 ur ts te a0 of
    Refl -> case substParamsInstDTy d e0 ur ts te a1 of
        Refl -> Refl
substParamsInstDTy d e0 ur ts te (TCast a0 a1) = case substParamsInstDTy d e0 ur ts te a0 of
    Refl -> case substParamsInstDRCo d e0 ur ts te a1 of
        Refl -> Refl
substParamsInstDTy d e0 ur ts te (TCo a0) = case substParamsInstDCo d e0 ur ts te a0 of
    Refl -> Refl
substParamsInstDTy d e0 ur ts te (TPro _ _ a2 a3) = case substParamsInstDTys d e0 ur ts te a2 of
    Refl -> case substParamsInstDTys d e0 ur ts te a3 of
        Refl -> Refl
substParamsInstDTy d e0 ur ts te (TTm a0) = case substParamsInstDE d e0 ur ts te a0 of
    Refl -> Refl

substParamsInstDTys :: foreach (d :: Nat) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Arg) -> argCo (argAt ts d) :~: (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) -> foreach (t :: List Ty) -> substTys d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) (substParamsListD (Succ d) ts t) :~: substParamsListD d (substArgs d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts) t
substParamsInstDTys _ _ _ _ _ [] = Refl
substParamsInstDTys d e0 ur ts te (a : as) = case substParamsInstDTy d e0 ur ts te a of
    Refl -> case substParamsInstDTys d e0 ur ts te as of
        Refl -> Refl

substParamsInstDCo :: foreach (d :: Nat) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Arg) -> argCo (argAt ts d) :~: (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) -> foreach (t :: Co) -> substCo d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) (substParamsCoD (Succ d) ts t) :~: substParamsCoD d (substArgs d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts) t
substParamsInstDCo d e0 _ ts te (CoVar x) = substCoVarBelowDec d e0 ts x te
substParamsInstDCo d e0 ur ts te (CoRefl a0) = case substParamsInstDTy d e0 ur ts te a0 of
    Refl -> Refl
substParamsInstDCo d e0 ur ts te (CoSym a0) = case substParamsInstDCo d e0 ur ts te a0 of
    Refl -> Refl
substParamsInstDCo d e0 ur ts te (CoTrans a0 a1) = case substParamsInstDCo d e0 ur ts te a0 of
    Refl -> case substParamsInstDCo d e0 ur ts te a1 of
        Refl -> Refl
substParamsInstDCo d e0 ur ts te (CoCon _ a1) = case substParamsInstDCos d e0 ur ts te a1 of
    Refl -> Refl
substParamsInstDCo d e0 ur ts te (CoFamily _ _ a2 a3) = case substParamsInstDTys d e0 ur ts te a2 of
    Refl -> case substParamsInstDTys d e0 ur ts te a3 of
        Refl -> Refl
substParamsInstDCo d e0 ur ts te (CoFamilyCong _ a1) = case substParamsInstDCos d e0 ur ts te a1 of
    Refl -> Refl
substParamsInstDCo d e0 ur ts te (CoApp a0 a1) = case substParamsInstDCo d e0 ur ts te a0 of
    Refl -> case substParamsInstDCo d e0 ur ts te a1 of
        Refl -> Refl
substParamsInstDCo d e0 ur ts te (CoAppL a0) = case substParamsInstDCo d e0 ur ts te a0 of
    Refl -> Refl
substParamsInstDCo d e0 ur ts te (CoAppR a0) = case substParamsInstDCo d e0 ur ts te a0 of
    Refl -> Refl
substParamsInstDCo d e0 ur ts te (CoPro _ _ a2 a3) = case substParamsInstDTys d e0 ur ts te a2 of
    Refl -> case substParamsInstDCos d e0 ur ts te a3 of
        Refl -> Refl
substParamsInstDCo d e0 ur ts te (CoStep a0 a1) = case substParamsInstDE d e0 ur ts te a0 of
    Refl -> case substParamsInstDE d e0 ur ts te a1 of
        Refl -> Refl
substParamsInstDCo d e0 ur ts te (CoNth _ a1) = case substParamsInstDCo d e0 ur ts te a1 of
    Refl -> Refl
substParamsInstDCo d e0 ur ts te (CoField _ _ a2 a3 a4 a5) = case substParamsInstDTys d e0 ur ts te a2 of
    Refl -> case substParamsInstDRArgs d e0 ur ts te a3 of
        Refl -> case substParamsInstDEs d e0 ur ts te a4 of
            Refl -> case substParamsInstDCo d e0 ur ts te a5 of
                Refl -> Refl
substParamsInstDCo d e0 ur ts te (CoCall a0 a1) = case substParamsInstDE d e0 ur ts te a0 of
    Refl -> case substParamsInstDCos d e0 ur ts te a1 of
        Refl -> Refl
substParamsInstDCo d e0 ur ts te (CoCase a0 a1 a2) = case substParamsInstDCo d e0 ur ts te a0 of
    Refl -> case substParamsInstDCo d e0 ur ts te a1 of
        Refl -> case substParamsInstDCos d e0 ur ts te a2 of
            Refl -> Refl
substParamsInstDCo d e0 ur ts te (CoCaseR a0 a1 a2 a3 a4 a5) = case substParamsInstDCo d e0 ur ts te a0 of
    Refl -> case substParamsInstDCo d e0 ur ts te a1 of
        Refl -> case substParamsInstDCo d e0 ur ts te a2 of
            Refl -> case substParamsInstDCo d e0 ur ts te a3 of
                Refl -> case substParamsInstDCo d e0 ur ts te a4 of
                    Refl -> case substParamsInstDCos d e0 ur ts te a5 of
                        Refl -> Refl
substParamsInstDCo d e0 ur ts te (CoFieldR _ _ a2 a3 a4 a5) = case substParamsInstDTys d e0 ur ts te a2 of
    Refl -> case substParamsInstDRArgs d e0 ur ts te a3 of
        Refl -> case substParamsInstDEs d e0 ur ts te a4 of
            Refl -> case substParamsInstDRCo d e0 ur ts te a5 of
                Refl -> Refl
substParamsInstDCo d e0 ur ts te (CoCoArrL a0) = case substParamsInstDRCo d e0 ur ts te a0 of
    Refl -> Refl
substParamsInstDCo d e0 ur ts te (CoCoArrR a0) = case substParamsInstDRCo d e0 ur ts te a0 of
    Refl -> Refl
substParamsInstDCo d e0 ur ts te (CoAllDom a0) = case substParamsInstDRCo d e0 ur ts te a0 of
    Refl -> Refl
substParamsInstDCo d e0 ur ts te (CoArr a0 a1 a2) = case substParamsInstDTy d e0 ur ts te a0 of
    Refl -> case substParamsInstDCo d e0 ur ts te a1 of
        Refl -> case substParamsInstDCo d e0 ur ts te a2 of
            Refl -> Refl
substParamsInstDCo d e0 ur ts te (CoAllIndexDom a0 a1 a2 a3) = case substParamsInstDTy d e0 ur ts te a0 of
    Refl -> case substParamsInstDTy d e0 ur ts te a1 of
        Refl -> case substParamsInstDCo d e0 ur ts te a2 of
            Refl -> case substParamsInstDTy d e0 ur ts te a3 of
                Refl -> Refl
substParamsInstDCo d e0 ur ts te (CoAllFunFlag a0 a1 a2 a3 a4) = case shiftCohRepl Zero (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0 of
    Refl -> case shiftSubstArgs Zero d LEZero (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts of
        Refl -> case substParamsInstDTy d e0 ur ts te a0 of
            Refl -> case substParamsInstDCo d e0 ur ts te a1 of
                Refl -> case substParamsInstDK d e0 ur ts te a2 of
                    Refl -> case substParamsInstDK (Succ d) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) (typeEntryShift ts d te) a3 of
                        Refl -> case substParamsInstDTy d e0 ur ts te a4 of
                            Refl -> Refl
substParamsInstDCo d e0 ur ts te (CoAllFunBody a0 a1 a2 a3 a4) = case shiftCohRepl Zero (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0 of
    Refl -> case shiftSubstArgs Zero d LEZero (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts of
        Refl -> case substParamsInstDTy d e0 ur ts te a0 of
            Refl -> case substParamsInstDCo d e0 ur ts te a1 of
                Refl -> case substParamsInstDK d e0 ur ts te a2 of
                    Refl -> case substParamsInstDK (Succ d) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) (typeEntryShift ts d te) a3 of
                        Refl -> case substParamsInstDTy (Succ d) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) (typeEntryShift ts d te) a4 of
                            Refl -> Refl
substParamsInstDCo d e0 ur ts te (CoAll a0 a1 a2) = case shiftCohRepl Zero (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0 of
    Refl -> case shiftSubstArgs Zero d LEZero (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts of
        Refl -> case substParamsInstDTy d e0 ur ts te a0 of
            Refl -> case substParamsInstDK d e0 ur ts te a1 of
                Refl -> case substParamsInstDCo (Succ d) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) (typeEntryShift ts d te) a2 of
                    Refl -> Refl
substParamsInstDCo d e0 ur ts te (CoExists _ a1) = case substParamsInstDCo d e0 ur ts te a1 of
    Refl -> Refl
substParamsInstDCo d e0 ur ts te (CoPi _ _ a2 a3) = case shiftCohRepl Zero (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0 of
    Refl -> case shiftSubstArgs Zero d LEZero (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts of
        Refl -> case substParamsInstDTy d e0 ur ts te a2 of
            Refl -> case substParamsInstDCo (Succ d) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) (typeEntryShift ts d te) a3 of
                Refl -> Refl
substParamsInstDCo d e0 ur ts te (CoPiD _ _ a2 a3) = case shiftCohRepl Zero (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0 of
    Refl -> case shiftSubstArgs Zero d LEZero (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts of
        Refl -> case substParamsInstDCo d e0 ur ts te a2 of
            Refl -> case substParamsInstDCo (Succ d) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) (typeEntryShift ts d te) a3 of
                Refl -> Refl
substParamsInstDCo d e0 ur ts te (CoPiDom a0) = case substParamsInstDCo d e0 ur ts te a0 of
    Refl -> Refl
substParamsInstDCo d e0 ur ts te (CoDom a0) = case substParamsInstDCo d e0 ur ts te a0 of
    Refl -> Refl
substParamsInstDCo d e0 ur ts te (CoCod a0) = case substParamsInstDCo d e0 ur ts te a0 of
    Refl -> Refl
substParamsInstDCo d e0 ur ts te (CoInst a0 a1) = case substParamsInstDCo d e0 ur ts te a0 of
    Refl -> case substParamsInstDCo d e0 ur ts te a1 of
        Refl -> Refl
substParamsInstDCo d e0 ur ts te (CoInstR a0 a1) = case substParamsInstDCo d e0 ur ts te a0 of
    Refl -> case substParamsInstDCo d e0 ur ts te a1 of
        Refl -> Refl
substParamsInstDCo d e0 ur ts te (CoCoInst a0 a1 a2) = case substParamsInstDCo d e0 ur ts te a0 of
    Refl -> case substParamsInstDCo d e0 ur ts te a1 of
        Refl -> case substParamsInstDCo d e0 ur ts te a2 of
            Refl -> Refl
substParamsInstDCo d e0 ur ts te (CoGRefl a0 a1) = case substParamsInstDTy d e0 ur ts te a0 of
    Refl -> case substParamsInstDCo d e0 ur ts te a1 of
        Refl -> Refl
substParamsInstDCo d e0 ur ts te (CoGReflFun a0 a1) = case substParamsInstDTy d e0 ur ts te a0 of
    Refl -> case substParamsInstDRCo d e0 ur ts te a1 of
        Refl -> Refl

substParamsInstDCos :: foreach (d :: Nat) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Arg) -> argCo (argAt ts d) :~: (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) -> foreach (t :: List Co) -> substCos d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) (substParamsCosD (Succ d) ts t) :~: substParamsCosD d (substArgs d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts) t
substParamsInstDCos _ _ _ _ _ [] = Refl
substParamsInstDCos d e0 ur ts te (a : as) = case substParamsInstDCo d e0 ur ts te a of
    Refl -> case substParamsInstDCos d e0 ur ts te as of
        Refl -> Refl

substParamsInstDRCo :: foreach (d :: Nat) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Arg) -> argCo (argAt ts d) :~: (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) -> foreach (t :: RCo) -> substRCo d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) (substParamsRCoD (Succ d) ts t) :~: substParamsRCoD d (substArgs d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts) t
substParamsInstDRCo d e0 _ ts te (RCoVar x) = substRCoVarBelowDec d e0 ts x te
substParamsInstDRCo d e0 ur ts te (RCoRefl a0) = case substParamsInstDTy d e0 ur ts te a0 of
    Refl -> Refl
substParamsInstDRCo d e0 ur ts te (RCoReplay a0 a1 a2 a3) = case substParamsInstDTy d e0 ur ts te a0 of
    Refl -> case substParamsInstDTy d e0 ur ts te a1 of
        Refl -> case substParamsInstDE d e0 ur ts te a2 of
            Refl -> case substParamsInstDE d e0 ur ts te a3 of
                Refl -> Refl
substParamsInstDRCo d e0 ur ts te (RCoPackPush a0 a1 a2 a3) = case substParamsInstDTy d e0 ur ts te a0 of
    Refl -> case substParamsInstDTy d e0 ur ts te a1 of
        Refl -> case substParamsInstDE d e0 ur ts te a2 of
            Refl -> case substParamsInstDRCo d e0 ur ts te a3 of
                Refl -> Refl
substParamsInstDRCo d e0 ur ts te (RCoSym a0) = case substParamsInstDRCo d e0 ur ts te a0 of
    Refl -> Refl
substParamsInstDRCo d e0 ur ts te (RCoTrans a0 a1) = case substParamsInstDRCo d e0 ur ts te a0 of
    Refl -> case substParamsInstDRCo d e0 ur ts te a1 of
        Refl -> Refl
substParamsInstDRCo d e0 ur ts te (RCoSub a0) = case substParamsInstDCo d e0 ur ts te a0 of
    Refl -> Refl
substParamsInstDRCo d e0 ur ts te (RCoNew _ a1) = case substParamsInstDTys d e0 ur ts te a1 of
    Refl -> Refl
substParamsInstDRCo d e0 ur ts te (RCoArr a0 a1 a2) = case substParamsInstDTy d e0 ur ts te a0 of
    Refl -> case substParamsInstDRCo d e0 ur ts te a1 of
        Refl -> case substParamsInstDRCo d e0 ur ts te a2 of
            Refl -> Refl
substParamsInstDRCo d e0 ur ts te (RCoAll a0 a1 a2) = case shiftCohRepl Zero (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0 of
    Refl -> case shiftSubstArgs Zero d LEZero (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts of
        Refl -> case substParamsInstDTy d e0 ur ts te a0 of
            Refl -> case substParamsInstDK d e0 ur ts te a1 of
                Refl -> case substParamsInstDRCo (Succ d) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) (typeEntryShift ts d te) a2 of
                    Refl -> Refl
substParamsInstDRCo d e0 ur ts te (RCoExists _ a1) = case substParamsInstDRCo d e0 ur ts te a1 of
    Refl -> Refl
substParamsInstDRCo d e0 ur ts te (RCoPi _ _ a2 a3) = case shiftCohRepl Zero (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0 of
    Refl -> case shiftSubstArgs Zero d LEZero (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts of
        Refl -> case substParamsInstDTy d e0 ur ts te a2 of
            Refl -> case substParamsInstDRCo (Succ d) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) (typeEntryShift ts d te) a3 of
                Refl -> Refl
substParamsInstDRCo d e0 ur ts te (RCoPiD _ _ a2 a3) = case shiftCohRepl Zero (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0 of
    Refl -> case shiftSubstArgs Zero d LEZero (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts of
        Refl -> case substParamsInstDCo d e0 ur ts te a2 of
            Refl -> case substParamsInstDRCo (Succ d) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) (typeEntryShift ts d te) a3 of
                Refl -> Refl
substParamsInstDRCo d e0 ur ts te (RCoCon _ a1) = case substParamsInstDRArgs d e0 ur ts te a1 of
    Refl -> Refl
substParamsInstDRCo d e0 ur ts te (RCoApp a0 a1) = case substParamsInstDRCo d e0 ur ts te a0 of
    Refl -> case substParamsInstDCo d e0 ur ts te a1 of
        Refl -> Refl
substParamsInstDRCo d e0 ur ts te (RCoDom a0) = case substParamsInstDRCo d e0 ur ts te a0 of
    Refl -> Refl
substParamsInstDRCo d e0 ur ts te (RCoCod a0) = case substParamsInstDRCo d e0 ur ts te a0 of
    Refl -> Refl
substParamsInstDRCo d e0 ur ts te (RCoInst a0 a1) = case substParamsInstDRCo d e0 ur ts te a0 of
    Refl -> case substParamsInstDTy d e0 ur ts te a1 of
        Refl -> Refl
substParamsInstDRCo d e0 ur ts te (RCoInstK a0 a1) = case substParamsInstDRCo d e0 ur ts te a0 of
    Refl -> case substParamsInstDTy d e0 ur ts te a1 of
        Refl -> Refl
substParamsInstDRCo d e0 ur ts te (RCoInstArr a0 a1) = case substParamsInstDRCo d e0 ur ts te a0 of
    Refl -> case substParamsInstDTy d e0 ur ts te a1 of
        Refl -> Refl
substParamsInstDRCo d e0 ur ts te (RCoFunDom a0) = case substParamsInstDRCo d e0 ur ts te a0 of
    Refl -> Refl
substParamsInstDRCo d e0 ur ts te (RCoFunInst a0 a1) = case substParamsInstDRCo d e0 ur ts te a0 of
    Refl -> case substParamsInstDE d e0 ur ts te a1 of
        Refl -> Refl
substParamsInstDRCo d e0 ur ts te (RCoPiDom a0) = case substParamsInstDRCo d e0 ur ts te a0 of
    Refl -> Refl
substParamsInstDRCo d e0 ur ts te (RCoInstR a0 a1) = case substParamsInstDRCo d e0 ur ts te a0 of
    Refl -> case substParamsInstDE d e0 ur ts te a1 of
        Refl -> Refl
substParamsInstDRCo d e0 ur ts te (RCoCoInst a0 a1) = case substParamsInstDRCo d e0 ur ts te a0 of
    Refl -> case substParamsInstDCo d e0 ur ts te a1 of
        Refl -> Refl
substParamsInstDRCo d e0 ur ts te (RCoRCoArrL a0) = case substParamsInstDRCo d e0 ur ts te a0 of
    Refl -> Refl
substParamsInstDRCo d e0 ur ts te (RCoRCoArrR a0) = case substParamsInstDRCo d e0 ur ts te a0 of
    Refl -> Refl
substParamsInstDRCo d e0 ur ts te (RCoRCoInst a0 a1) = case substParamsInstDRCo d e0 ur ts te a0 of
    Refl -> case substParamsInstDRCo d e0 ur ts te a1 of
        Refl -> Refl
substParamsInstDRCo d e0 ur ts te (RCoField _ _ a2 a3 a4 a5) = case substParamsInstDTys d e0 ur ts te a2 of
    Refl -> case substParamsInstDRArgs d e0 ur ts te a3 of
        Refl -> case substParamsInstDEs d e0 ur ts te a4 of
            Refl -> case substParamsInstDRCo d e0 ur ts te a5 of
                Refl -> Refl

substParamsInstDRArg :: foreach (d :: Nat) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Arg) -> argCo (argAt ts d) :~: (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) -> foreach (t :: RArg) -> substRArg d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) (substParamsRArgD (Succ d) ts t) :~: substParamsRArgD d (substArgs d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts) t
substParamsInstDRArg d e0 ur ts te (RANom a0) = case substParamsInstDCo d e0 ur ts te a0 of
    Refl -> Refl
substParamsInstDRArg d e0 ur ts te (RARep a0) = case substParamsInstDRCo d e0 ur ts te a0 of
    Refl -> Refl
substParamsInstDRArg d e0 ur ts te (RAPhant a0 a1) = case substParamsInstDTy d e0 ur ts te a0 of
    Refl -> case substParamsInstDTy d e0 ur ts te a1 of
        Refl -> Refl

substParamsInstDRArgs :: foreach (d :: Nat) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Arg) -> argCo (argAt ts d) :~: (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) -> foreach (t :: List RArg) -> substRArgs d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) (substParamsRArgsD (Succ d) ts t) :~: substParamsRArgsD d (substArgs d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts) t
substParamsInstDRArgs _ _ _ _ _ [] = Refl
substParamsInstDRArgs d e0 ur ts te (a : as) = case substParamsInstDRArg d e0 ur ts te a of
    Refl -> case substParamsInstDRArgs d e0 ur ts te as of
        Refl -> Refl

substParamsInstDE :: foreach (d :: Nat) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Arg) -> argCo (argAt ts d) :~: (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) -> foreach (t :: Expr) -> substE d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) (substParamsED (Succ d) ts t) :~: substParamsED d (substArgs d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts) t
substParamsInstDE d e0 ur ts _ (EVar x) = case substUnreflect d (RANom (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))) e0 (argTy (argAt ts x)) ur of
    Refl -> case substArgTyAt d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts x of
        Refl -> Refl
substParamsInstDE _ _ _ _ _ (EMatch _) = Refl
substParamsInstDE d e0 ur ts te (ELam a0 a1) = case shiftCohRepl Zero (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0 of
    Refl -> case shiftSubstArgs Zero d LEZero (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts of
        Refl -> case substParamsInstDTy d e0 ur ts te a0 of
            Refl -> case substParamsInstDE (Succ d) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) (typeEntryShift ts d te) a1 of
                Refl -> Refl
substParamsInstDE d e0 ur ts te (ELamR _ a1 a2) = case shiftCohRepl Zero (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0 of
    Refl -> case shiftSubstArgs Zero d LEZero (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts of
        Refl -> case substParamsInstDTy d e0 ur ts te a1 of
            Refl -> case substParamsInstDE (Succ d) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) (typeEntryShift ts d te) a2 of
                Refl -> Refl
substParamsInstDE d e0 ur ts te (EApp a0 a1) = case substParamsInstDE d e0 ur ts te a0 of
    Refl -> case substParamsInstDE d e0 ur ts te a1 of
        Refl -> Refl
substParamsInstDE d e0 ur ts te (ETLam a0 a1) = case shiftCohRepl Zero (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0 of
    Refl -> case shiftSubstArgs Zero d LEZero (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts of
        Refl -> case substParamsInstDK d e0 ur ts te a0 of
            Refl -> case substParamsInstDE (Succ d) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) (typeEntryShift ts d te) a1 of
                Refl -> Refl
substParamsInstDE d e0 ur ts te (ETApp a0 a1) = case substParamsInstDE d e0 ur ts te a0 of
    Refl -> case substParamsInstDTy d e0 ur ts te a1 of
        Refl -> Refl
substParamsInstDE d e0 ur ts te (ECoLam a0 a1 a2) = case shiftCohRepl Zero (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0 of
    Refl -> case shiftSubstArgs Zero d LEZero (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts of
        Refl -> case substParamsInstDTy d e0 ur ts te a0 of
            Refl -> case substParamsInstDTy d e0 ur ts te a1 of
                Refl -> case substParamsInstDE (Succ d) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) (typeEntryShift ts d te) a2 of
                    Refl -> Refl
substParamsInstDE d e0 ur ts te (ECoLamR a0 a1 a2) = case shiftCohRepl Zero (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0 of
    Refl -> case shiftSubstArgs Zero d LEZero (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts of
        Refl -> case substParamsInstDTy d e0 ur ts te a0 of
            Refl -> case substParamsInstDTy d e0 ur ts te a1 of
                Refl -> case substParamsInstDE (Succ d) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) (typeEntryShift ts d te) a2 of
                    Refl -> Refl
substParamsInstDE d e0 ur ts te (EPack a0 a1 a2) = case substParamsInstDTy d e0 ur ts te a0 of
    Refl -> case substParamsInstDTy d e0 ur ts te a1 of
        Refl -> case substParamsInstDE d e0 ur ts te a2 of
            Refl -> Refl
substParamsInstDE d e0 ur ts te (EUnpack a0 a1 a2 a3) = case shiftCohRepl Zero (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0 of
    Refl -> case shiftSubstArgs Zero d LEZero (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts of
        Refl -> case shiftCohRepl Zero (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (shiftE Zero e0) of
            Refl -> case shiftSubstArgs Zero (Succ d) LEZero (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (shiftE Zero e0)) (ArgTy (TVar Zero) : shiftArgs Zero ts) of
                Refl -> case substParamsInstDTy d e0 ur ts te a0 of
                    Refl -> case substParamsInstDE d e0 ur ts te a1 of
                        Refl -> case substParamsInstDTy d e0 ur ts te a2 of
                            Refl -> case substParamsInstDE (Succ (Succ d)) (shiftE Zero (shiftE Zero e0)) (shiftUR Zero (shiftE Zero e0) (shiftUR Zero e0 ur)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) (typeEntryShift (ArgTy (TVar Zero) : shiftArgs Zero ts) (Succ d) (typeEntryShift ts d te)) a3 of
                                Refl -> Refl
substParamsInstDE d e0 ur ts te (EObservedCase a0 a1 a2 a3 a4) = case shiftCohRepl Zero (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0 of
    Refl -> case shiftSubstArgs Zero d LEZero (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts of
        Refl -> case shiftCohRepl Zero (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (shiftE Zero e0) of
            Refl -> case shiftSubstArgs Zero (Succ d) LEZero (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (shiftE Zero e0)) (ArgTy (TVar Zero) : shiftArgs Zero ts) of
                Refl -> case substParamsInstDTy d e0 ur ts te a0 of
                    Refl -> case substParamsInstDE d e0 ur ts te a1 of
                        Refl -> case substParamsInstDE d e0 ur ts te a2 of
                            Refl -> case substParamsInstDTy d e0 ur ts te a3 of
                                Refl -> case substParamsInstDEs (Succ (Succ d)) (shiftE Zero (shiftE Zero e0)) (shiftUR Zero (shiftE Zero e0) (shiftUR Zero e0 ur)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) (typeEntryShift (ArgTy (TVar Zero) : shiftArgs Zero ts) (Succ d) (typeEntryShift ts d te)) a4 of
                                    Refl -> Refl
substParamsInstDE d e0 ur ts te (EObservedField a0 a1 a2) = case substParamsInstDTy d e0 ur ts te a0 of
    Refl -> case substParamsInstDE d e0 ur ts te a1 of
        Refl -> case substParamsInstDE d e0 ur ts te a2 of
            Refl -> Refl
substParamsInstDE d e0 ur ts te (EPrivateField a0 a1 a2) = case substParamsInstDTy d e0 ur ts te a0 of
    Refl -> case substParamsInstDE d e0 ur ts te a1 of
        Refl -> case substParamsInstDE d e0 ur ts te a2 of
            Refl -> Refl
substParamsInstDE d e0 ur ts te (EUnpackNested a0 a1 a2 a3) = case shiftCohRepl Zero (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0 of
    Refl -> case shiftSubstArgs Zero d LEZero (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts of
        Refl -> case shiftCohRepl Zero (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (shiftE Zero e0) of
            Refl -> case shiftSubstArgs Zero (Succ d) LEZero (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (shiftE Zero e0)) (ArgTy (TVar Zero) : shiftArgs Zero ts) of
                Refl -> case substParamsInstDTy d e0 ur ts te a0 of
                    Refl -> case substParamsInstDE d e0 ur ts te a1 of
                        Refl -> case substParamsInstDTy d e0 ur ts te a2 of
                            Refl -> case substParamsInstDEs (Succ (Succ d)) (shiftE Zero (shiftE Zero e0)) (shiftUR Zero (shiftE Zero e0) (shiftUR Zero e0 ur)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) (typeEntryShift (ArgTy (TVar Zero) : shiftArgs Zero ts) (Succ d) (typeEntryShift ts d te)) a3 of
                                Refl -> Refl
substParamsInstDE d e0 ur ts te (EUnpackCase a0 a1 a2 a3) = case shiftCohRepl Zero (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0 of
    Refl -> case shiftSubstArgs Zero d LEZero (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts of
        Refl -> case substParamsInstDTy d e0 ur ts te a0 of
            Refl -> case substParamsInstDE d e0 ur ts te a1 of
                Refl -> case substParamsInstDTy d e0 ur ts te a2 of
                    Refl -> case substParamsInstDEs (Succ d) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) (typeEntryShift ts d te) a3 of
                        Refl -> Refl
substParamsInstDE d e0 ur ts te (EUnpackPack a0 a1 a2 a3) = case shiftCohRepl Zero (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0 of
    Refl -> case shiftSubstArgs Zero d LEZero (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts of
        Refl -> case shiftCohRepl Zero (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (shiftE Zero e0) of
            Refl -> case shiftSubstArgs Zero (Succ d) LEZero (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (shiftE Zero e0)) (ArgTy (TVar Zero) : shiftArgs Zero ts) of
                Refl -> case substParamsInstDTy d e0 ur ts te a0 of
                    Refl -> case substParamsInstDTy d e0 ur ts te a1 of
                        Refl -> case substParamsInstDE d e0 ur ts te a2 of
                            Refl -> case substParamsInstDE (Succ (Succ d)) (shiftE Zero (shiftE Zero e0)) (shiftUR Zero (shiftE Zero e0) (shiftUR Zero e0 ur)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) (typeEntryShift (ArgTy (TVar Zero) : shiftArgs Zero ts) (Succ d) (typeEntryShift ts d te)) a3 of
                                Refl -> Refl
substParamsInstDE d e0 ur ts te (ECoApp a0 a1) = case substParamsInstDE d e0 ur ts te a0 of
    Refl -> case substParamsInstDCo d e0 ur ts te a1 of
        Refl -> Refl
substParamsInstDE d e0 ur ts te (ECoAppR a0 a1) = case substParamsInstDE d e0 ur ts te a0 of
    Refl -> case substParamsInstDRCo d e0 ur ts te a1 of
        Refl -> Refl
substParamsInstDE d e0 ur ts te (ECast a0 a1) = case substParamsInstDE d e0 ur ts te a0 of
    Refl -> case substParamsInstDCo d e0 ur ts te a1 of
        Refl -> Refl
substParamsInstDE d e0 ur ts te (ECastR a0 a1) = case substParamsInstDE d e0 ur ts te a0 of
    Refl -> case substParamsInstDRCo d e0 ur ts te a1 of
        Refl -> Refl
substParamsInstDE d e0 ur ts te (ECon _ _ a2 _ a4 a5 a6) = case substParamsInstDTys d e0 ur ts te a2 of
    Refl -> case substParamsInstDTys d e0 ur ts te a4 of
        Refl -> case substParamsInstDRArgs d e0 ur ts te a5 of
            Refl -> case substParamsInstDEs d e0 ur ts te a6 of
                Refl -> Refl
substParamsInstDE d e0 ur ts te (ECaseLit a0 a1 _ a3 a4) = case shiftCohRepl Zero (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0 of
    Refl -> case shiftSubstArgs Zero d LEZero (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts of
        Refl -> case substParamsInstDE d e0 ur ts te a0 of
            Refl -> case substParamsInstDTy d e0 ur ts te a1 of
                Refl -> case substParamsInstDEs (Succ d) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) (typeEntryShift ts d te) a3 of
                    Refl -> case substParamsInstDE (Succ d) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) (typeEntryShift ts d te) a4 of
                        Refl -> Refl
substParamsInstDE d e0 ur ts te (ECase a0 a1 a2) = case substParamsInstDE d e0 ur ts te a0 of
    Refl -> case substParamsInstDTy d e0 ur ts te a1 of
        Refl -> case substParamsInstDEs d e0 ur ts te a2 of
            Refl -> Refl
substParamsInstDE d e0 ur ts te (ECaseMatch a0 a1 a2 a3) = case substParamsInstDE d e0 ur ts te a0 of
    Refl -> case substParamsInstDTy d e0 ur ts te a1 of
        Refl -> case substParamsInstDE d e0 ur ts te a2 of
            Refl -> case substParamsInstDE d e0 ur ts te a3 of
                Refl -> Refl
substParamsInstDE d e0 ur ts te (ECaseR a0 a1 a2 a3 a4) = case substParamsInstDTy d e0 ur ts te a0 of
    Refl -> case substParamsInstDE d e0 ur ts te a1 of
        Refl -> case substParamsInstDCo d e0 ur ts te a2 of
            Refl -> case substParamsInstDTy d e0 ur ts te a3 of
                Refl -> case substParamsInstDEs d e0 ur ts te a4 of
                    Refl -> Refl
substParamsInstDE d e0 ur ts te (ELet a0 a1 a2) = case shiftCohRepl Zero (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0 of
    Refl -> case shiftSubstArgs Zero d LEZero (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts of
        Refl -> case substParamsInstDTy d e0 ur ts te a0 of
            Refl -> case substParamsInstDE d e0 ur ts te a1 of
                Refl -> case substParamsInstDE (Succ d) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) (typeEntryShift ts d te) a2 of
                    Refl -> Refl
substParamsInstDE d e0 ur ts te (EFix a0 a1) = case shiftCohRepl Zero (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0 of
    Refl -> case shiftSubstArgs Zero d LEZero (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts of
        Refl -> case substParamsInstDTy d e0 ur ts te a0 of
            Refl -> case substParamsInstDE (Succ d) (shiftE Zero e0) (shiftUR Zero e0 ur) (ArgTy (TVar Zero) : shiftArgs Zero ts) (typeEntryShift ts d te) a1 of
                Refl -> Refl
substParamsInstDE _ _ _ _ _ (ELit _) = Refl
substParamsInstDE d e0 ur ts te (ETy a0) = case substParamsInstDTy d e0 ur ts te a0 of
    Refl -> Refl
substParamsInstDE d e0 ur ts te (EAbsurd a0 a1) = case substParamsInstDTy d e0 ur ts te a0 of
    Refl -> case substParamsInstDCo d e0 ur ts te a1 of
        Refl -> Refl

substParamsInstDEs :: foreach (d :: Nat) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Arg) -> argCo (argAt ts d) :~: (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) -> foreach (t :: List Expr) -> substEs d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) (substParamsEsD (Succ d) ts t) :~: substParamsEsD d (substArgs d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts) t
substParamsInstDEs _ _ _ _ _ [] = Refl
substParamsInstDEs d e0 ur ts te (a : as) = case substParamsInstDE d e0 ur ts te a of
    Refl -> case substParamsInstDEs d e0 ur ts te as of
        Refl -> Refl
substParamsShiftDK :: foreach (d :: Nat) (c :: Nat) (u :: Arg) (ts :: List Arg) (ts' :: List Arg) (t :: Kind) -> InsertList (addNat d c) u ts ts' -> substParamsKindD d ts' (shiftKind (addNat d c) t) :~: substParamsKindD d ts t
substParamsShiftDK _ _ _ _ _ KType _ = Refl
substParamsShiftDK _ _ _ _ _ (KUnboxed _) _ = Refl
substParamsShiftDK d c u ts ts' (KTy a0) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> Refl
substParamsShiftDK d c u ts ts' (KFun a0 a1 a2) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDK d c u ts ts' a1 ins of
        Refl -> case substParamsShiftDK (Succ d) c (shiftArg Zero u) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a2 (InsLS (insertListShift (addNat d c) u ts ts' ins)) of
            Refl -> Refl

substParamsShiftDTy :: foreach (d :: Nat) (c :: Nat) (u :: Arg) (ts :: List Arg) (ts' :: List Arg) (t :: Ty) -> InsertList (addNat d c) u ts ts' -> substParamsD d ts' (shiftTy (addNat d c) t) :~: substParamsD d ts t
substParamsShiftDTy d c _ ts ts' (TVar x) ins = case insertArgAt (addNat d c) ts ts' x ins of
    Refl -> Refl
substParamsShiftDTy _ _ _ _ _ TMatchability _ = Refl
substParamsShiftDTy d c u ts ts' (THidden a0) ins = case substParamsShiftDE d c u ts ts' a0 ins of
    Refl -> Refl
substParamsShiftDTy d c u ts ts' (TArr a0 a1 a2) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDTy d c u ts ts' a1 ins of
        Refl -> case substParamsShiftDTy d c u ts ts' a2 ins of
            Refl -> Refl
substParamsShiftDTy d c u ts ts' (TAll a0 a1 a2) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDK d c u ts ts' a1 ins of
        Refl -> case substParamsShiftDTy (Succ d) c (shiftArg Zero u) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a2 (InsLS (insertListShift (addNat d c) u ts ts' ins)) of
            Refl -> Refl
substParamsShiftDTy d c u ts ts' (TExists _ a1 a2) ins = case substParamsShiftDK d c u ts ts' a1 ins of
    Refl -> case substParamsShiftDTy (Succ d) c (shiftArg Zero u) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a2 (InsLS (insertListShift (addNat d c) u ts ts' ins)) of
        Refl -> Refl
substParamsShiftDTy d c u ts ts' (TPi _ a1 a2) ins = case substParamsShiftDTy d c u ts ts' a1 ins of
    Refl -> case substParamsShiftDTy (Succ d) c (shiftArg Zero u) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a2 (InsLS (insertListShift (addNat d c) u ts ts' ins)) of
        Refl -> Refl
substParamsShiftDTy d c u ts ts' (TCoArr a0 a1 a2) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDTy d c u ts ts' a1 ins of
        Refl -> case substParamsShiftDTy (Succ d) c (shiftArg Zero u) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a2 (InsLS (insertListShift (addNat d c) u ts ts' ins)) of
            Refl -> Refl
substParamsShiftDTy d c u ts ts' (TCoArrR a0 a1 a2) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDTy d c u ts ts' a1 ins of
        Refl -> case substParamsShiftDTy (Succ d) c (shiftArg Zero u) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a2 (InsLS (insertListShift (addNat d c) u ts ts' ins)) of
            Refl -> Refl
substParamsShiftDTy _ _ _ _ _ (TCon _) _ = Refl
substParamsShiftDTy d c u ts ts' (TFam _ a1) ins = case substParamsShiftDTys d c u ts ts' a1 ins of
    Refl -> Refl
substParamsShiftDTy _ _ _ _ _ (TPrim _) _ = Refl
substParamsShiftDTy d c u ts ts' (TApp a0 a1) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDTy d c u ts ts' a1 ins of
        Refl -> Refl
substParamsShiftDTy d c u ts ts' (TCast a0 a1) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDRCo d c u ts ts' a1 ins of
        Refl -> Refl
substParamsShiftDTy d c u ts ts' (TCo a0) ins = case substParamsShiftDCo d c u ts ts' a0 ins of
    Refl -> Refl
substParamsShiftDTy d c u ts ts' (TPro _ _ a2 a3) ins = case substParamsShiftDTys d c u ts ts' a2 ins of
    Refl -> case substParamsShiftDTys d c u ts ts' a3 ins of
        Refl -> Refl
substParamsShiftDTy d c u ts ts' (TTm a0) ins = case substParamsShiftDE d c u ts ts' a0 ins of
    Refl -> Refl

substParamsShiftDTys :: foreach (d :: Nat) (c :: Nat) (u :: Arg) (ts :: List Arg) (ts' :: List Arg) (t :: List Ty) -> InsertList (addNat d c) u ts ts' -> substParamsListD d ts' (shiftTys (addNat d c) t) :~: substParamsListD d ts t
substParamsShiftDTys _ _ _ _ _ [] _ = Refl
substParamsShiftDTys d c u ts ts' (a : as) ins = case substParamsShiftDTy d c u ts ts' a ins of
    Refl -> case substParamsShiftDTys d c u ts ts' as ins of
        Refl -> Refl

substParamsShiftDCo :: foreach (d :: Nat) (c :: Nat) (u :: Arg) (ts :: List Arg) (ts' :: List Arg) (t :: Co) -> InsertList (addNat d c) u ts ts' -> substParamsCoD d ts' (shiftCo (addNat d c) t) :~: substParamsCoD d ts t
substParamsShiftDCo d c _ ts ts' (CoVar x) ins = coVarBelowShift d c ts ts' x ins
substParamsShiftDCo d c u ts ts' (CoRefl a0) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> Refl
substParamsShiftDCo d c u ts ts' (CoSym a0) ins = case substParamsShiftDCo d c u ts ts' a0 ins of
    Refl -> Refl
substParamsShiftDCo d c u ts ts' (CoTrans a0 a1) ins = case substParamsShiftDCo d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDCo d c u ts ts' a1 ins of
        Refl -> Refl
substParamsShiftDCo d c u ts ts' (CoCon _ a1) ins = case substParamsShiftDCos d c u ts ts' a1 ins of
    Refl -> Refl
substParamsShiftDCo d c u ts ts' (CoFamily _ _ a2 a3) ins = case substParamsShiftDTys d c u ts ts' a2 ins of
    Refl -> case substParamsShiftDTys d c u ts ts' a3 ins of
        Refl -> Refl
substParamsShiftDCo d c u ts ts' (CoFamilyCong _ a1) ins = case substParamsShiftDCos d c u ts ts' a1 ins of
    Refl -> Refl
substParamsShiftDCo d c u ts ts' (CoApp a0 a1) ins = case substParamsShiftDCo d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDCo d c u ts ts' a1 ins of
        Refl -> Refl
substParamsShiftDCo d c u ts ts' (CoAppL a0) ins = case substParamsShiftDCo d c u ts ts' a0 ins of
    Refl -> Refl
substParamsShiftDCo d c u ts ts' (CoAppR a0) ins = case substParamsShiftDCo d c u ts ts' a0 ins of
    Refl -> Refl
substParamsShiftDCo d c u ts ts' (CoPro _ _ a2 a3) ins = case substParamsShiftDTys d c u ts ts' a2 ins of
    Refl -> case substParamsShiftDCos d c u ts ts' a3 ins of
        Refl -> Refl
substParamsShiftDCo d c u ts ts' (CoStep a0 a1) ins = case substParamsShiftDE d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDE d c u ts ts' a1 ins of
        Refl -> Refl
substParamsShiftDCo d c u ts ts' (CoNth _ a1) ins = case substParamsShiftDCo d c u ts ts' a1 ins of
    Refl -> Refl
substParamsShiftDCo d c u ts ts' (CoField _ _ a2 a3 a4 a5) ins = case substParamsShiftDTys d c u ts ts' a2 ins of
    Refl -> case substParamsShiftDRArgs d c u ts ts' a3 ins of
        Refl -> case substParamsShiftDEs d c u ts ts' a4 ins of
            Refl -> case substParamsShiftDCo d c u ts ts' a5 ins of
                Refl -> Refl
substParamsShiftDCo d c u ts ts' (CoCall a0 a1) ins = case substParamsShiftDE d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDCos d c u ts ts' a1 ins of
        Refl -> Refl
substParamsShiftDCo d c u ts ts' (CoCase a0 a1 a2) ins = case substParamsShiftDCo d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDCo d c u ts ts' a1 ins of
        Refl -> case substParamsShiftDCos d c u ts ts' a2 ins of
            Refl -> Refl
substParamsShiftDCo d c u ts ts' (CoCaseR a0 a1 a2 a3 a4 a5) ins = case substParamsShiftDCo d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDCo d c u ts ts' a1 ins of
        Refl -> case substParamsShiftDCo d c u ts ts' a2 ins of
            Refl -> case substParamsShiftDCo d c u ts ts' a3 ins of
                Refl -> case substParamsShiftDCo d c u ts ts' a4 ins of
                    Refl -> case substParamsShiftDCos d c u ts ts' a5 ins of
                        Refl -> Refl
substParamsShiftDCo d c u ts ts' (CoFieldR _ _ a2 a3 a4 a5) ins = case substParamsShiftDTys d c u ts ts' a2 ins of
    Refl -> case substParamsShiftDRArgs d c u ts ts' a3 ins of
        Refl -> case substParamsShiftDEs d c u ts ts' a4 ins of
            Refl -> case substParamsShiftDRCo d c u ts ts' a5 ins of
                Refl -> Refl
substParamsShiftDCo d c u ts ts' (CoCoArrL a0) ins = case substParamsShiftDRCo d c u ts ts' a0 ins of
    Refl -> Refl
substParamsShiftDCo d c u ts ts' (CoCoArrR a0) ins = case substParamsShiftDRCo d c u ts ts' a0 ins of
    Refl -> Refl
substParamsShiftDCo d c u ts ts' (CoAllDom a0) ins = case substParamsShiftDRCo d c u ts ts' a0 ins of
    Refl -> Refl
substParamsShiftDCo d c u ts ts' (CoArr a0 a1 a2) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDCo d c u ts ts' a1 ins of
        Refl -> case substParamsShiftDCo d c u ts ts' a2 ins of
            Refl -> Refl
substParamsShiftDCo d c u ts ts' (CoAllIndexDom a0 a1 a2 a3) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDTy d c u ts ts' a1 ins of
        Refl -> case substParamsShiftDCo d c u ts ts' a2 ins of
            Refl -> case substParamsShiftDTy d c u ts ts' a3 ins of
                Refl -> Refl
substParamsShiftDCo d c u ts ts' (CoAllFunFlag a0 a1 a2 a3 a4) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDCo d c u ts ts' a1 ins of
        Refl -> case substParamsShiftDK d c u ts ts' a2 ins of
            Refl -> case substParamsShiftDK (Succ d) c (shiftArg Zero u) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a3 (InsLS (insertListShift (addNat d c) u ts ts' ins)) of
                Refl -> case substParamsShiftDTy d c u ts ts' a4 ins of
                    Refl -> Refl
substParamsShiftDCo d c u ts ts' (CoAllFunBody a0 a1 a2 a3 a4) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDCo d c u ts ts' a1 ins of
        Refl -> case substParamsShiftDK d c u ts ts' a2 ins of
            Refl -> case substParamsShiftDK (Succ d) c (shiftArg Zero u) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a3 (InsLS (insertListShift (addNat d c) u ts ts' ins)) of
                Refl -> case substParamsShiftDTy (Succ d) c (shiftArg Zero u) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a4 (InsLS (insertListShift (addNat d c) u ts ts' ins)) of
                    Refl -> Refl
substParamsShiftDCo d c u ts ts' (CoAll a0 a1 a2) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDK d c u ts ts' a1 ins of
        Refl -> case substParamsShiftDCo (Succ d) c (shiftArg Zero u) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a2 (InsLS (insertListShift (addNat d c) u ts ts' ins)) of
            Refl -> Refl
substParamsShiftDCo d c u ts ts' (CoExists _ a1) ins = case substParamsShiftDCo d c u ts ts' a1 ins of
    Refl -> Refl
substParamsShiftDCo d c u ts ts' (CoPi _ _ a2 a3) ins = case substParamsShiftDTy d c u ts ts' a2 ins of
    Refl -> case substParamsShiftDCo (Succ d) c (shiftArg Zero u) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a3 (InsLS (insertListShift (addNat d c) u ts ts' ins)) of
        Refl -> Refl
substParamsShiftDCo d c u ts ts' (CoPiD _ _ a2 a3) ins = case substParamsShiftDCo d c u ts ts' a2 ins of
    Refl -> case substParamsShiftDCo (Succ d) c (shiftArg Zero u) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a3 (InsLS (insertListShift (addNat d c) u ts ts' ins)) of
        Refl -> Refl
substParamsShiftDCo d c u ts ts' (CoPiDom a0) ins = case substParamsShiftDCo d c u ts ts' a0 ins of
    Refl -> Refl
substParamsShiftDCo d c u ts ts' (CoDom a0) ins = case substParamsShiftDCo d c u ts ts' a0 ins of
    Refl -> Refl
substParamsShiftDCo d c u ts ts' (CoCod a0) ins = case substParamsShiftDCo d c u ts ts' a0 ins of
    Refl -> Refl
substParamsShiftDCo d c u ts ts' (CoInst a0 a1) ins = case substParamsShiftDCo d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDCo d c u ts ts' a1 ins of
        Refl -> Refl
substParamsShiftDCo d c u ts ts' (CoInstR a0 a1) ins = case substParamsShiftDCo d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDCo d c u ts ts' a1 ins of
        Refl -> Refl
substParamsShiftDCo d c u ts ts' (CoCoInst a0 a1 a2) ins = case substParamsShiftDCo d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDCo d c u ts ts' a1 ins of
        Refl -> case substParamsShiftDCo d c u ts ts' a2 ins of
            Refl -> Refl
substParamsShiftDCo d c u ts ts' (CoGRefl a0 a1) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDCo d c u ts ts' a1 ins of
        Refl -> Refl
substParamsShiftDCo d c u ts ts' (CoGReflFun a0 a1) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDRCo d c u ts ts' a1 ins of
        Refl -> Refl

substParamsShiftDCos :: foreach (d :: Nat) (c :: Nat) (u :: Arg) (ts :: List Arg) (ts' :: List Arg) (t :: List Co) -> InsertList (addNat d c) u ts ts' -> substParamsCosD d ts' (shiftCos (addNat d c) t) :~: substParamsCosD d ts t
substParamsShiftDCos _ _ _ _ _ [] _ = Refl
substParamsShiftDCos d c u ts ts' (a : as) ins = case substParamsShiftDCo d c u ts ts' a ins of
    Refl -> case substParamsShiftDCos d c u ts ts' as ins of
        Refl -> Refl

substParamsShiftDRCo :: foreach (d :: Nat) (c :: Nat) (u :: Arg) (ts :: List Arg) (ts' :: List Arg) (t :: RCo) -> InsertList (addNat d c) u ts ts' -> substParamsRCoD d ts' (shiftRCo (addNat d c) t) :~: substParamsRCoD d ts t
substParamsShiftDRCo d c _ ts ts' (RCoVar x) ins = rcoVarBelowShift d c ts ts' x ins
substParamsShiftDRCo d c u ts ts' (RCoRefl a0) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> Refl
substParamsShiftDRCo d c u ts ts' (RCoReplay a0 a1 a2 a3) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDTy d c u ts ts' a1 ins of
        Refl -> case substParamsShiftDE d c u ts ts' a2 ins of
            Refl -> case substParamsShiftDE d c u ts ts' a3 ins of
                Refl -> Refl
substParamsShiftDRCo d c u ts ts' (RCoPackPush a0 a1 a2 a3) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDTy d c u ts ts' a1 ins of
        Refl -> case substParamsShiftDE d c u ts ts' a2 ins of
            Refl -> case substParamsShiftDRCo d c u ts ts' a3 ins of
                Refl -> Refl
substParamsShiftDRCo d c u ts ts' (RCoSym a0) ins = case substParamsShiftDRCo d c u ts ts' a0 ins of
    Refl -> Refl
substParamsShiftDRCo d c u ts ts' (RCoTrans a0 a1) ins = case substParamsShiftDRCo d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDRCo d c u ts ts' a1 ins of
        Refl -> Refl
substParamsShiftDRCo d c u ts ts' (RCoSub a0) ins = case substParamsShiftDCo d c u ts ts' a0 ins of
    Refl -> Refl
substParamsShiftDRCo d c u ts ts' (RCoNew _ a1) ins = case substParamsShiftDTys d c u ts ts' a1 ins of
    Refl -> Refl
substParamsShiftDRCo d c u ts ts' (RCoArr a0 a1 a2) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDRCo d c u ts ts' a1 ins of
        Refl -> case substParamsShiftDRCo d c u ts ts' a2 ins of
            Refl -> Refl
substParamsShiftDRCo d c u ts ts' (RCoAll a0 a1 a2) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDK d c u ts ts' a1 ins of
        Refl -> case substParamsShiftDRCo (Succ d) c (shiftArg Zero u) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a2 (InsLS (insertListShift (addNat d c) u ts ts' ins)) of
            Refl -> Refl
substParamsShiftDRCo d c u ts ts' (RCoExists _ a1) ins = case substParamsShiftDRCo d c u ts ts' a1 ins of
    Refl -> Refl
substParamsShiftDRCo d c u ts ts' (RCoPi _ _ a2 a3) ins = case substParamsShiftDTy d c u ts ts' a2 ins of
    Refl -> case substParamsShiftDRCo (Succ d) c (shiftArg Zero u) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a3 (InsLS (insertListShift (addNat d c) u ts ts' ins)) of
        Refl -> Refl
substParamsShiftDRCo d c u ts ts' (RCoPiD _ _ a2 a3) ins = case substParamsShiftDCo d c u ts ts' a2 ins of
    Refl -> case substParamsShiftDRCo (Succ d) c (shiftArg Zero u) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a3 (InsLS (insertListShift (addNat d c) u ts ts' ins)) of
        Refl -> Refl
substParamsShiftDRCo d c u ts ts' (RCoCon _ a1) ins = case substParamsShiftDRArgs d c u ts ts' a1 ins of
    Refl -> Refl
substParamsShiftDRCo d c u ts ts' (RCoApp a0 a1) ins = case substParamsShiftDRCo d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDCo d c u ts ts' a1 ins of
        Refl -> Refl
substParamsShiftDRCo d c u ts ts' (RCoDom a0) ins = case substParamsShiftDRCo d c u ts ts' a0 ins of
    Refl -> Refl
substParamsShiftDRCo d c u ts ts' (RCoCod a0) ins = case substParamsShiftDRCo d c u ts ts' a0 ins of
    Refl -> Refl
substParamsShiftDRCo d c u ts ts' (RCoInst a0 a1) ins = case substParamsShiftDRCo d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDTy d c u ts ts' a1 ins of
        Refl -> Refl
substParamsShiftDRCo d c u ts ts' (RCoInstK a0 a1) ins = case substParamsShiftDRCo d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDTy d c u ts ts' a1 ins of
        Refl -> Refl
substParamsShiftDRCo d c u ts ts' (RCoInstArr a0 a1) ins = case substParamsShiftDRCo d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDTy d c u ts ts' a1 ins of
        Refl -> Refl
substParamsShiftDRCo d c u ts ts' (RCoFunDom a0) ins = case substParamsShiftDRCo d c u ts ts' a0 ins of
    Refl -> Refl
substParamsShiftDRCo d c u ts ts' (RCoFunInst a0 a1) ins = case substParamsShiftDRCo d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDE d c u ts ts' a1 ins of
        Refl -> Refl
substParamsShiftDRCo d c u ts ts' (RCoPiDom a0) ins = case substParamsShiftDRCo d c u ts ts' a0 ins of
    Refl -> Refl
substParamsShiftDRCo d c u ts ts' (RCoInstR a0 a1) ins = case substParamsShiftDRCo d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDE d c u ts ts' a1 ins of
        Refl -> Refl
substParamsShiftDRCo d c u ts ts' (RCoCoInst a0 a1) ins = case substParamsShiftDRCo d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDCo d c u ts ts' a1 ins of
        Refl -> Refl
substParamsShiftDRCo d c u ts ts' (RCoRCoArrL a0) ins = case substParamsShiftDRCo d c u ts ts' a0 ins of
    Refl -> Refl
substParamsShiftDRCo d c u ts ts' (RCoRCoArrR a0) ins = case substParamsShiftDRCo d c u ts ts' a0 ins of
    Refl -> Refl
substParamsShiftDRCo d c u ts ts' (RCoRCoInst a0 a1) ins = case substParamsShiftDRCo d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDRCo d c u ts ts' a1 ins of
        Refl -> Refl
substParamsShiftDRCo d c u ts ts' (RCoField _ _ a2 a3 a4 a5) ins = case substParamsShiftDTys d c u ts ts' a2 ins of
    Refl -> case substParamsShiftDRArgs d c u ts ts' a3 ins of
        Refl -> case substParamsShiftDEs d c u ts ts' a4 ins of
            Refl -> case substParamsShiftDRCo d c u ts ts' a5 ins of
                Refl -> Refl

substParamsShiftDRArg :: foreach (d :: Nat) (c :: Nat) (u :: Arg) (ts :: List Arg) (ts' :: List Arg) (t :: RArg) -> InsertList (addNat d c) u ts ts' -> substParamsRArgD d ts' (shiftRArg (addNat d c) t) :~: substParamsRArgD d ts t
substParamsShiftDRArg d c u ts ts' (RANom a0) ins = case substParamsShiftDCo d c u ts ts' a0 ins of
    Refl -> Refl
substParamsShiftDRArg d c u ts ts' (RARep a0) ins = case substParamsShiftDRCo d c u ts ts' a0 ins of
    Refl -> Refl
substParamsShiftDRArg d c u ts ts' (RAPhant a0 a1) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDTy d c u ts ts' a1 ins of
        Refl -> Refl

substParamsShiftDRArgs :: foreach (d :: Nat) (c :: Nat) (u :: Arg) (ts :: List Arg) (ts' :: List Arg) (t :: List RArg) -> InsertList (addNat d c) u ts ts' -> substParamsRArgsD d ts' (shiftRArgs (addNat d c) t) :~: substParamsRArgsD d ts t
substParamsShiftDRArgs _ _ _ _ _ [] _ = Refl
substParamsShiftDRArgs d c u ts ts' (a : as) ins = case substParamsShiftDRArg d c u ts ts' a ins of
    Refl -> case substParamsShiftDRArgs d c u ts ts' as ins of
        Refl -> Refl

substParamsShiftDE :: foreach (d :: Nat) (c :: Nat) (u :: Arg) (ts :: List Arg) (ts' :: List Arg) (t :: Expr) -> InsertList (addNat d c) u ts ts' -> substParamsED d ts' (shiftE (addNat d c) t) :~: substParamsED d ts t
substParamsShiftDE d c _ ts ts' (EVar x) ins = case insertArgAt (addNat d c) ts ts' x ins of
    Refl -> Refl
substParamsShiftDE _ _ _ _ _ (EMatch _) _ = Refl
substParamsShiftDE d c u ts ts' (ELam a0 a1) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDE (Succ d) c (shiftArg Zero u) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a1 (InsLS (insertListShift (addNat d c) u ts ts' ins)) of
        Refl -> Refl
substParamsShiftDE d c u ts ts' (ELamR _ a1 a2) ins = case substParamsShiftDTy d c u ts ts' a1 ins of
    Refl -> case substParamsShiftDE (Succ d) c (shiftArg Zero u) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a2 (InsLS (insertListShift (addNat d c) u ts ts' ins)) of
        Refl -> Refl
substParamsShiftDE d c u ts ts' (EApp a0 a1) ins = case substParamsShiftDE d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDE d c u ts ts' a1 ins of
        Refl -> Refl
substParamsShiftDE d c u ts ts' (ETLam a0 a1) ins = case substParamsShiftDK d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDE (Succ d) c (shiftArg Zero u) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a1 (InsLS (insertListShift (addNat d c) u ts ts' ins)) of
        Refl -> Refl
substParamsShiftDE d c u ts ts' (ETApp a0 a1) ins = case substParamsShiftDE d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDTy d c u ts ts' a1 ins of
        Refl -> Refl
substParamsShiftDE d c u ts ts' (ECoLam a0 a1 a2) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDTy d c u ts ts' a1 ins of
        Refl -> case substParamsShiftDE (Succ d) c (shiftArg Zero u) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a2 (InsLS (insertListShift (addNat d c) u ts ts' ins)) of
            Refl -> Refl
substParamsShiftDE d c u ts ts' (ECoLamR a0 a1 a2) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDTy d c u ts ts' a1 ins of
        Refl -> case substParamsShiftDE (Succ d) c (shiftArg Zero u) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a2 (InsLS (insertListShift (addNat d c) u ts ts' ins)) of
            Refl -> Refl
substParamsShiftDE d c u ts ts' (EPack a0 a1 a2) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDTy d c u ts ts' a1 ins of
        Refl -> case substParamsShiftDE d c u ts ts' a2 ins of
            Refl -> Refl
substParamsShiftDE d c u ts ts' (EUnpack a0 a1 a2 a3) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDE d c u ts ts' a1 ins of
        Refl -> case substParamsShiftDTy d c u ts ts' a2 ins of
            Refl -> case substParamsShiftDE (Succ (Succ d)) c (shiftArg Zero (shiftArg Zero u)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts')) a3 (InsLS (insertListShift (addNat (Succ d) c) (shiftArg Zero u) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') (InsLS (insertListShift (addNat d c) u ts ts' ins)))) of
                Refl -> Refl
substParamsShiftDE d c u ts ts' (EObservedCase a0 a1 a2 a3 a4) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDE d c u ts ts' a1 ins of
        Refl -> case substParamsShiftDE d c u ts ts' a2 ins of
            Refl -> case substParamsShiftDTy d c u ts ts' a3 ins of
                Refl -> case substParamsShiftDEs (Succ (Succ d)) c (shiftArg Zero (shiftArg Zero u)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts')) a4 (InsLS (insertListShift (addNat (Succ d) c) (shiftArg Zero u) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') (InsLS (insertListShift (addNat d c) u ts ts' ins)))) of
                    Refl -> Refl
substParamsShiftDE d c u ts ts' (EObservedField a0 a1 a2) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDE d c u ts ts' a1 ins of
        Refl -> case substParamsShiftDE d c u ts ts' a2 ins of
            Refl -> Refl
substParamsShiftDE d c u ts ts' (EPrivateField a0 a1 a2) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDE d c u ts ts' a1 ins of
        Refl -> case substParamsShiftDE d c u ts ts' a2 ins of
            Refl -> Refl
substParamsShiftDE d c u ts ts' (EUnpackNested a0 a1 a2 a3) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDE d c u ts ts' a1 ins of
        Refl -> case substParamsShiftDTy d c u ts ts' a2 ins of
            Refl -> case substParamsShiftDEs (Succ (Succ d)) c (shiftArg Zero (shiftArg Zero u)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts')) a3 (InsLS (insertListShift (addNat (Succ d) c) (shiftArg Zero u) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') (InsLS (insertListShift (addNat d c) u ts ts' ins)))) of
                Refl -> Refl
substParamsShiftDE d c u ts ts' (EUnpackCase a0 a1 a2 a3) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDE d c u ts ts' a1 ins of
        Refl -> case substParamsShiftDTy d c u ts ts' a2 ins of
            Refl -> case substParamsShiftDEs (Succ d) c (shiftArg Zero u) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a3 (InsLS (insertListShift (addNat d c) u ts ts' ins)) of
                Refl -> Refl
substParamsShiftDE d c u ts ts' (EUnpackPack a0 a1 a2 a3) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDTy d c u ts ts' a1 ins of
        Refl -> case substParamsShiftDE d c u ts ts' a2 ins of
            Refl -> case substParamsShiftDE (Succ (Succ d)) c (shiftArg Zero (shiftArg Zero u)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts')) a3 (InsLS (insertListShift (addNat (Succ d) c) (shiftArg Zero u) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') (InsLS (insertListShift (addNat d c) u ts ts' ins)))) of
                Refl -> Refl
substParamsShiftDE d c u ts ts' (ECoApp a0 a1) ins = case substParamsShiftDE d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDCo d c u ts ts' a1 ins of
        Refl -> Refl
substParamsShiftDE d c u ts ts' (ECoAppR a0 a1) ins = case substParamsShiftDE d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDRCo d c u ts ts' a1 ins of
        Refl -> Refl
substParamsShiftDE d c u ts ts' (ECast a0 a1) ins = case substParamsShiftDE d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDCo d c u ts ts' a1 ins of
        Refl -> Refl
substParamsShiftDE d c u ts ts' (ECastR a0 a1) ins = case substParamsShiftDE d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDRCo d c u ts ts' a1 ins of
        Refl -> Refl
substParamsShiftDE d c u ts ts' (ECon _ _ a2 _ a4 a5 a6) ins = case substParamsShiftDTys d c u ts ts' a2 ins of
    Refl -> case substParamsShiftDTys d c u ts ts' a4 ins of
        Refl -> case substParamsShiftDRArgs d c u ts ts' a5 ins of
            Refl -> case substParamsShiftDEs d c u ts ts' a6 ins of
                Refl -> Refl
substParamsShiftDE d c u ts ts' (ECaseLit a0 a1 _ a3 a4) ins = case substParamsShiftDE d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDTy d c u ts ts' a1 ins of
        Refl -> case substParamsShiftDEs (Succ d) c (shiftArg Zero u) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a3 (InsLS (insertListShift (addNat d c) u ts ts' ins)) of
            Refl -> case substParamsShiftDE (Succ d) c (shiftArg Zero u) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a4 (InsLS (insertListShift (addNat d c) u ts ts' ins)) of
                Refl -> Refl
substParamsShiftDE d c u ts ts' (ECase a0 a1 a2) ins = case substParamsShiftDE d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDTy d c u ts ts' a1 ins of
        Refl -> case substParamsShiftDEs d c u ts ts' a2 ins of
            Refl -> Refl
substParamsShiftDE d c u ts ts' (ECaseMatch a0 a1 a2 a3) ins = case substParamsShiftDE d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDTy d c u ts ts' a1 ins of
        Refl -> case substParamsShiftDE d c u ts ts' a2 ins of
            Refl -> case substParamsShiftDE d c u ts ts' a3 ins of
                Refl -> Refl
substParamsShiftDE d c u ts ts' (ECaseR a0 a1 a2 a3 a4) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDE d c u ts ts' a1 ins of
        Refl -> case substParamsShiftDCo d c u ts ts' a2 ins of
            Refl -> case substParamsShiftDTy d c u ts ts' a3 ins of
                Refl -> case substParamsShiftDEs d c u ts ts' a4 ins of
                    Refl -> Refl
substParamsShiftDE d c u ts ts' (ELet a0 a1 a2) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDE d c u ts ts' a1 ins of
        Refl -> case substParamsShiftDE (Succ d) c (shiftArg Zero u) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a2 (InsLS (insertListShift (addNat d c) u ts ts' ins)) of
            Refl -> Refl
substParamsShiftDE d c u ts ts' (EFix a0 a1) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDE (Succ d) c (shiftArg Zero u) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a1 (InsLS (insertListShift (addNat d c) u ts ts' ins)) of
        Refl -> Refl
substParamsShiftDE _ _ _ _ _ (ELit _) _ = Refl
substParamsShiftDE d c u ts ts' (ETy a0) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> Refl
substParamsShiftDE d c u ts ts' (EAbsurd a0 a1) ins = case substParamsShiftDTy d c u ts ts' a0 ins of
    Refl -> case substParamsShiftDCo d c u ts ts' a1 ins of
        Refl -> Refl

substParamsShiftDEs :: foreach (d :: Nat) (c :: Nat) (u :: Arg) (ts :: List Arg) (ts' :: List Arg) (t :: List Expr) -> InsertList (addNat d c) u ts ts' -> substParamsEsD d ts' (shiftEs (addNat d c) t) :~: substParamsEsD d ts t
substParamsShiftDEs _ _ _ _ _ [] _ = Refl
substParamsShiftDEs d c u ts ts' (a : as) ins = case substParamsShiftDE d c u ts ts' a ins of
    Refl -> case substParamsShiftDEs d c u ts ts' as ins of
        Refl -> Refl

substParamsShiftKind :: foreach (c :: Nat) (u :: Arg) (ts :: List Arg) (ts' :: List Arg) (k :: Kind) -> InsertList c u ts ts' -> substParamsKindD Zero ts' (shiftKind c k) :~: substParamsKindD Zero ts k
substParamsShiftKind c u ts ts' k ins = substParamsShiftDK Zero c u ts ts' k ins
substParamsShiftTy :: foreach (c :: Nat) (u :: Arg) (ts :: List Arg) (ts' :: List Arg) (t :: Ty) -> InsertList c u ts ts' -> substParamsD Zero ts' (shiftTy c t) :~: substParamsD Zero ts t
substParamsShiftTy c u ts ts' t ins = substParamsShiftDTy Zero c u ts ts' t ins
substParamsShiftTys :: foreach (c :: Nat) (u :: Arg) (ts :: List Arg) (ts' :: List Arg) (us :: List Ty) -> InsertList c u ts ts' -> substParamsListD Zero ts' (shiftTys c us) :~: substParamsListD Zero ts us
substParamsShiftTys c u ts ts' us ins = substParamsShiftDTys Zero c u ts ts' us ins
substParamsShiftCompDK :: foreach (c :: Nat) (d :: Nat) -> LE c d -> foreach (ts :: List Arg) (ts' :: List Arg) (t :: Kind) -> ShiftIns c ts ts' -> substParamsKindD (Succ d) ts' (shiftKind c t) :~: shiftKind c (substParamsKindD d ts t)
substParamsShiftCompDK _ _ _ _ _ KType _ = Refl
substParamsShiftCompDK _ _ _ _ _ (KUnboxed _) _ = Refl
substParamsShiftCompDK c d le ts ts' (KTy a0) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> Refl
substParamsShiftCompDK c d le ts ts' (KFun a0 a1 a2) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDK c d le ts ts' a1 si of
        Refl -> case substParamsShiftCompDK (Succ c) (Succ d) (LESucc le) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a2 (SIS (IsList ts) (IsList ts') si) of
            Refl -> Refl

substParamsShiftCompDTy :: foreach (c :: Nat) (d :: Nat) -> LE c d -> foreach (ts :: List Arg) (ts' :: List Arg) (t :: Ty) -> ShiftIns c ts ts' -> substParamsD (Succ d) ts' (shiftTy c t) :~: shiftTy c (substParamsD d ts t)
substParamsShiftCompDTy c _ _ ts ts' (TVar x) si = case shiftInsArgAt c ts ts' x si of
    Refl -> argTyShift c (argAt ts x)
substParamsShiftCompDTy _ _ _ _ _ TMatchability _ = Refl
substParamsShiftCompDTy c d le ts ts' (THidden a0) si = case substParamsShiftCompDE c d le ts ts' a0 si of
    Refl -> Refl
substParamsShiftCompDTy c d le ts ts' (TArr a0 a1 a2) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDTy c d le ts ts' a1 si of
        Refl -> case substParamsShiftCompDTy c d le ts ts' a2 si of
            Refl -> Refl
substParamsShiftCompDTy c d le ts ts' (TAll a0 a1 a2) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDK c d le ts ts' a1 si of
        Refl -> case substParamsShiftCompDTy (Succ c) (Succ d) (LESucc le) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a2 (SIS (IsList ts) (IsList ts') si) of
            Refl -> Refl
substParamsShiftCompDTy c d le ts ts' (TExists _ a1 a2) si = case substParamsShiftCompDK c d le ts ts' a1 si of
    Refl -> case substParamsShiftCompDTy (Succ c) (Succ d) (LESucc le) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a2 (SIS (IsList ts) (IsList ts') si) of
        Refl -> Refl
substParamsShiftCompDTy c d le ts ts' (TPi _ a1 a2) si = case substParamsShiftCompDTy c d le ts ts' a1 si of
    Refl -> case substParamsShiftCompDTy (Succ c) (Succ d) (LESucc le) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a2 (SIS (IsList ts) (IsList ts') si) of
        Refl -> Refl
substParamsShiftCompDTy c d le ts ts' (TCoArr a0 a1 a2) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDTy c d le ts ts' a1 si of
        Refl -> case substParamsShiftCompDTy (Succ c) (Succ d) (LESucc le) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a2 (SIS (IsList ts) (IsList ts') si) of
            Refl -> Refl
substParamsShiftCompDTy c d le ts ts' (TCoArrR a0 a1 a2) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDTy c d le ts ts' a1 si of
        Refl -> case substParamsShiftCompDTy (Succ c) (Succ d) (LESucc le) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a2 (SIS (IsList ts) (IsList ts') si) of
            Refl -> Refl
substParamsShiftCompDTy _ _ _ _ _ (TCon _) _ = Refl
substParamsShiftCompDTy c d le ts ts' (TFam _ a1) si = case substParamsShiftCompDTys c d le ts ts' a1 si of
    Refl -> Refl
substParamsShiftCompDTy _ _ _ _ _ (TPrim _) _ = Refl
substParamsShiftCompDTy c d le ts ts' (TApp a0 a1) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDTy c d le ts ts' a1 si of
        Refl -> Refl
substParamsShiftCompDTy c d le ts ts' (TCast a0 a1) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDRCo c d le ts ts' a1 si of
        Refl -> Refl
substParamsShiftCompDTy c d le ts ts' (TCo a0) si = case substParamsShiftCompDCo c d le ts ts' a0 si of
    Refl -> Refl
substParamsShiftCompDTy c d le ts ts' (TPro _ _ a2 a3) si = case substParamsShiftCompDTys c d le ts ts' a2 si of
    Refl -> case substParamsShiftCompDTys c d le ts ts' a3 si of
        Refl -> Refl
substParamsShiftCompDTy c d le ts ts' (TTm a0) si = case substParamsShiftCompDE c d le ts ts' a0 si of
    Refl -> Refl

substParamsShiftCompDTys :: foreach (c :: Nat) (d :: Nat) -> LE c d -> foreach (ts :: List Arg) (ts' :: List Arg) (t :: List Ty) -> ShiftIns c ts ts' -> substParamsListD (Succ d) ts' (shiftTys c t) :~: shiftTys c (substParamsListD d ts t)
substParamsShiftCompDTys _ _ _ _ _ [] _ = Refl
substParamsShiftCompDTys c d le ts ts' (a : as) si = case substParamsShiftCompDTy c d le ts ts' a si of
    Refl -> case substParamsShiftCompDTys c d le ts ts' as si of
        Refl -> Refl

substParamsShiftCompDCo :: foreach (c :: Nat) (d :: Nat) -> LE c d -> foreach (ts :: List Arg) (ts' :: List Arg) (t :: Co) -> ShiftIns c ts ts' -> substParamsCoD (Succ d) ts' (shiftCo c t) :~: shiftCo c (substParamsCoD d ts t)
substParamsShiftCompDCo c d le ts ts' (CoVar x) si = case shiftCoVarBelowLe c d le ts ts' x si of
    Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoRefl a0) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoSym a0) si = case substParamsShiftCompDCo c d le ts ts' a0 si of
    Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoTrans a0 a1) si = case substParamsShiftCompDCo c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDCo c d le ts ts' a1 si of
        Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoCon _ a1) si = case substParamsShiftCompDCos c d le ts ts' a1 si of
    Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoFamily _ _ a2 a3) si = case substParamsShiftCompDTys c d le ts ts' a2 si of
    Refl -> case substParamsShiftCompDTys c d le ts ts' a3 si of
        Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoFamilyCong _ a1) si = case substParamsShiftCompDCos c d le ts ts' a1 si of
    Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoApp a0 a1) si = case substParamsShiftCompDCo c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDCo c d le ts ts' a1 si of
        Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoAppL a0) si = case substParamsShiftCompDCo c d le ts ts' a0 si of
    Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoAppR a0) si = case substParamsShiftCompDCo c d le ts ts' a0 si of
    Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoPro _ _ a2 a3) si = case substParamsShiftCompDTys c d le ts ts' a2 si of
    Refl -> case substParamsShiftCompDCos c d le ts ts' a3 si of
        Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoStep a0 a1) si = case substParamsShiftCompDE c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDE c d le ts ts' a1 si of
        Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoNth _ a1) si = case substParamsShiftCompDCo c d le ts ts' a1 si of
    Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoField _ _ a2 a3 a4 a5) si = case substParamsShiftCompDTys c d le ts ts' a2 si of
    Refl -> case substParamsShiftCompDRArgs c d le ts ts' a3 si of
        Refl -> case substParamsShiftCompDEs c d le ts ts' a4 si of
            Refl -> case substParamsShiftCompDCo c d le ts ts' a5 si of
                Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoCall a0 a1) si = case substParamsShiftCompDE c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDCos c d le ts ts' a1 si of
        Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoCase a0 a1 a2) si = case substParamsShiftCompDCo c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDCo c d le ts ts' a1 si of
        Refl -> case substParamsShiftCompDCos c d le ts ts' a2 si of
            Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoCaseR a0 a1 a2 a3 a4 a5) si = case substParamsShiftCompDCo c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDCo c d le ts ts' a1 si of
        Refl -> case substParamsShiftCompDCo c d le ts ts' a2 si of
            Refl -> case substParamsShiftCompDCo c d le ts ts' a3 si of
                Refl -> case substParamsShiftCompDCo c d le ts ts' a4 si of
                    Refl -> case substParamsShiftCompDCos c d le ts ts' a5 si of
                        Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoFieldR _ _ a2 a3 a4 a5) si = case substParamsShiftCompDTys c d le ts ts' a2 si of
    Refl -> case substParamsShiftCompDRArgs c d le ts ts' a3 si of
        Refl -> case substParamsShiftCompDEs c d le ts ts' a4 si of
            Refl -> case substParamsShiftCompDRCo c d le ts ts' a5 si of
                Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoCoArrL a0) si = case substParamsShiftCompDRCo c d le ts ts' a0 si of
    Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoCoArrR a0) si = case substParamsShiftCompDRCo c d le ts ts' a0 si of
    Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoAllDom a0) si = case substParamsShiftCompDRCo c d le ts ts' a0 si of
    Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoArr a0 a1 a2) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDCo c d le ts ts' a1 si of
        Refl -> case substParamsShiftCompDCo c d le ts ts' a2 si of
            Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoAllIndexDom a0 a1 a2 a3) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDTy c d le ts ts' a1 si of
        Refl -> case substParamsShiftCompDCo c d le ts ts' a2 si of
            Refl -> case substParamsShiftCompDTy c d le ts ts' a3 si of
                Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoAllFunFlag a0 a1 a2 a3 a4) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDCo c d le ts ts' a1 si of
        Refl -> case substParamsShiftCompDK c d le ts ts' a2 si of
            Refl -> case substParamsShiftCompDK (Succ c) (Succ d) (LESucc le) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a3 (SIS (IsList ts) (IsList ts') si) of
                Refl -> case substParamsShiftCompDTy c d le ts ts' a4 si of
                    Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoAllFunBody a0 a1 a2 a3 a4) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDCo c d le ts ts' a1 si of
        Refl -> case substParamsShiftCompDK c d le ts ts' a2 si of
            Refl -> case substParamsShiftCompDK (Succ c) (Succ d) (LESucc le) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a3 (SIS (IsList ts) (IsList ts') si) of
                Refl -> case substParamsShiftCompDTy (Succ c) (Succ d) (LESucc le) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a4 (SIS (IsList ts) (IsList ts') si) of
                    Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoAll a0 a1 a2) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDK c d le ts ts' a1 si of
        Refl -> case substParamsShiftCompDCo (Succ c) (Succ d) (LESucc le) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a2 (SIS (IsList ts) (IsList ts') si) of
            Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoExists _ a1) si = case substParamsShiftCompDCo c d le ts ts' a1 si of
    Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoPi _ _ a2 a3) si = case substParamsShiftCompDTy c d le ts ts' a2 si of
    Refl -> case substParamsShiftCompDCo (Succ c) (Succ d) (LESucc le) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a3 (SIS (IsList ts) (IsList ts') si) of
        Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoPiD _ _ a2 a3) si = case substParamsShiftCompDCo c d le ts ts' a2 si of
    Refl -> case substParamsShiftCompDCo (Succ c) (Succ d) (LESucc le) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a3 (SIS (IsList ts) (IsList ts') si) of
        Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoPiDom a0) si = case substParamsShiftCompDCo c d le ts ts' a0 si of
    Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoDom a0) si = case substParamsShiftCompDCo c d le ts ts' a0 si of
    Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoCod a0) si = case substParamsShiftCompDCo c d le ts ts' a0 si of
    Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoInst a0 a1) si = case substParamsShiftCompDCo c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDCo c d le ts ts' a1 si of
        Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoInstR a0 a1) si = case substParamsShiftCompDCo c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDCo c d le ts ts' a1 si of
        Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoCoInst a0 a1 a2) si = case substParamsShiftCompDCo c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDCo c d le ts ts' a1 si of
        Refl -> case substParamsShiftCompDCo c d le ts ts' a2 si of
            Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoGRefl a0 a1) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDCo c d le ts ts' a1 si of
        Refl -> Refl
substParamsShiftCompDCo c d le ts ts' (CoGReflFun a0 a1) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDRCo c d le ts ts' a1 si of
        Refl -> Refl

substParamsShiftCompDCos :: foreach (c :: Nat) (d :: Nat) -> LE c d -> foreach (ts :: List Arg) (ts' :: List Arg) (t :: List Co) -> ShiftIns c ts ts' -> substParamsCosD (Succ d) ts' (shiftCos c t) :~: shiftCos c (substParamsCosD d ts t)
substParamsShiftCompDCos _ _ _ _ _ [] _ = Refl
substParamsShiftCompDCos c d le ts ts' (a : as) si = case substParamsShiftCompDCo c d le ts ts' a si of
    Refl -> case substParamsShiftCompDCos c d le ts ts' as si of
        Refl -> Refl

substParamsShiftCompDRCo :: foreach (c :: Nat) (d :: Nat) -> LE c d -> foreach (ts :: List Arg) (ts' :: List Arg) (t :: RCo) -> ShiftIns c ts ts' -> substParamsRCoD (Succ d) ts' (shiftRCo c t) :~: shiftRCo c (substParamsRCoD d ts t)
substParamsShiftCompDRCo c d le ts ts' (RCoVar x) si = case shiftRCoVarBelowLe c d le ts ts' x si of
    Refl -> Refl
substParamsShiftCompDRCo c d le ts ts' (RCoRefl a0) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> Refl
substParamsShiftCompDRCo c d le ts ts' (RCoReplay a0 a1 a2 a3) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDTy c d le ts ts' a1 si of
        Refl -> case substParamsShiftCompDE c d le ts ts' a2 si of
            Refl -> case substParamsShiftCompDE c d le ts ts' a3 si of
                Refl -> Refl
substParamsShiftCompDRCo c d le ts ts' (RCoPackPush a0 a1 a2 a3) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDTy c d le ts ts' a1 si of
        Refl -> case substParamsShiftCompDE c d le ts ts' a2 si of
            Refl -> case substParamsShiftCompDRCo c d le ts ts' a3 si of
                Refl -> Refl
substParamsShiftCompDRCo c d le ts ts' (RCoSym a0) si = case substParamsShiftCompDRCo c d le ts ts' a0 si of
    Refl -> Refl
substParamsShiftCompDRCo c d le ts ts' (RCoTrans a0 a1) si = case substParamsShiftCompDRCo c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDRCo c d le ts ts' a1 si of
        Refl -> Refl
substParamsShiftCompDRCo c d le ts ts' (RCoSub a0) si = case substParamsShiftCompDCo c d le ts ts' a0 si of
    Refl -> Refl
substParamsShiftCompDRCo c d le ts ts' (RCoNew _ a1) si = case substParamsShiftCompDTys c d le ts ts' a1 si of
    Refl -> Refl
substParamsShiftCompDRCo c d le ts ts' (RCoArr a0 a1 a2) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDRCo c d le ts ts' a1 si of
        Refl -> case substParamsShiftCompDRCo c d le ts ts' a2 si of
            Refl -> Refl
substParamsShiftCompDRCo c d le ts ts' (RCoAll a0 a1 a2) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDK c d le ts ts' a1 si of
        Refl -> case substParamsShiftCompDRCo (Succ c) (Succ d) (LESucc le) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a2 (SIS (IsList ts) (IsList ts') si) of
            Refl -> Refl
substParamsShiftCompDRCo c d le ts ts' (RCoExists _ a1) si = case substParamsShiftCompDRCo c d le ts ts' a1 si of
    Refl -> Refl
substParamsShiftCompDRCo c d le ts ts' (RCoPi _ _ a2 a3) si = case substParamsShiftCompDTy c d le ts ts' a2 si of
    Refl -> case substParamsShiftCompDRCo (Succ c) (Succ d) (LESucc le) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a3 (SIS (IsList ts) (IsList ts') si) of
        Refl -> Refl
substParamsShiftCompDRCo c d le ts ts' (RCoPiD _ _ a2 a3) si = case substParamsShiftCompDCo c d le ts ts' a2 si of
    Refl -> case substParamsShiftCompDRCo (Succ c) (Succ d) (LESucc le) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a3 (SIS (IsList ts) (IsList ts') si) of
        Refl -> Refl
substParamsShiftCompDRCo c d le ts ts' (RCoCon _ a1) si = case substParamsShiftCompDRArgs c d le ts ts' a1 si of
    Refl -> Refl
substParamsShiftCompDRCo c d le ts ts' (RCoApp a0 a1) si = case substParamsShiftCompDRCo c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDCo c d le ts ts' a1 si of
        Refl -> Refl
substParamsShiftCompDRCo c d le ts ts' (RCoDom a0) si = case substParamsShiftCompDRCo c d le ts ts' a0 si of
    Refl -> Refl
substParamsShiftCompDRCo c d le ts ts' (RCoCod a0) si = case substParamsShiftCompDRCo c d le ts ts' a0 si of
    Refl -> Refl
substParamsShiftCompDRCo c d le ts ts' (RCoInst a0 a1) si = case substParamsShiftCompDRCo c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDTy c d le ts ts' a1 si of
        Refl -> Refl
substParamsShiftCompDRCo c d le ts ts' (RCoInstK a0 a1) si = case substParamsShiftCompDRCo c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDTy c d le ts ts' a1 si of
        Refl -> Refl
substParamsShiftCompDRCo c d le ts ts' (RCoInstArr a0 a1) si = case substParamsShiftCompDRCo c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDTy c d le ts ts' a1 si of
        Refl -> Refl
substParamsShiftCompDRCo c d le ts ts' (RCoFunDom a0) si = case substParamsShiftCompDRCo c d le ts ts' a0 si of
    Refl -> Refl
substParamsShiftCompDRCo c d le ts ts' (RCoFunInst a0 a1) si = case substParamsShiftCompDRCo c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDE c d le ts ts' a1 si of
        Refl -> Refl
substParamsShiftCompDRCo c d le ts ts' (RCoPiDom a0) si = case substParamsShiftCompDRCo c d le ts ts' a0 si of
    Refl -> Refl
substParamsShiftCompDRCo c d le ts ts' (RCoInstR a0 a1) si = case substParamsShiftCompDRCo c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDE c d le ts ts' a1 si of
        Refl -> Refl
substParamsShiftCompDRCo c d le ts ts' (RCoCoInst a0 a1) si = case substParamsShiftCompDRCo c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDCo c d le ts ts' a1 si of
        Refl -> Refl
substParamsShiftCompDRCo c d le ts ts' (RCoRCoArrL a0) si = case substParamsShiftCompDRCo c d le ts ts' a0 si of
    Refl -> Refl
substParamsShiftCompDRCo c d le ts ts' (RCoRCoArrR a0) si = case substParamsShiftCompDRCo c d le ts ts' a0 si of
    Refl -> Refl
substParamsShiftCompDRCo c d le ts ts' (RCoRCoInst a0 a1) si = case substParamsShiftCompDRCo c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDRCo c d le ts ts' a1 si of
        Refl -> Refl
substParamsShiftCompDRCo c d le ts ts' (RCoField _ _ a2 a3 a4 a5) si = case substParamsShiftCompDTys c d le ts ts' a2 si of
    Refl -> case substParamsShiftCompDRArgs c d le ts ts' a3 si of
        Refl -> case substParamsShiftCompDEs c d le ts ts' a4 si of
            Refl -> case substParamsShiftCompDRCo c d le ts ts' a5 si of
                Refl -> Refl

substParamsShiftCompDRArg :: foreach (c :: Nat) (d :: Nat) -> LE c d -> foreach (ts :: List Arg) (ts' :: List Arg) (t :: RArg) -> ShiftIns c ts ts' -> substParamsRArgD (Succ d) ts' (shiftRArg c t) :~: shiftRArg c (substParamsRArgD d ts t)
substParamsShiftCompDRArg c d le ts ts' (RANom a0) si = case substParamsShiftCompDCo c d le ts ts' a0 si of
    Refl -> Refl
substParamsShiftCompDRArg c d le ts ts' (RARep a0) si = case substParamsShiftCompDRCo c d le ts ts' a0 si of
    Refl -> Refl
substParamsShiftCompDRArg c d le ts ts' (RAPhant a0 a1) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDTy c d le ts ts' a1 si of
        Refl -> Refl

substParamsShiftCompDRArgs :: foreach (c :: Nat) (d :: Nat) -> LE c d -> foreach (ts :: List Arg) (ts' :: List Arg) (t :: List RArg) -> ShiftIns c ts ts' -> substParamsRArgsD (Succ d) ts' (shiftRArgs c t) :~: shiftRArgs c (substParamsRArgsD d ts t)
substParamsShiftCompDRArgs _ _ _ _ _ [] _ = Refl
substParamsShiftCompDRArgs c d le ts ts' (a : as) si = case substParamsShiftCompDRArg c d le ts ts' a si of
    Refl -> case substParamsShiftCompDRArgs c d le ts ts' as si of
        Refl -> Refl

substParamsShiftCompDE :: foreach (c :: Nat) (d :: Nat) -> LE c d -> foreach (ts :: List Arg) (ts' :: List Arg) (t :: Expr) -> ShiftIns c ts ts' -> substParamsED (Succ d) ts' (shiftE c t) :~: shiftE c (substParamsED d ts t)
substParamsShiftCompDE c _ _ ts ts' (EVar x) si = case shiftInsArgAt c ts ts' x si of
    Refl -> case argTyShift c (argAt ts x) of
        Refl -> case shiftUnreflect c (argTy (argAt ts x)) of
            Refl -> Refl
substParamsShiftCompDE _ _ _ _ _ (EMatch _) _ = Refl
substParamsShiftCompDE c d le ts ts' (ELam a0 a1) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDE (Succ c) (Succ d) (LESucc le) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a1 (SIS (IsList ts) (IsList ts') si) of
        Refl -> Refl
substParamsShiftCompDE c d le ts ts' (ELamR _ a1 a2) si = case substParamsShiftCompDTy c d le ts ts' a1 si of
    Refl -> case substParamsShiftCompDE (Succ c) (Succ d) (LESucc le) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a2 (SIS (IsList ts) (IsList ts') si) of
        Refl -> Refl
substParamsShiftCompDE c d le ts ts' (EApp a0 a1) si = case substParamsShiftCompDE c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDE c d le ts ts' a1 si of
        Refl -> Refl
substParamsShiftCompDE c d le ts ts' (ETLam a0 a1) si = case substParamsShiftCompDK c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDE (Succ c) (Succ d) (LESucc le) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a1 (SIS (IsList ts) (IsList ts') si) of
        Refl -> Refl
substParamsShiftCompDE c d le ts ts' (ETApp a0 a1) si = case substParamsShiftCompDE c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDTy c d le ts ts' a1 si of
        Refl -> Refl
substParamsShiftCompDE c d le ts ts' (ECoLam a0 a1 a2) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDTy c d le ts ts' a1 si of
        Refl -> case substParamsShiftCompDE (Succ c) (Succ d) (LESucc le) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a2 (SIS (IsList ts) (IsList ts') si) of
            Refl -> Refl
substParamsShiftCompDE c d le ts ts' (ECoLamR a0 a1 a2) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDTy c d le ts ts' a1 si of
        Refl -> case substParamsShiftCompDE (Succ c) (Succ d) (LESucc le) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a2 (SIS (IsList ts) (IsList ts') si) of
            Refl -> Refl
substParamsShiftCompDE c d le ts ts' (EPack a0 a1 a2) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDTy c d le ts ts' a1 si of
        Refl -> case substParamsShiftCompDE c d le ts ts' a2 si of
            Refl -> Refl
substParamsShiftCompDE c d le ts ts' (EUnpack a0 a1 a2 a3) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDE c d le ts ts' a1 si of
        Refl -> case substParamsShiftCompDTy c d le ts ts' a2 si of
            Refl -> case substParamsShiftCompDE (Succ (Succ c)) (Succ (Succ d)) (LESucc (LESucc le)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts')) a3 (SIS (IsList (ArgTy (TVar Zero) : shiftArgs Zero ts)) (IsList (ArgTy (TVar Zero) : shiftArgs Zero ts')) (SIS (IsList ts) (IsList ts') si)) of
                Refl -> Refl
substParamsShiftCompDE c d le ts ts' (EObservedCase a0 a1 a2 a3 a4) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDE c d le ts ts' a1 si of
        Refl -> case substParamsShiftCompDE c d le ts ts' a2 si of
            Refl -> case substParamsShiftCompDTy c d le ts ts' a3 si of
                Refl -> case substParamsShiftCompDEs (Succ (Succ c)) (Succ (Succ d)) (LESucc (LESucc le)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts')) a4 (SIS (IsList (ArgTy (TVar Zero) : shiftArgs Zero ts)) (IsList (ArgTy (TVar Zero) : shiftArgs Zero ts')) (SIS (IsList ts) (IsList ts') si)) of
                    Refl -> Refl
substParamsShiftCompDE c d le ts ts' (EObservedField a0 a1 a2) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDE c d le ts ts' a1 si of
        Refl -> case substParamsShiftCompDE c d le ts ts' a2 si of
            Refl -> Refl
substParamsShiftCompDE c d le ts ts' (EPrivateField a0 a1 a2) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDE c d le ts ts' a1 si of
        Refl -> case substParamsShiftCompDE c d le ts ts' a2 si of
            Refl -> Refl
substParamsShiftCompDE c d le ts ts' (EUnpackNested a0 a1 a2 a3) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDE c d le ts ts' a1 si of
        Refl -> case substParamsShiftCompDTy c d le ts ts' a2 si of
            Refl -> case substParamsShiftCompDEs (Succ (Succ c)) (Succ (Succ d)) (LESucc (LESucc le)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts')) a3 (SIS (IsList (ArgTy (TVar Zero) : shiftArgs Zero ts)) (IsList (ArgTy (TVar Zero) : shiftArgs Zero ts')) (SIS (IsList ts) (IsList ts') si)) of
                Refl -> Refl
substParamsShiftCompDE c d le ts ts' (EUnpackCase a0 a1 a2 a3) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDE c d le ts ts' a1 si of
        Refl -> case substParamsShiftCompDTy c d le ts ts' a2 si of
            Refl -> case substParamsShiftCompDEs (Succ c) (Succ d) (LESucc le) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a3 (SIS (IsList ts) (IsList ts') si) of
                Refl -> Refl
substParamsShiftCompDE c d le ts ts' (EUnpackPack a0 a1 a2 a3) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDTy c d le ts ts' a1 si of
        Refl -> case substParamsShiftCompDE c d le ts ts' a2 si of
            Refl -> case substParamsShiftCompDE (Succ (Succ c)) (Succ (Succ d)) (LESucc (LESucc le)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts')) a3 (SIS (IsList (ArgTy (TVar Zero) : shiftArgs Zero ts)) (IsList (ArgTy (TVar Zero) : shiftArgs Zero ts')) (SIS (IsList ts) (IsList ts') si)) of
                Refl -> Refl
substParamsShiftCompDE c d le ts ts' (ECoApp a0 a1) si = case substParamsShiftCompDE c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDCo c d le ts ts' a1 si of
        Refl -> Refl
substParamsShiftCompDE c d le ts ts' (ECoAppR a0 a1) si = case substParamsShiftCompDE c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDRCo c d le ts ts' a1 si of
        Refl -> Refl
substParamsShiftCompDE c d le ts ts' (ECast a0 a1) si = case substParamsShiftCompDE c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDCo c d le ts ts' a1 si of
        Refl -> Refl
substParamsShiftCompDE c d le ts ts' (ECastR a0 a1) si = case substParamsShiftCompDE c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDRCo c d le ts ts' a1 si of
        Refl -> Refl
substParamsShiftCompDE c d le ts ts' (ECon _ _ a2 _ a4 a5 a6) si = case substParamsShiftCompDTys c d le ts ts' a2 si of
    Refl -> case substParamsShiftCompDTys c d le ts ts' a4 si of
        Refl -> case substParamsShiftCompDRArgs c d le ts ts' a5 si of
            Refl -> case substParamsShiftCompDEs c d le ts ts' a6 si of
                Refl -> Refl
substParamsShiftCompDE c d le ts ts' (ECaseLit a0 a1 _ a3 a4) si = case substParamsShiftCompDE c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDTy c d le ts ts' a1 si of
        Refl -> case substParamsShiftCompDEs (Succ c) (Succ d) (LESucc le) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a3 (SIS (IsList ts) (IsList ts') si) of
            Refl -> case substParamsShiftCompDE (Succ c) (Succ d) (LESucc le) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a4 (SIS (IsList ts) (IsList ts') si) of
                Refl -> Refl
substParamsShiftCompDE c d le ts ts' (ECase a0 a1 a2) si = case substParamsShiftCompDE c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDTy c d le ts ts' a1 si of
        Refl -> case substParamsShiftCompDEs c d le ts ts' a2 si of
            Refl -> Refl
substParamsShiftCompDE c d le ts ts' (ECaseMatch a0 a1 a2 a3) si = case substParamsShiftCompDE c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDTy c d le ts ts' a1 si of
        Refl -> case substParamsShiftCompDE c d le ts ts' a2 si of
            Refl -> case substParamsShiftCompDE c d le ts ts' a3 si of
                Refl -> Refl
substParamsShiftCompDE c d le ts ts' (ECaseR a0 a1 a2 a3 a4) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDE c d le ts ts' a1 si of
        Refl -> case substParamsShiftCompDCo c d le ts ts' a2 si of
            Refl -> case substParamsShiftCompDTy c d le ts ts' a3 si of
                Refl -> case substParamsShiftCompDEs c d le ts ts' a4 si of
                    Refl -> Refl
substParamsShiftCompDE c d le ts ts' (ELet a0 a1 a2) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDE c d le ts ts' a1 si of
        Refl -> case substParamsShiftCompDE (Succ c) (Succ d) (LESucc le) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a2 (SIS (IsList ts) (IsList ts') si) of
            Refl -> Refl
substParamsShiftCompDE c d le ts ts' (EFix a0 a1) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDE (Succ c) (Succ d) (LESucc le) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts') a1 (SIS (IsList ts) (IsList ts') si) of
        Refl -> Refl
substParamsShiftCompDE _ _ _ _ _ (ELit _) _ = Refl
substParamsShiftCompDE c d le ts ts' (ETy a0) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> Refl
substParamsShiftCompDE c d le ts ts' (EAbsurd a0 a1) si = case substParamsShiftCompDTy c d le ts ts' a0 si of
    Refl -> case substParamsShiftCompDCo c d le ts ts' a1 si of
        Refl -> Refl

substParamsShiftCompDEs :: foreach (c :: Nat) (d :: Nat) -> LE c d -> foreach (ts :: List Arg) (ts' :: List Arg) (t :: List Expr) -> ShiftIns c ts ts' -> substParamsEsD (Succ d) ts' (shiftEs c t) :~: shiftEs c (substParamsEsD d ts t)
substParamsShiftCompDEs _ _ _ _ _ [] _ = Refl
substParamsShiftCompDEs c d le ts ts' (a : as) si = case substParamsShiftCompDE c d le ts ts' a si of
    Refl -> case substParamsShiftCompDEs c d le ts ts' as si of
        Refl -> Refl

substParamsShiftCompDArg :: foreach (c :: Nat) (d :: Nat) -> LE c d -> foreach (ts :: List Arg) (ts' :: List Arg) (t :: Arg) -> ShiftIns c ts ts' -> substParamsArgD (Succ d) ts' (shiftArg c t) :~: shiftArg c (substParamsArgD d ts t)
substParamsShiftCompDArg c d le ts ts' (ArgTy a) si = case substParamsShiftCompDTy c d le ts ts' a si of
    Refl -> Refl
substParamsShiftCompDArg c d le ts ts' (ArgCo a) si = case substParamsShiftCompDCo c d le ts ts' a si of
    Refl -> Refl

substParamsShiftCompDArgs :: foreach (c :: Nat) (d :: Nat) -> LE c d -> foreach (ts :: List Arg) (ts' :: List Arg) (t :: List Arg) -> ShiftIns c ts ts' -> substParamsArgsD (Succ d) ts' (shiftArgs c t) :~: shiftArgs c (substParamsArgsD d ts t)
substParamsShiftCompDArgs _ _ _ _ _ [] _ = Refl
substParamsShiftCompDArgs c d le ts ts' (a : as) si = case substParamsShiftCompDArg c d le ts ts' a si of
    Refl -> case substParamsShiftCompDArgs c d le ts ts' as si of
        Refl -> Refl
substParamsCompDK :: foreach (d :: Nat) (ts :: List Arg) (us :: List Arg) (t :: Kind) -> substParamsKindD d ts (substParamsKindD d us t) :~: substParamsKindD d (substParamsArgsD d ts us) t
substParamsCompDK _ _ _ KType = Refl
substParamsCompDK _ _ _ (KUnboxed _) = Refl
substParamsCompDK d ts us (KTy a0) = case substParamsCompDTy d ts us a0 of
    Refl -> Refl
substParamsCompDK d ts us (KFun a0 a1 a2) = case substParamsCompDTy d ts us a0 of
    Refl -> case substParamsCompDK d ts us a1 of
        Refl -> case substParamsCompDK (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero us) a2 of
            Refl -> case substParamsShiftCompDArgs Zero d LEZero ts (ArgTy (TVar Zero) : shiftArgs Zero ts) us SIZ of
                Refl -> Refl

substParamsCompDTy :: foreach (d :: Nat) (ts :: List Arg) (us :: List Arg) (t :: Ty) -> substParamsD d ts (substParamsD d us t) :~: substParamsD d (substParamsArgsD d ts us) t
substParamsCompDTy d ts us (TVar x) = substParamsArgTyAt d ts us x
substParamsCompDTy _ _ _ TMatchability = Refl
substParamsCompDTy d ts us (THidden a0) = case substParamsCompDE d ts us a0 of
    Refl -> Refl
substParamsCompDTy d ts us (TArr a0 a1 a2) = case substParamsCompDTy d ts us a0 of
    Refl -> case substParamsCompDTy d ts us a1 of
        Refl -> case substParamsCompDTy d ts us a2 of
            Refl -> Refl
substParamsCompDTy d ts us (TAll a0 a1 a2) = case substParamsCompDTy d ts us a0 of
    Refl -> case substParamsCompDK d ts us a1 of
        Refl -> case substParamsCompDTy (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero us) a2 of
            Refl -> case substParamsShiftCompDArgs Zero d LEZero ts (ArgTy (TVar Zero) : shiftArgs Zero ts) us SIZ of
                Refl -> Refl
substParamsCompDTy d ts us (TExists _ a1 a2) = case substParamsCompDK d ts us a1 of
    Refl -> case substParamsCompDTy (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero us) a2 of
        Refl -> case substParamsShiftCompDArgs Zero d LEZero ts (ArgTy (TVar Zero) : shiftArgs Zero ts) us SIZ of
            Refl -> Refl
substParamsCompDTy d ts us (TPi _ a1 a2) = case substParamsCompDTy d ts us a1 of
    Refl -> case substParamsCompDTy (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero us) a2 of
        Refl -> case substParamsShiftCompDArgs Zero d LEZero ts (ArgTy (TVar Zero) : shiftArgs Zero ts) us SIZ of
            Refl -> Refl
substParamsCompDTy d ts us (TCoArr a0 a1 a2) = case substParamsCompDTy d ts us a0 of
    Refl -> case substParamsCompDTy d ts us a1 of
        Refl -> case substParamsCompDTy (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero us) a2 of
            Refl -> case substParamsShiftCompDArgs Zero d LEZero ts (ArgTy (TVar Zero) : shiftArgs Zero ts) us SIZ of
                Refl -> Refl
substParamsCompDTy d ts us (TCoArrR a0 a1 a2) = case substParamsCompDTy d ts us a0 of
    Refl -> case substParamsCompDTy d ts us a1 of
        Refl -> case substParamsCompDTy (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero us) a2 of
            Refl -> case substParamsShiftCompDArgs Zero d LEZero ts (ArgTy (TVar Zero) : shiftArgs Zero ts) us SIZ of
                Refl -> Refl
substParamsCompDTy _ _ _ (TCon _) = Refl
substParamsCompDTy d ts us (TFam _ a1) = case substParamsCompDTys d ts us a1 of
    Refl -> Refl
substParamsCompDTy _ _ _ (TPrim _) = Refl
substParamsCompDTy d ts us (TApp a0 a1) = case substParamsCompDTy d ts us a0 of
    Refl -> case substParamsCompDTy d ts us a1 of
        Refl -> Refl
substParamsCompDTy d ts us (TCast a0 a1) = case substParamsCompDTy d ts us a0 of
    Refl -> case substParamsCompDRCo d ts us a1 of
        Refl -> Refl
substParamsCompDTy d ts us (TCo a0) = case substParamsCompDCo d ts us a0 of
    Refl -> Refl
substParamsCompDTy d ts us (TPro _ _ a2 a3) = case substParamsCompDTys d ts us a2 of
    Refl -> case substParamsCompDTys d ts us a3 of
        Refl -> Refl
substParamsCompDTy d ts us (TTm a0) = case substParamsCompDE d ts us a0 of
    Refl -> Refl

substParamsCompDTys :: foreach (d :: Nat) (ts :: List Arg) (us :: List Arg) (t :: List Ty) -> substParamsListD d ts (substParamsListD d us t) :~: substParamsListD d (substParamsArgsD d ts us) t
substParamsCompDTys _ _ _ [] = Refl
substParamsCompDTys d ts us (a : as) = case substParamsCompDTy d ts us a of
    Refl -> case substParamsCompDTys d ts us as of
        Refl -> Refl

substParamsCompDCo :: foreach (d :: Nat) (ts :: List Arg) (us :: List Arg) (t :: Co) -> substParamsCoD d ts (substParamsCoD d us t) :~: substParamsCoD d (substParamsArgsD d ts us) t
substParamsCompDCo d ts us (CoVar x) = coVarBelowIdem d ts us x
substParamsCompDCo d ts us (CoRefl a0) = case substParamsCompDTy d ts us a0 of
    Refl -> Refl
substParamsCompDCo d ts us (CoSym a0) = case substParamsCompDCo d ts us a0 of
    Refl -> Refl
substParamsCompDCo d ts us (CoTrans a0 a1) = case substParamsCompDCo d ts us a0 of
    Refl -> case substParamsCompDCo d ts us a1 of
        Refl -> Refl
substParamsCompDCo d ts us (CoCon _ a1) = case substParamsCompDCos d ts us a1 of
    Refl -> Refl
substParamsCompDCo d ts us (CoFamily _ _ a2 a3) = case substParamsCompDTys d ts us a2 of
    Refl -> case substParamsCompDTys d ts us a3 of
        Refl -> Refl
substParamsCompDCo d ts us (CoFamilyCong _ a1) = case substParamsCompDCos d ts us a1 of
    Refl -> Refl
substParamsCompDCo d ts us (CoApp a0 a1) = case substParamsCompDCo d ts us a0 of
    Refl -> case substParamsCompDCo d ts us a1 of
        Refl -> Refl
substParamsCompDCo d ts us (CoAppL a0) = case substParamsCompDCo d ts us a0 of
    Refl -> Refl
substParamsCompDCo d ts us (CoAppR a0) = case substParamsCompDCo d ts us a0 of
    Refl -> Refl
substParamsCompDCo d ts us (CoPro _ _ a2 a3) = case substParamsCompDTys d ts us a2 of
    Refl -> case substParamsCompDCos d ts us a3 of
        Refl -> Refl
substParamsCompDCo d ts us (CoStep a0 a1) = case substParamsCompDE d ts us a0 of
    Refl -> case substParamsCompDE d ts us a1 of
        Refl -> Refl
substParamsCompDCo d ts us (CoNth _ a1) = case substParamsCompDCo d ts us a1 of
    Refl -> Refl
substParamsCompDCo d ts us (CoField _ _ a2 a3 a4 a5) = case substParamsCompDTys d ts us a2 of
    Refl -> case substParamsCompDRArgs d ts us a3 of
        Refl -> case substParamsCompDEs d ts us a4 of
            Refl -> case substParamsCompDCo d ts us a5 of
                Refl -> Refl
substParamsCompDCo d ts us (CoCall a0 a1) = case substParamsCompDE d ts us a0 of
    Refl -> case substParamsCompDCos d ts us a1 of
        Refl -> Refl
substParamsCompDCo d ts us (CoCase a0 a1 a2) = case substParamsCompDCo d ts us a0 of
    Refl -> case substParamsCompDCo d ts us a1 of
        Refl -> case substParamsCompDCos d ts us a2 of
            Refl -> Refl
substParamsCompDCo d ts us (CoCaseR a0 a1 a2 a3 a4 a5) = case substParamsCompDCo d ts us a0 of
    Refl -> case substParamsCompDCo d ts us a1 of
        Refl -> case substParamsCompDCo d ts us a2 of
            Refl -> case substParamsCompDCo d ts us a3 of
                Refl -> case substParamsCompDCo d ts us a4 of
                    Refl -> case substParamsCompDCos d ts us a5 of
                        Refl -> Refl
substParamsCompDCo d ts us (CoFieldR _ _ a2 a3 a4 a5) = case substParamsCompDTys d ts us a2 of
    Refl -> case substParamsCompDRArgs d ts us a3 of
        Refl -> case substParamsCompDEs d ts us a4 of
            Refl -> case substParamsCompDRCo d ts us a5 of
                Refl -> Refl
substParamsCompDCo d ts us (CoCoArrL a0) = case substParamsCompDRCo d ts us a0 of
    Refl -> Refl
substParamsCompDCo d ts us (CoCoArrR a0) = case substParamsCompDRCo d ts us a0 of
    Refl -> Refl
substParamsCompDCo d ts us (CoAllDom a0) = case substParamsCompDRCo d ts us a0 of
    Refl -> Refl
substParamsCompDCo d ts us (CoArr a0 a1 a2) = case substParamsCompDTy d ts us a0 of
    Refl -> case substParamsCompDCo d ts us a1 of
        Refl -> case substParamsCompDCo d ts us a2 of
            Refl -> Refl
substParamsCompDCo d ts us (CoAllIndexDom a0 a1 a2 a3) = case substParamsCompDTy d ts us a0 of
    Refl -> case substParamsCompDTy d ts us a1 of
        Refl -> case substParamsCompDCo d ts us a2 of
            Refl -> case substParamsCompDTy d ts us a3 of
                Refl -> Refl
substParamsCompDCo d ts us (CoAllFunFlag a0 a1 a2 a3 a4) = case substParamsCompDTy d ts us a0 of
    Refl -> case substParamsCompDCo d ts us a1 of
        Refl -> case substParamsCompDK d ts us a2 of
            Refl -> case substParamsCompDK (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero us) a3 of
                Refl -> case substParamsCompDTy d ts us a4 of
                    Refl -> case substParamsShiftCompDArgs Zero d LEZero ts (ArgTy (TVar Zero) : shiftArgs Zero ts) us SIZ of
                        Refl -> Refl
substParamsCompDCo d ts us (CoAllFunBody a0 a1 a2 a3 a4) = case substParamsCompDTy d ts us a0 of
    Refl -> case substParamsCompDCo d ts us a1 of
        Refl -> case substParamsCompDK d ts us a2 of
            Refl -> case substParamsCompDK (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero us) a3 of
                Refl -> case substParamsCompDTy (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero us) a4 of
                    Refl -> case substParamsShiftCompDArgs Zero d LEZero ts (ArgTy (TVar Zero) : shiftArgs Zero ts) us SIZ of
                        Refl -> Refl
substParamsCompDCo d ts us (CoAll a0 a1 a2) = case substParamsCompDTy d ts us a0 of
    Refl -> case substParamsCompDK d ts us a1 of
        Refl -> case substParamsCompDCo (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero us) a2 of
            Refl -> case substParamsShiftCompDArgs Zero d LEZero ts (ArgTy (TVar Zero) : shiftArgs Zero ts) us SIZ of
                Refl -> Refl
substParamsCompDCo d ts us (CoExists _ a1) = case substParamsCompDCo d ts us a1 of
    Refl -> Refl
substParamsCompDCo d ts us (CoPi _ _ a2 a3) = case substParamsCompDTy d ts us a2 of
    Refl -> case substParamsCompDCo (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero us) a3 of
        Refl -> case substParamsShiftCompDArgs Zero d LEZero ts (ArgTy (TVar Zero) : shiftArgs Zero ts) us SIZ of
            Refl -> Refl
substParamsCompDCo d ts us (CoPiD _ _ a2 a3) = case substParamsCompDCo d ts us a2 of
    Refl -> case substParamsCompDCo (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero us) a3 of
        Refl -> case substParamsShiftCompDArgs Zero d LEZero ts (ArgTy (TVar Zero) : shiftArgs Zero ts) us SIZ of
            Refl -> Refl
substParamsCompDCo d ts us (CoPiDom a0) = case substParamsCompDCo d ts us a0 of
    Refl -> Refl
substParamsCompDCo d ts us (CoDom a0) = case substParamsCompDCo d ts us a0 of
    Refl -> Refl
substParamsCompDCo d ts us (CoCod a0) = case substParamsCompDCo d ts us a0 of
    Refl -> Refl
substParamsCompDCo d ts us (CoInst a0 a1) = case substParamsCompDCo d ts us a0 of
    Refl -> case substParamsCompDCo d ts us a1 of
        Refl -> Refl
substParamsCompDCo d ts us (CoInstR a0 a1) = case substParamsCompDCo d ts us a0 of
    Refl -> case substParamsCompDCo d ts us a1 of
        Refl -> Refl
substParamsCompDCo d ts us (CoCoInst a0 a1 a2) = case substParamsCompDCo d ts us a0 of
    Refl -> case substParamsCompDCo d ts us a1 of
        Refl -> case substParamsCompDCo d ts us a2 of
            Refl -> Refl
substParamsCompDCo d ts us (CoGRefl a0 a1) = case substParamsCompDTy d ts us a0 of
    Refl -> case substParamsCompDCo d ts us a1 of
        Refl -> Refl
substParamsCompDCo d ts us (CoGReflFun a0 a1) = case substParamsCompDTy d ts us a0 of
    Refl -> case substParamsCompDRCo d ts us a1 of
        Refl -> Refl

substParamsCompDCos :: foreach (d :: Nat) (ts :: List Arg) (us :: List Arg) (t :: List Co) -> substParamsCosD d ts (substParamsCosD d us t) :~: substParamsCosD d (substParamsArgsD d ts us) t
substParamsCompDCos _ _ _ [] = Refl
substParamsCompDCos d ts us (a : as) = case substParamsCompDCo d ts us a of
    Refl -> case substParamsCompDCos d ts us as of
        Refl -> Refl

substParamsCompDRCo :: foreach (d :: Nat) (ts :: List Arg) (us :: List Arg) (t :: RCo) -> substParamsRCoD d ts (substParamsRCoD d us t) :~: substParamsRCoD d (substParamsArgsD d ts us) t
substParamsCompDRCo d ts us (RCoVar x) = rcoVarBelowIdem d ts us x
substParamsCompDRCo d ts us (RCoRefl a0) = case substParamsCompDTy d ts us a0 of
    Refl -> Refl
substParamsCompDRCo d ts us (RCoReplay a0 a1 a2 a3) = case substParamsCompDTy d ts us a0 of
    Refl -> case substParamsCompDTy d ts us a1 of
        Refl -> case substParamsCompDE d ts us a2 of
            Refl -> case substParamsCompDE d ts us a3 of
                Refl -> Refl
substParamsCompDRCo d ts us (RCoPackPush a0 a1 a2 a3) = case substParamsCompDTy d ts us a0 of
    Refl -> case substParamsCompDTy d ts us a1 of
        Refl -> case substParamsCompDE d ts us a2 of
            Refl -> case substParamsCompDRCo d ts us a3 of
                Refl -> Refl
substParamsCompDRCo d ts us (RCoSym a0) = case substParamsCompDRCo d ts us a0 of
    Refl -> Refl
substParamsCompDRCo d ts us (RCoTrans a0 a1) = case substParamsCompDRCo d ts us a0 of
    Refl -> case substParamsCompDRCo d ts us a1 of
        Refl -> Refl
substParamsCompDRCo d ts us (RCoSub a0) = case substParamsCompDCo d ts us a0 of
    Refl -> Refl
substParamsCompDRCo d ts us (RCoNew _ a1) = case substParamsCompDTys d ts us a1 of
    Refl -> Refl
substParamsCompDRCo d ts us (RCoArr a0 a1 a2) = case substParamsCompDTy d ts us a0 of
    Refl -> case substParamsCompDRCo d ts us a1 of
        Refl -> case substParamsCompDRCo d ts us a2 of
            Refl -> Refl
substParamsCompDRCo d ts us (RCoAll a0 a1 a2) = case substParamsCompDTy d ts us a0 of
    Refl -> case substParamsCompDK d ts us a1 of
        Refl -> case substParamsCompDRCo (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero us) a2 of
            Refl -> case substParamsShiftCompDArgs Zero d LEZero ts (ArgTy (TVar Zero) : shiftArgs Zero ts) us SIZ of
                Refl -> Refl
substParamsCompDRCo d ts us (RCoExists _ a1) = case substParamsCompDRCo d ts us a1 of
    Refl -> Refl
substParamsCompDRCo d ts us (RCoPi _ _ a2 a3) = case substParamsCompDTy d ts us a2 of
    Refl -> case substParamsCompDRCo (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero us) a3 of
        Refl -> case substParamsShiftCompDArgs Zero d LEZero ts (ArgTy (TVar Zero) : shiftArgs Zero ts) us SIZ of
            Refl -> Refl
substParamsCompDRCo d ts us (RCoPiD _ _ a2 a3) = case substParamsCompDCo d ts us a2 of
    Refl -> case substParamsCompDRCo (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero us) a3 of
        Refl -> case substParamsShiftCompDArgs Zero d LEZero ts (ArgTy (TVar Zero) : shiftArgs Zero ts) us SIZ of
            Refl -> Refl
substParamsCompDRCo d ts us (RCoCon _ a1) = case substParamsCompDRArgs d ts us a1 of
    Refl -> Refl
substParamsCompDRCo d ts us (RCoApp a0 a1) = case substParamsCompDRCo d ts us a0 of
    Refl -> case substParamsCompDCo d ts us a1 of
        Refl -> Refl
substParamsCompDRCo d ts us (RCoDom a0) = case substParamsCompDRCo d ts us a0 of
    Refl -> Refl
substParamsCompDRCo d ts us (RCoCod a0) = case substParamsCompDRCo d ts us a0 of
    Refl -> Refl
substParamsCompDRCo d ts us (RCoInst a0 a1) = case substParamsCompDRCo d ts us a0 of
    Refl -> case substParamsCompDTy d ts us a1 of
        Refl -> Refl
substParamsCompDRCo d ts us (RCoInstK a0 a1) = case substParamsCompDRCo d ts us a0 of
    Refl -> case substParamsCompDTy d ts us a1 of
        Refl -> Refl
substParamsCompDRCo d ts us (RCoInstArr a0 a1) = case substParamsCompDRCo d ts us a0 of
    Refl -> case substParamsCompDTy d ts us a1 of
        Refl -> Refl
substParamsCompDRCo d ts us (RCoFunDom a0) = case substParamsCompDRCo d ts us a0 of
    Refl -> Refl
substParamsCompDRCo d ts us (RCoFunInst a0 a1) = case substParamsCompDRCo d ts us a0 of
    Refl -> case substParamsCompDE d ts us a1 of
        Refl -> Refl
substParamsCompDRCo d ts us (RCoPiDom a0) = case substParamsCompDRCo d ts us a0 of
    Refl -> Refl
substParamsCompDRCo d ts us (RCoInstR a0 a1) = case substParamsCompDRCo d ts us a0 of
    Refl -> case substParamsCompDE d ts us a1 of
        Refl -> Refl
substParamsCompDRCo d ts us (RCoCoInst a0 a1) = case substParamsCompDRCo d ts us a0 of
    Refl -> case substParamsCompDCo d ts us a1 of
        Refl -> Refl
substParamsCompDRCo d ts us (RCoRCoArrL a0) = case substParamsCompDRCo d ts us a0 of
    Refl -> Refl
substParamsCompDRCo d ts us (RCoRCoArrR a0) = case substParamsCompDRCo d ts us a0 of
    Refl -> Refl
substParamsCompDRCo d ts us (RCoRCoInst a0 a1) = case substParamsCompDRCo d ts us a0 of
    Refl -> case substParamsCompDRCo d ts us a1 of
        Refl -> Refl
substParamsCompDRCo d ts us (RCoField _ _ a2 a3 a4 a5) = case substParamsCompDTys d ts us a2 of
    Refl -> case substParamsCompDRArgs d ts us a3 of
        Refl -> case substParamsCompDEs d ts us a4 of
            Refl -> case substParamsCompDRCo d ts us a5 of
                Refl -> Refl

substParamsCompDRArg :: foreach (d :: Nat) (ts :: List Arg) (us :: List Arg) (t :: RArg) -> substParamsRArgD d ts (substParamsRArgD d us t) :~: substParamsRArgD d (substParamsArgsD d ts us) t
substParamsCompDRArg d ts us (RANom a0) = case substParamsCompDCo d ts us a0 of
    Refl -> Refl
substParamsCompDRArg d ts us (RARep a0) = case substParamsCompDRCo d ts us a0 of
    Refl -> Refl
substParamsCompDRArg d ts us (RAPhant a0 a1) = case substParamsCompDTy d ts us a0 of
    Refl -> case substParamsCompDTy d ts us a1 of
        Refl -> Refl

substParamsCompDRArgs :: foreach (d :: Nat) (ts :: List Arg) (us :: List Arg) (t :: List RArg) -> substParamsRArgsD d ts (substParamsRArgsD d us t) :~: substParamsRArgsD d (substParamsArgsD d ts us) t
substParamsCompDRArgs _ _ _ [] = Refl
substParamsCompDRArgs d ts us (a : as) = case substParamsCompDRArg d ts us a of
    Refl -> case substParamsCompDRArgs d ts us as of
        Refl -> Refl

substParamsCompDE :: foreach (d :: Nat) (ts :: List Arg) (us :: List Arg) (t :: Expr) -> substParamsED d ts (substParamsED d us t) :~: substParamsED d (substParamsArgsD d ts us) t
substParamsCompDE d ts us (EVar x) = case substParamsUnreflectD d ts (argTy (argAt us x)) of
    Refl -> case substParamsArgTyAt d ts us x of
        Refl -> Refl
substParamsCompDE _ _ _ (EMatch _) = Refl
substParamsCompDE d ts us (ELam a0 a1) = case substParamsCompDTy d ts us a0 of
    Refl -> case substParamsCompDE (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero us) a1 of
        Refl -> case substParamsShiftCompDArgs Zero d LEZero ts (ArgTy (TVar Zero) : shiftArgs Zero ts) us SIZ of
            Refl -> Refl
substParamsCompDE d ts us (ELamR _ a1 a2) = case substParamsCompDTy d ts us a1 of
    Refl -> case substParamsCompDE (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero us) a2 of
        Refl -> case substParamsShiftCompDArgs Zero d LEZero ts (ArgTy (TVar Zero) : shiftArgs Zero ts) us SIZ of
            Refl -> Refl
substParamsCompDE d ts us (EApp a0 a1) = case substParamsCompDE d ts us a0 of
    Refl -> case substParamsCompDE d ts us a1 of
        Refl -> Refl
substParamsCompDE d ts us (ETLam a0 a1) = case substParamsCompDK d ts us a0 of
    Refl -> case substParamsCompDE (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero us) a1 of
        Refl -> case substParamsShiftCompDArgs Zero d LEZero ts (ArgTy (TVar Zero) : shiftArgs Zero ts) us SIZ of
            Refl -> Refl
substParamsCompDE d ts us (ETApp a0 a1) = case substParamsCompDE d ts us a0 of
    Refl -> case substParamsCompDTy d ts us a1 of
        Refl -> Refl
substParamsCompDE d ts us (ECoLam a0 a1 a2) = case substParamsCompDTy d ts us a0 of
    Refl -> case substParamsCompDTy d ts us a1 of
        Refl -> case substParamsCompDE (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero us) a2 of
            Refl -> case substParamsShiftCompDArgs Zero d LEZero ts (ArgTy (TVar Zero) : shiftArgs Zero ts) us SIZ of
                Refl -> Refl
substParamsCompDE d ts us (ECoLamR a0 a1 a2) = case substParamsCompDTy d ts us a0 of
    Refl -> case substParamsCompDTy d ts us a1 of
        Refl -> case substParamsCompDE (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero us) a2 of
            Refl -> case substParamsShiftCompDArgs Zero d LEZero ts (ArgTy (TVar Zero) : shiftArgs Zero ts) us SIZ of
                Refl -> Refl
substParamsCompDE d ts us (EPack a0 a1 a2) = case substParamsCompDTy d ts us a0 of
    Refl -> case substParamsCompDTy d ts us a1 of
        Refl -> case substParamsCompDE d ts us a2 of
            Refl -> Refl
substParamsCompDE d ts us (EUnpack a0 a1 a2 a3) = case substParamsCompDTy d ts us a0 of
    Refl -> case substParamsCompDE d ts us a1 of
        Refl -> case substParamsCompDTy d ts us a2 of
            Refl -> case substParamsCompDE (Succ (Succ d)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero us)) a3 of
                Refl -> case substParamsShiftCompDArgs Zero d LEZero ts (ArgTy (TVar Zero) : shiftArgs Zero ts) us SIZ of
                    Refl -> case substParamsShiftCompDArgs Zero (Succ d) LEZero (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) (ArgTy (TVar Zero) : shiftArgs Zero us) SIZ of
                        Refl -> Refl
substParamsCompDE d ts us (EObservedCase a0 a1 a2 a3 a4) = case substParamsCompDTy d ts us a0 of
    Refl -> case substParamsCompDE d ts us a1 of
        Refl -> case substParamsCompDE d ts us a2 of
            Refl -> case substParamsCompDTy d ts us a3 of
                Refl -> case substParamsCompDEs (Succ (Succ d)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero us)) a4 of
                    Refl -> case substParamsShiftCompDArgs Zero d LEZero ts (ArgTy (TVar Zero) : shiftArgs Zero ts) us SIZ of
                        Refl -> case substParamsShiftCompDArgs Zero (Succ d) LEZero (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) (ArgTy (TVar Zero) : shiftArgs Zero us) SIZ of
                            Refl -> Refl
substParamsCompDE d ts us (EObservedField a0 a1 a2) = case substParamsCompDTy d ts us a0 of
    Refl -> case substParamsCompDE d ts us a1 of
        Refl -> case substParamsCompDE d ts us a2 of
            Refl -> Refl
substParamsCompDE d ts us (EPrivateField a0 a1 a2) = case substParamsCompDTy d ts us a0 of
    Refl -> case substParamsCompDE d ts us a1 of
        Refl -> case substParamsCompDE d ts us a2 of
            Refl -> Refl
substParamsCompDE d ts us (EUnpackNested a0 a1 a2 a3) = case substParamsCompDTy d ts us a0 of
    Refl -> case substParamsCompDE d ts us a1 of
        Refl -> case substParamsCompDTy d ts us a2 of
            Refl -> case substParamsCompDEs (Succ (Succ d)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero us)) a3 of
                Refl -> case substParamsShiftCompDArgs Zero d LEZero ts (ArgTy (TVar Zero) : shiftArgs Zero ts) us SIZ of
                    Refl -> case substParamsShiftCompDArgs Zero (Succ d) LEZero (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) (ArgTy (TVar Zero) : shiftArgs Zero us) SIZ of
                        Refl -> Refl
substParamsCompDE d ts us (EUnpackCase a0 a1 a2 a3) = case substParamsCompDTy d ts us a0 of
    Refl -> case substParamsCompDE d ts us a1 of
        Refl -> case substParamsCompDTy d ts us a2 of
            Refl -> case substParamsCompDEs (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero us) a3 of
                Refl -> case substParamsShiftCompDArgs Zero d LEZero ts (ArgTy (TVar Zero) : shiftArgs Zero ts) us SIZ of
                    Refl -> Refl
substParamsCompDE d ts us (EUnpackPack a0 a1 a2 a3) = case substParamsCompDTy d ts us a0 of
    Refl -> case substParamsCompDTy d ts us a1 of
        Refl -> case substParamsCompDE d ts us a2 of
            Refl -> case substParamsCompDE (Succ (Succ d)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero us)) a3 of
                Refl -> case substParamsShiftCompDArgs Zero d LEZero ts (ArgTy (TVar Zero) : shiftArgs Zero ts) us SIZ of
                    Refl -> case substParamsShiftCompDArgs Zero (Succ d) LEZero (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) (ArgTy (TVar Zero) : shiftArgs Zero us) SIZ of
                        Refl -> Refl
substParamsCompDE d ts us (ECoApp a0 a1) = case substParamsCompDE d ts us a0 of
    Refl -> case substParamsCompDCo d ts us a1 of
        Refl -> Refl
substParamsCompDE d ts us (ECoAppR a0 a1) = case substParamsCompDE d ts us a0 of
    Refl -> case substParamsCompDRCo d ts us a1 of
        Refl -> Refl
substParamsCompDE d ts us (ECast a0 a1) = case substParamsCompDE d ts us a0 of
    Refl -> case substParamsCompDCo d ts us a1 of
        Refl -> Refl
substParamsCompDE d ts us (ECastR a0 a1) = case substParamsCompDE d ts us a0 of
    Refl -> case substParamsCompDRCo d ts us a1 of
        Refl -> Refl
substParamsCompDE d ts us (ECon _ _ a2 _ a4 a5 a6) = case substParamsCompDTys d ts us a2 of
    Refl -> case substParamsCompDTys d ts us a4 of
        Refl -> case substParamsCompDRArgs d ts us a5 of
            Refl -> case substParamsCompDEs d ts us a6 of
                Refl -> Refl
substParamsCompDE d ts us (ECaseLit a0 a1 _ a3 a4) = case substParamsCompDE d ts us a0 of
    Refl -> case substParamsCompDTy d ts us a1 of
        Refl -> case substParamsCompDEs (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero us) a3 of
            Refl -> case substParamsCompDE (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero us) a4 of
                Refl -> case substParamsShiftCompDArgs Zero d LEZero ts (ArgTy (TVar Zero) : shiftArgs Zero ts) us SIZ of
                    Refl -> Refl
substParamsCompDE d ts us (ECase a0 a1 a2) = case substParamsCompDE d ts us a0 of
    Refl -> case substParamsCompDTy d ts us a1 of
        Refl -> case substParamsCompDEs d ts us a2 of
            Refl -> Refl
substParamsCompDE d ts us (ECaseMatch a0 a1 a2 a3) = case substParamsCompDE d ts us a0 of
    Refl -> case substParamsCompDTy d ts us a1 of
        Refl -> case substParamsCompDE d ts us a2 of
            Refl -> case substParamsCompDE d ts us a3 of
                Refl -> Refl
substParamsCompDE d ts us (ECaseR a0 a1 a2 a3 a4) = case substParamsCompDTy d ts us a0 of
    Refl -> case substParamsCompDE d ts us a1 of
        Refl -> case substParamsCompDCo d ts us a2 of
            Refl -> case substParamsCompDTy d ts us a3 of
                Refl -> case substParamsCompDEs d ts us a4 of
                    Refl -> Refl
substParamsCompDE d ts us (ELet a0 a1 a2) = case substParamsCompDTy d ts us a0 of
    Refl -> case substParamsCompDE d ts us a1 of
        Refl -> case substParamsCompDE (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero us) a2 of
            Refl -> case substParamsShiftCompDArgs Zero d LEZero ts (ArgTy (TVar Zero) : shiftArgs Zero ts) us SIZ of
                Refl -> Refl
substParamsCompDE d ts us (EFix a0 a1) = case substParamsCompDTy d ts us a0 of
    Refl -> case substParamsCompDE (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero us) a1 of
        Refl -> case substParamsShiftCompDArgs Zero d LEZero ts (ArgTy (TVar Zero) : shiftArgs Zero ts) us SIZ of
            Refl -> Refl
substParamsCompDE _ _ _ (ELit _) = Refl
substParamsCompDE d ts us (ETy a0) = case substParamsCompDTy d ts us a0 of
    Refl -> Refl
substParamsCompDE d ts us (EAbsurd a0 a1) = case substParamsCompDTy d ts us a0 of
    Refl -> case substParamsCompDCo d ts us a1 of
        Refl -> Refl

substParamsCompDEs :: foreach (d :: Nat) (ts :: List Arg) (us :: List Arg) (t :: List Expr) -> substParamsEsD d ts (substParamsEsD d us t) :~: substParamsEsD d (substParamsArgsD d ts us) t
substParamsCompDEs _ _ _ [] = Refl
substParamsCompDEs d ts us (a : as) = case substParamsCompDE d ts us a of
    Refl -> case substParamsCompDEs d ts us as of
        Refl -> Refl

substParamsKindComp :: foreach (ts :: List Arg) (us :: List Arg) (k :: Kind) -> substParamsKindD Zero ts (substParamsKindD Zero us k) :~: substParamsKindD Zero (substParamsArgsD Zero ts us) k
substParamsKindComp ts us k = substParamsCompDK Zero ts us k
substParamsComp :: foreach (ts :: List Arg) (us :: List Arg) (f :: Ty) -> substParamsD Zero ts (substParamsD Zero us f) :~: substParamsD Zero (substParamsArgsD Zero ts us) f
substParamsComp ts us f = substParamsCompDTy Zero ts us f
substParamsListComp :: foreach (ts :: List Arg) (us :: List Arg) (vs :: List Ty) -> substParamsListD Zero ts (substParamsListD Zero us vs) :~: substParamsListD Zero (substParamsArgsD Zero ts us) vs
substParamsListComp ts us vs = substParamsCompDTys Zero ts us vs
iterDistKType :: foreach (d :: Nat) (ts :: List Arg) -> iterSubstKind d ts KType :~: KType
iterDistKType _ [] = Refl
iterDistKType d (_ : ts) = case iterDistKType (Succ d) ts of
    Refl -> Refl

iterDistKUnboxed :: foreach (d :: Nat) (ts :: List Arg) (a0 :: UnliftedRep) -> iterSubstKind d ts (KUnboxed a0) :~: KUnboxed a0
iterDistKUnboxed _ [] _ = Refl
iterDistKUnboxed d (_ : ts) a0 = case iterDistKUnboxed (Succ d) ts a0 of
    Refl -> Refl

iterDistKTy :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) -> iterSubstKind d ts (KTy a0) :~: KTy (iterSubstTy d ts a0)
iterDistKTy _ [] _ = Refl
iterDistKTy d (_ : ts) a0 = case iterDistKTy (Succ d) ts a0 of
    Refl -> Refl

iterDistKFun :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) (a1 :: Kind) (a2 :: Kind) -> iterSubstKind d ts (KFun a0 a1 a2) :~: KFun (iterSubstTy d ts a0) (iterSubstKind d ts a1) (iterSubstKind (Succ d) ts a2)
iterDistKFun _ [] _ _ _ = Refl
iterDistKFun d (_ : ts) a0 a1 a2 = case iterDistKFun (Succ d) ts a0 a1 a2 of
    Refl -> Refl

iterDistTMatchability :: foreach (d :: Nat) (ts :: List Arg) -> iterSubstTy d ts TMatchability :~: TMatchability
iterDistTMatchability _ [] = Refl
iterDistTMatchability d (_ : ts) = case iterDistTMatchability (Succ d) ts of
    Refl -> Refl

iterDistTHidden :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Expr) -> iterSubstTy d ts (THidden a0) :~: THidden (iterSubstE d ts a0)
iterDistTHidden _ [] _ = Refl
iterDistTHidden d (_ : ts) a0 = case iterDistTHidden (Succ d) ts a0 of
    Refl -> Refl

iterDistTArr :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) (a1 :: Ty) (a2 :: Ty) -> iterSubstTy d ts (TArr a0 a1 a2) :~: TArr (iterSubstTy d ts a0) (iterSubstTy d ts a1) (iterSubstTy d ts a2)
iterDistTArr _ [] _ _ _ = Refl
iterDistTArr d (_ : ts) a0 a1 a2 = case iterDistTArr (Succ d) ts a0 a1 a2 of
    Refl -> Refl

iterDistTAll :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) (a1 :: Kind) (a2 :: Ty) -> iterSubstTy d ts (TAll a0 a1 a2) :~: TAll (iterSubstTy d ts a0) (iterSubstKind d ts a1) (iterSubstTy (Succ d) ts a2)
iterDistTAll _ [] _ _ _ = Refl
iterDistTAll d (_ : ts) a0 a1 a2 = case iterDistTAll (Succ d) ts a0 a1 a2 of
    Refl -> Refl

iterDistTExists :: foreach (d :: Nat) (ts :: List Arg) (a0 :: ExistsFlag) (a1 :: Kind) (a2 :: Ty) -> iterSubstTy d ts (TExists a0 a1 a2) :~: TExists a0 (iterSubstKind d ts a1) (iterSubstTy (Succ d) ts a2)
iterDistTExists _ [] _ _ _ = Refl
iterDistTExists d (_ : ts) a0 a1 a2 = case iterDistTExists (Succ d) ts a0 a1 a2 of
    Refl -> Refl

iterDistTPi :: foreach (d :: Nat) (ts :: List Arg) (a0 :: RetVis) (a1 :: Ty) (a2 :: Ty) -> iterSubstTy d ts (TPi a0 a1 a2) :~: TPi a0 (iterSubstTy d ts a1) (iterSubstTy (Succ d) ts a2)
iterDistTPi _ [] _ _ _ = Refl
iterDistTPi d (_ : ts) a0 a1 a2 = case iterDistTPi (Succ d) ts a0 a1 a2 of
    Refl -> Refl

iterDistTCoArr :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) (a1 :: Ty) (a2 :: Ty) -> iterSubstTy d ts (TCoArr a0 a1 a2) :~: TCoArr (iterSubstTy d ts a0) (iterSubstTy d ts a1) (iterSubstTy (Succ d) ts a2)
iterDistTCoArr _ [] _ _ _ = Refl
iterDistTCoArr d (_ : ts) a0 a1 a2 = case iterDistTCoArr (Succ d) ts a0 a1 a2 of
    Refl -> Refl

iterDistTCoArrR :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) (a1 :: Ty) (a2 :: Ty) -> iterSubstTy d ts (TCoArrR a0 a1 a2) :~: TCoArrR (iterSubstTy d ts a0) (iterSubstTy d ts a1) (iterSubstTy (Succ d) ts a2)
iterDistTCoArrR _ [] _ _ _ = Refl
iterDistTCoArrR d (_ : ts) a0 a1 a2 = case iterDistTCoArrR (Succ d) ts a0 a1 a2 of
    Refl -> Refl

iterDistTCon :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Nat) -> iterSubstTy d ts (TCon a0) :~: TCon a0
iterDistTCon _ [] _ = Refl
iterDistTCon d (_ : ts) a0 = case iterDistTCon (Succ d) ts a0 of
    Refl -> Refl

iterDistTFam :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Nat) (a1 :: List Ty) -> iterSubstTy d ts (TFam a0 a1) :~: TFam a0 (iterSubstTys d ts a1)
iterDistTFam _ [] _ _ = Refl
iterDistTFam d (_ : ts) a0 a1 = case iterDistTFam (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistTPrim :: foreach (d :: Nat) (ts :: List Arg) (a0 :: PrimTy) -> iterSubstTy d ts (TPrim a0) :~: TPrim a0
iterDistTPrim _ [] _ = Refl
iterDistTPrim d (_ : ts) a0 = case iterDistTPrim (Succ d) ts a0 of
    Refl -> Refl

iterDistTApp :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) (a1 :: Ty) -> iterSubstTy d ts (TApp a0 a1) :~: TApp (iterSubstTy d ts a0) (iterSubstTy d ts a1)
iterDistTApp _ [] _ _ = Refl
iterDistTApp d (_ : ts) a0 a1 = case iterDistTApp (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistTCast :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) (a1 :: RCo) -> iterSubstTy d ts (TCast a0 a1) :~: TCast (iterSubstTy d ts a0) (iterSubstRCo d ts a1)
iterDistTCast _ [] _ _ = Refl
iterDistTCast d (_ : ts) a0 a1 = case iterDistTCast (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistTCo :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Co) -> iterSubstTy d ts (TCo a0) :~: TCo (iterSubstCo d ts a0)
iterDistTCo _ [] _ = Refl
iterDistTCo d (_ : ts) a0 = case iterDistTCo (Succ d) ts a0 of
    Refl -> Refl

iterDistTPro :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Nat) (a1 :: Nat) (a2 :: List Ty) (a3 :: List Ty) -> iterSubstTy d ts (TPro a0 a1 a2 a3) :~: TPro a0 a1 (iterSubstTys d ts a2) (iterSubstTys d ts a3)
iterDistTPro _ [] _ _ _ _ = Refl
iterDistTPro d (_ : ts) a0 a1 a2 a3 = case iterDistTPro (Succ d) ts a0 a1 a2 a3 of
    Refl -> Refl

iterDistTTm :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Expr) -> iterSubstTy d ts (TTm a0) :~: TTm (iterSubstE d ts a0)
iterDistTTm _ [] _ = Refl
iterDistTTm d (_ : ts) a0 = case iterDistTTm (Succ d) ts a0 of
    Refl -> Refl

iterDistNilTys :: foreach (d :: Nat) (ts :: List Arg) -> iterSubstTys d ts [] :~: []
iterDistNilTys _ [] = Refl
iterDistNilTys d (_ : ts) = case iterDistNilTys (Succ d) ts of
    Refl -> Refl

iterDistConsTys :: foreach (d :: Nat) (ts :: List Arg) (a :: Ty) (as :: List Ty) -> iterSubstTys d ts (a : as) :~: iterSubstTy d ts a : iterSubstTys d ts as
iterDistConsTys _ [] _ _ = Refl
iterDistConsTys d (_ : ts) a as = case iterDistConsTys (Succ d) ts a as of
    Refl -> Refl

iterDistCoRefl :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) -> iterSubstCo d ts (CoRefl a0) :~: CoRefl (iterSubstTy d ts a0)
iterDistCoRefl _ [] _ = Refl
iterDistCoRefl d (_ : ts) a0 = case iterDistCoRefl (Succ d) ts a0 of
    Refl -> Refl

iterDistCoSym :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Co) -> iterSubstCo d ts (CoSym a0) :~: CoSym (iterSubstCo d ts a0)
iterDistCoSym _ [] _ = Refl
iterDistCoSym d (_ : ts) a0 = case iterDistCoSym (Succ d) ts a0 of
    Refl -> Refl

iterDistCoTrans :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Co) (a1 :: Co) -> iterSubstCo d ts (CoTrans a0 a1) :~: CoTrans (iterSubstCo d ts a0) (iterSubstCo d ts a1)
iterDistCoTrans _ [] _ _ = Refl
iterDistCoTrans d (_ : ts) a0 a1 = case iterDistCoTrans (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistCoCon :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Nat) (a1 :: List Co) -> iterSubstCo d ts (CoCon a0 a1) :~: CoCon a0 (iterSubstCos d ts a1)
iterDistCoCon _ [] _ _ = Refl
iterDistCoCon d (_ : ts) a0 a1 = case iterDistCoCon (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistCoFamily :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Nat) (a1 :: Nat) (a2 :: List Ty) (a3 :: List Ty) -> iterSubstCo d ts (CoFamily a0 a1 a2 a3) :~: CoFamily a0 a1 (iterSubstTys d ts a2) (iterSubstTys d ts a3)
iterDistCoFamily _ [] _ _ _ _ = Refl
iterDistCoFamily d (_ : ts) a0 a1 a2 a3 = case iterDistCoFamily (Succ d) ts a0 a1 a2 a3 of
    Refl -> Refl

iterDistCoFamilyCong :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Nat) (a1 :: List Co) -> iterSubstCo d ts (CoFamilyCong a0 a1) :~: CoFamilyCong a0 (iterSubstCos d ts a1)
iterDistCoFamilyCong _ [] _ _ = Refl
iterDistCoFamilyCong d (_ : ts) a0 a1 = case iterDistCoFamilyCong (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistCoApp :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Co) (a1 :: Co) -> iterSubstCo d ts (CoApp a0 a1) :~: CoApp (iterSubstCo d ts a0) (iterSubstCo d ts a1)
iterDistCoApp _ [] _ _ = Refl
iterDistCoApp d (_ : ts) a0 a1 = case iterDistCoApp (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistCoAppL :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Co) -> iterSubstCo d ts (CoAppL a0) :~: CoAppL (iterSubstCo d ts a0)
iterDistCoAppL _ [] _ = Refl
iterDistCoAppL d (_ : ts) a0 = case iterDistCoAppL (Succ d) ts a0 of
    Refl -> Refl

iterDistCoAppR :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Co) -> iterSubstCo d ts (CoAppR a0) :~: CoAppR (iterSubstCo d ts a0)
iterDistCoAppR _ [] _ = Refl
iterDistCoAppR d (_ : ts) a0 = case iterDistCoAppR (Succ d) ts a0 of
    Refl -> Refl

iterDistCoPro :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Nat) (a1 :: Nat) (a2 :: List Ty) (a3 :: List Co) -> iterSubstCo d ts (CoPro a0 a1 a2 a3) :~: CoPro a0 a1 (iterSubstTys d ts a2) (iterSubstCos d ts a3)
iterDistCoPro _ [] _ _ _ _ = Refl
iterDistCoPro d (_ : ts) a0 a1 a2 a3 = case iterDistCoPro (Succ d) ts a0 a1 a2 a3 of
    Refl -> Refl

iterDistCoStep :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Expr) (a1 :: Expr) -> iterSubstCo d ts (CoStep a0 a1) :~: CoStep (iterSubstE d ts a0) (iterSubstE d ts a1)
iterDistCoStep _ [] _ _ = Refl
iterDistCoStep d (_ : ts) a0 a1 = case iterDistCoStep (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistCoNth :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Nat) (a1 :: Co) -> iterSubstCo d ts (CoNth a0 a1) :~: CoNth a0 (iterSubstCo d ts a1)
iterDistCoNth _ [] _ _ = Refl
iterDistCoNth d (_ : ts) a0 a1 = case iterDistCoNth (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistCoField :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Nat) (a1 :: Nat) (a2 :: List Ty) (a3 :: List RArg) (a4 :: List Expr) (a5 :: Co) -> iterSubstCo d ts (CoField a0 a1 a2 a3 a4 a5) :~: CoField a0 a1 (iterSubstTys d ts a2) (iterSubstRArgs d ts a3) (iterSubstEs d ts a4) (iterSubstCo d ts a5)
iterDistCoField _ [] _ _ _ _ _ _ = Refl
iterDistCoField d (_ : ts) a0 a1 a2 a3 a4 a5 = case iterDistCoField (Succ d) ts a0 a1 a2 a3 a4 a5 of
    Refl -> Refl

iterDistCoCall :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Expr) (a1 :: List Co) -> iterSubstCo d ts (CoCall a0 a1) :~: CoCall (iterSubstE d ts a0) (iterSubstCos d ts a1)
iterDistCoCall _ [] _ _ = Refl
iterDistCoCall d (_ : ts) a0 a1 = case iterDistCoCall (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistCoCase :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Co) (a1 :: Co) (a2 :: List Co) -> iterSubstCo d ts (CoCase a0 a1 a2) :~: CoCase (iterSubstCo d ts a0) (iterSubstCo d ts a1) (iterSubstCos d ts a2)
iterDistCoCase _ [] _ _ _ = Refl
iterDistCoCase d (_ : ts) a0 a1 a2 = case iterDistCoCase (Succ d) ts a0 a1 a2 of
    Refl -> Refl

iterDistCoCaseR :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Co) (a1 :: Co) (a2 :: Co) (a3 :: Co) (a4 :: Co) (a5 :: List Co) -> iterSubstCo d ts (CoCaseR a0 a1 a2 a3 a4 a5) :~: CoCaseR (iterSubstCo d ts a0) (iterSubstCo d ts a1) (iterSubstCo d ts a2) (iterSubstCo d ts a3) (iterSubstCo d ts a4) (iterSubstCos d ts a5)
iterDistCoCaseR _ [] _ _ _ _ _ _ = Refl
iterDistCoCaseR d (_ : ts) a0 a1 a2 a3 a4 a5 = case iterDistCoCaseR (Succ d) ts a0 a1 a2 a3 a4 a5 of
    Refl -> Refl

iterDistCoFieldR :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Nat) (a1 :: Nat) (a2 :: List Ty) (a3 :: List RArg) (a4 :: List Expr) (a5 :: RCo) -> iterSubstCo d ts (CoFieldR a0 a1 a2 a3 a4 a5) :~: CoFieldR a0 a1 (iterSubstTys d ts a2) (iterSubstRArgs d ts a3) (iterSubstEs d ts a4) (iterSubstRCo d ts a5)
iterDistCoFieldR _ [] _ _ _ _ _ _ = Refl
iterDistCoFieldR d (_ : ts) a0 a1 a2 a3 a4 a5 = case iterDistCoFieldR (Succ d) ts a0 a1 a2 a3 a4 a5 of
    Refl -> Refl

iterDistCoCoArrL :: foreach (d :: Nat) (ts :: List Arg) (a0 :: RCo) -> iterSubstCo d ts (CoCoArrL a0) :~: CoCoArrL (iterSubstRCo d ts a0)
iterDistCoCoArrL _ [] _ = Refl
iterDistCoCoArrL d (_ : ts) a0 = case iterDistCoCoArrL (Succ d) ts a0 of
    Refl -> Refl

iterDistCoCoArrR :: foreach (d :: Nat) (ts :: List Arg) (a0 :: RCo) -> iterSubstCo d ts (CoCoArrR a0) :~: CoCoArrR (iterSubstRCo d ts a0)
iterDistCoCoArrR _ [] _ = Refl
iterDistCoCoArrR d (_ : ts) a0 = case iterDistCoCoArrR (Succ d) ts a0 of
    Refl -> Refl

iterDistCoAllDom :: foreach (d :: Nat) (ts :: List Arg) (a0 :: RCo) -> iterSubstCo d ts (CoAllDom a0) :~: CoAllDom (iterSubstRCo d ts a0)
iterDistCoAllDom _ [] _ = Refl
iterDistCoAllDom d (_ : ts) a0 = case iterDistCoAllDom (Succ d) ts a0 of
    Refl -> Refl

iterDistCoArr :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) (a1 :: Co) (a2 :: Co) -> iterSubstCo d ts (CoArr a0 a1 a2) :~: CoArr (iterSubstTy d ts a0) (iterSubstCo d ts a1) (iterSubstCo d ts a2)
iterDistCoArr _ [] _ _ _ = Refl
iterDistCoArr d (_ : ts) a0 a1 a2 = case iterDistCoArr (Succ d) ts a0 a1 a2 of
    Refl -> Refl

iterDistCoAllIndexDom :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) (a1 :: Ty) (a2 :: Co) (a3 :: Ty) -> iterSubstCo d ts (CoAllIndexDom a0 a1 a2 a3) :~: CoAllIndexDom (iterSubstTy d ts a0) (iterSubstTy d ts a1) (iterSubstCo d ts a2) (iterSubstTy d ts a3)
iterDistCoAllIndexDom _ [] _ _ _ _ = Refl
iterDistCoAllIndexDom d (_ : ts) a0 a1 a2 a3 = case iterDistCoAllIndexDom (Succ d) ts a0 a1 a2 a3 of
    Refl -> Refl

iterDistCoAllFunFlag :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) (a1 :: Co) (a2 :: Kind) (a3 :: Kind) (a4 :: Ty) -> iterSubstCo d ts (CoAllFunFlag a0 a1 a2 a3 a4) :~: CoAllFunFlag (iterSubstTy d ts a0) (iterSubstCo d ts a1) (iterSubstKind d ts a2) (iterSubstKind (Succ d) ts a3) (iterSubstTy d ts a4)
iterDistCoAllFunFlag _ [] _ _ _ _ _ = Refl
iterDistCoAllFunFlag d (_ : ts) a0 a1 a2 a3 a4 = case iterDistCoAllFunFlag (Succ d) ts a0 a1 a2 a3 a4 of
    Refl -> Refl

iterDistCoAllFunBody :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) (a1 :: Co) (a2 :: Kind) (a3 :: Kind) (a4 :: Ty) -> iterSubstCo d ts (CoAllFunBody a0 a1 a2 a3 a4) :~: CoAllFunBody (iterSubstTy d ts a0) (iterSubstCo d ts a1) (iterSubstKind d ts a2) (iterSubstKind (Succ d) ts a3) (iterSubstTy (Succ d) ts a4)
iterDistCoAllFunBody _ [] _ _ _ _ _ = Refl
iterDistCoAllFunBody d (_ : ts) a0 a1 a2 a3 a4 = case iterDistCoAllFunBody (Succ d) ts a0 a1 a2 a3 a4 of
    Refl -> Refl

iterDistCoAll :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) (a1 :: Kind) (a2 :: Co) -> iterSubstCo d ts (CoAll a0 a1 a2) :~: CoAll (iterSubstTy d ts a0) (iterSubstKind d ts a1) (iterSubstCo (Succ d) ts a2)
iterDistCoAll _ [] _ _ _ = Refl
iterDistCoAll d (_ : ts) a0 a1 a2 = case iterDistCoAll (Succ d) ts a0 a1 a2 of
    Refl -> Refl

iterDistCoExists :: foreach (d :: Nat) (ts :: List Arg) (a0 :: ExistsFlag) (a1 :: Co) -> iterSubstCo d ts (CoExists a0 a1) :~: CoExists a0 (iterSubstCo d ts a1)
iterDistCoExists _ [] _ _ = Refl
iterDistCoExists d (_ : ts) a0 a1 = case iterDistCoExists (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistCoPi :: foreach (d :: Nat) (ts :: List Arg) (a0 :: RetVis) (a1 :: RetVis) (a2 :: Ty) (a3 :: Co) -> iterSubstCo d ts (CoPi a0 a1 a2 a3) :~: CoPi a0 a1 (iterSubstTy d ts a2) (iterSubstCo (Succ d) ts a3)
iterDistCoPi _ [] _ _ _ _ = Refl
iterDistCoPi d (_ : ts) a0 a1 a2 a3 = case iterDistCoPi (Succ d) ts a0 a1 a2 a3 of
    Refl -> Refl

iterDistCoPiD :: foreach (d :: Nat) (ts :: List Arg) (a0 :: RetVis) (a1 :: RetVis) (a2 :: Co) (a3 :: Co) -> iterSubstCo d ts (CoPiD a0 a1 a2 a3) :~: CoPiD a0 a1 (iterSubstCo d ts a2) (iterSubstCo (Succ d) ts a3)
iterDistCoPiD _ [] _ _ _ _ = Refl
iterDistCoPiD d (_ : ts) a0 a1 a2 a3 = case iterDistCoPiD (Succ d) ts a0 a1 a2 a3 of
    Refl -> Refl

iterDistCoPiDom :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Co) -> iterSubstCo d ts (CoPiDom a0) :~: CoPiDom (iterSubstCo d ts a0)
iterDistCoPiDom _ [] _ = Refl
iterDistCoPiDom d (_ : ts) a0 = case iterDistCoPiDom (Succ d) ts a0 of
    Refl -> Refl

iterDistCoDom :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Co) -> iterSubstCo d ts (CoDom a0) :~: CoDom (iterSubstCo d ts a0)
iterDistCoDom _ [] _ = Refl
iterDistCoDom d (_ : ts) a0 = case iterDistCoDom (Succ d) ts a0 of
    Refl -> Refl

iterDistCoCod :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Co) -> iterSubstCo d ts (CoCod a0) :~: CoCod (iterSubstCo d ts a0)
iterDistCoCod _ [] _ = Refl
iterDistCoCod d (_ : ts) a0 = case iterDistCoCod (Succ d) ts a0 of
    Refl -> Refl

iterDistCoInst :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Co) (a1 :: Co) -> iterSubstCo d ts (CoInst a0 a1) :~: CoInst (iterSubstCo d ts a0) (iterSubstCo d ts a1)
iterDistCoInst _ [] _ _ = Refl
iterDistCoInst d (_ : ts) a0 a1 = case iterDistCoInst (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistCoInstR :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Co) (a1 :: Co) -> iterSubstCo d ts (CoInstR a0 a1) :~: CoInstR (iterSubstCo d ts a0) (iterSubstCo d ts a1)
iterDistCoInstR _ [] _ _ = Refl
iterDistCoInstR d (_ : ts) a0 a1 = case iterDistCoInstR (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistCoCoInst :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Co) (a1 :: Co) (a2 :: Co) -> iterSubstCo d ts (CoCoInst a0 a1 a2) :~: CoCoInst (iterSubstCo d ts a0) (iterSubstCo d ts a1) (iterSubstCo d ts a2)
iterDistCoCoInst _ [] _ _ _ = Refl
iterDistCoCoInst d (_ : ts) a0 a1 a2 = case iterDistCoCoInst (Succ d) ts a0 a1 a2 of
    Refl -> Refl

iterDistCoGRefl :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) (a1 :: Co) -> iterSubstCo d ts (CoGRefl a0 a1) :~: CoGRefl (iterSubstTy d ts a0) (iterSubstCo d ts a1)
iterDistCoGRefl _ [] _ _ = Refl
iterDistCoGRefl d (_ : ts) a0 a1 = case iterDistCoGRefl (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistCoGReflFun :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) (a1 :: RCo) -> iterSubstCo d ts (CoGReflFun a0 a1) :~: CoGReflFun (iterSubstTy d ts a0) (iterSubstRCo d ts a1)
iterDistCoGReflFun _ [] _ _ = Refl
iterDistCoGReflFun d (_ : ts) a0 a1 = case iterDistCoGReflFun (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistNilCos :: foreach (d :: Nat) (ts :: List Arg) -> iterSubstCos d ts [] :~: []
iterDistNilCos _ [] = Refl
iterDistNilCos d (_ : ts) = case iterDistNilCos (Succ d) ts of
    Refl -> Refl

iterDistConsCos :: foreach (d :: Nat) (ts :: List Arg) (a :: Co) (as :: List Co) -> iterSubstCos d ts (a : as) :~: iterSubstCo d ts a : iterSubstCos d ts as
iterDistConsCos _ [] _ _ = Refl
iterDistConsCos d (_ : ts) a as = case iterDistConsCos (Succ d) ts a as of
    Refl -> Refl

iterDistRCoRefl :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) -> iterSubstRCo d ts (RCoRefl a0) :~: RCoRefl (iterSubstTy d ts a0)
iterDistRCoRefl _ [] _ = Refl
iterDistRCoRefl d (_ : ts) a0 = case iterDistRCoRefl (Succ d) ts a0 of
    Refl -> Refl

iterDistRCoReplay :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) (a1 :: Ty) (a2 :: Expr) (a3 :: Expr) -> iterSubstRCo d ts (RCoReplay a0 a1 a2 a3) :~: RCoReplay (iterSubstTy d ts a0) (iterSubstTy d ts a1) (iterSubstE d ts a2) (iterSubstE d ts a3)
iterDistRCoReplay _ [] _ _ _ _ = Refl
iterDistRCoReplay d (_ : ts) a0 a1 a2 a3 = case iterDistRCoReplay (Succ d) ts a0 a1 a2 a3 of
    Refl -> Refl

iterDistRCoPackPush :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) (a1 :: Ty) (a2 :: Expr) (a3 :: RCo) -> iterSubstRCo d ts (RCoPackPush a0 a1 a2 a3) :~: RCoPackPush (iterSubstTy d ts a0) (iterSubstTy d ts a1) (iterSubstE d ts a2) (iterSubstRCo d ts a3)
iterDistRCoPackPush _ [] _ _ _ _ = Refl
iterDistRCoPackPush d (_ : ts) a0 a1 a2 a3 = case iterDistRCoPackPush (Succ d) ts a0 a1 a2 a3 of
    Refl -> Refl

iterDistRCoSym :: foreach (d :: Nat) (ts :: List Arg) (a0 :: RCo) -> iterSubstRCo d ts (RCoSym a0) :~: RCoSym (iterSubstRCo d ts a0)
iterDistRCoSym _ [] _ = Refl
iterDistRCoSym d (_ : ts) a0 = case iterDistRCoSym (Succ d) ts a0 of
    Refl -> Refl

iterDistRCoTrans :: foreach (d :: Nat) (ts :: List Arg) (a0 :: RCo) (a1 :: RCo) -> iterSubstRCo d ts (RCoTrans a0 a1) :~: RCoTrans (iterSubstRCo d ts a0) (iterSubstRCo d ts a1)
iterDistRCoTrans _ [] _ _ = Refl
iterDistRCoTrans d (_ : ts) a0 a1 = case iterDistRCoTrans (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistRCoSub :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Co) -> iterSubstRCo d ts (RCoSub a0) :~: RCoSub (iterSubstCo d ts a0)
iterDistRCoSub _ [] _ = Refl
iterDistRCoSub d (_ : ts) a0 = case iterDistRCoSub (Succ d) ts a0 of
    Refl -> Refl

iterDistRCoNew :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Nat) (a1 :: List Ty) -> iterSubstRCo d ts (RCoNew a0 a1) :~: RCoNew a0 (iterSubstTys d ts a1)
iterDistRCoNew _ [] _ _ = Refl
iterDistRCoNew d (_ : ts) a0 a1 = case iterDistRCoNew (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistRCoArr :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) (a1 :: RCo) (a2 :: RCo) -> iterSubstRCo d ts (RCoArr a0 a1 a2) :~: RCoArr (iterSubstTy d ts a0) (iterSubstRCo d ts a1) (iterSubstRCo d ts a2)
iterDistRCoArr _ [] _ _ _ = Refl
iterDistRCoArr d (_ : ts) a0 a1 a2 = case iterDistRCoArr (Succ d) ts a0 a1 a2 of
    Refl -> Refl

iterDistRCoAll :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) (a1 :: Kind) (a2 :: RCo) -> iterSubstRCo d ts (RCoAll a0 a1 a2) :~: RCoAll (iterSubstTy d ts a0) (iterSubstKind d ts a1) (iterSubstRCo (Succ d) ts a2)
iterDistRCoAll _ [] _ _ _ = Refl
iterDistRCoAll d (_ : ts) a0 a1 a2 = case iterDistRCoAll (Succ d) ts a0 a1 a2 of
    Refl -> Refl

iterDistRCoExists :: foreach (d :: Nat) (ts :: List Arg) (a0 :: ExistsFlag) (a1 :: RCo) -> iterSubstRCo d ts (RCoExists a0 a1) :~: RCoExists a0 (iterSubstRCo d ts a1)
iterDistRCoExists _ [] _ _ = Refl
iterDistRCoExists d (_ : ts) a0 a1 = case iterDistRCoExists (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistRCoPi :: foreach (d :: Nat) (ts :: List Arg) (a0 :: RetVis) (a1 :: RetVis) (a2 :: Ty) (a3 :: RCo) -> iterSubstRCo d ts (RCoPi a0 a1 a2 a3) :~: RCoPi a0 a1 (iterSubstTy d ts a2) (iterSubstRCo (Succ d) ts a3)
iterDistRCoPi _ [] _ _ _ _ = Refl
iterDistRCoPi d (_ : ts) a0 a1 a2 a3 = case iterDistRCoPi (Succ d) ts a0 a1 a2 a3 of
    Refl -> Refl

iterDistRCoPiD :: foreach (d :: Nat) (ts :: List Arg) (a0 :: RetVis) (a1 :: RetVis) (a2 :: Co) (a3 :: RCo) -> iterSubstRCo d ts (RCoPiD a0 a1 a2 a3) :~: RCoPiD a0 a1 (iterSubstCo d ts a2) (iterSubstRCo (Succ d) ts a3)
iterDistRCoPiD _ [] _ _ _ _ = Refl
iterDistRCoPiD d (_ : ts) a0 a1 a2 a3 = case iterDistRCoPiD (Succ d) ts a0 a1 a2 a3 of
    Refl -> Refl

iterDistRCoCon :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Nat) (a1 :: List RArg) -> iterSubstRCo d ts (RCoCon a0 a1) :~: RCoCon a0 (iterSubstRArgs d ts a1)
iterDistRCoCon _ [] _ _ = Refl
iterDistRCoCon d (_ : ts) a0 a1 = case iterDistRCoCon (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistRCoApp :: foreach (d :: Nat) (ts :: List Arg) (a0 :: RCo) (a1 :: Co) -> iterSubstRCo d ts (RCoApp a0 a1) :~: RCoApp (iterSubstRCo d ts a0) (iterSubstCo d ts a1)
iterDistRCoApp _ [] _ _ = Refl
iterDistRCoApp d (_ : ts) a0 a1 = case iterDistRCoApp (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistRCoDom :: foreach (d :: Nat) (ts :: List Arg) (a0 :: RCo) -> iterSubstRCo d ts (RCoDom a0) :~: RCoDom (iterSubstRCo d ts a0)
iterDistRCoDom _ [] _ = Refl
iterDistRCoDom d (_ : ts) a0 = case iterDistRCoDom (Succ d) ts a0 of
    Refl -> Refl

iterDistRCoCod :: foreach (d :: Nat) (ts :: List Arg) (a0 :: RCo) -> iterSubstRCo d ts (RCoCod a0) :~: RCoCod (iterSubstRCo d ts a0)
iterDistRCoCod _ [] _ = Refl
iterDistRCoCod d (_ : ts) a0 = case iterDistRCoCod (Succ d) ts a0 of
    Refl -> Refl

iterDistRCoInst :: foreach (d :: Nat) (ts :: List Arg) (a0 :: RCo) (a1 :: Ty) -> iterSubstRCo d ts (RCoInst a0 a1) :~: RCoInst (iterSubstRCo d ts a0) (iterSubstTy d ts a1)
iterDistRCoInst _ [] _ _ = Refl
iterDistRCoInst d (_ : ts) a0 a1 = case iterDistRCoInst (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistRCoInstK :: foreach (d :: Nat) (ts :: List Arg) (a0 :: RCo) (a1 :: Ty) -> iterSubstRCo d ts (RCoInstK a0 a1) :~: RCoInstK (iterSubstRCo d ts a0) (iterSubstTy d ts a1)
iterDistRCoInstK _ [] _ _ = Refl
iterDistRCoInstK d (_ : ts) a0 a1 = case iterDistRCoInstK (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistRCoInstArr :: foreach (d :: Nat) (ts :: List Arg) (a0 :: RCo) (a1 :: Ty) -> iterSubstRCo d ts (RCoInstArr a0 a1) :~: RCoInstArr (iterSubstRCo d ts a0) (iterSubstTy d ts a1)
iterDistRCoInstArr _ [] _ _ = Refl
iterDistRCoInstArr d (_ : ts) a0 a1 = case iterDistRCoInstArr (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistRCoFunDom :: foreach (d :: Nat) (ts :: List Arg) (a0 :: RCo) -> iterSubstRCo d ts (RCoFunDom a0) :~: RCoFunDom (iterSubstRCo d ts a0)
iterDistRCoFunDom _ [] _ = Refl
iterDistRCoFunDom d (_ : ts) a0 = case iterDistRCoFunDom (Succ d) ts a0 of
    Refl -> Refl

iterDistRCoFunInst :: foreach (d :: Nat) (ts :: List Arg) (a0 :: RCo) (a1 :: Expr) -> iterSubstRCo d ts (RCoFunInst a0 a1) :~: RCoFunInst (iterSubstRCo d ts a0) (iterSubstE d ts a1)
iterDistRCoFunInst _ [] _ _ = Refl
iterDistRCoFunInst d (_ : ts) a0 a1 = case iterDistRCoFunInst (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistRCoPiDom :: foreach (d :: Nat) (ts :: List Arg) (a0 :: RCo) -> iterSubstRCo d ts (RCoPiDom a0) :~: RCoPiDom (iterSubstRCo d ts a0)
iterDistRCoPiDom _ [] _ = Refl
iterDistRCoPiDom d (_ : ts) a0 = case iterDistRCoPiDom (Succ d) ts a0 of
    Refl -> Refl

iterDistRCoInstR :: foreach (d :: Nat) (ts :: List Arg) (a0 :: RCo) (a1 :: Expr) -> iterSubstRCo d ts (RCoInstR a0 a1) :~: RCoInstR (iterSubstRCo d ts a0) (iterSubstE d ts a1)
iterDistRCoInstR _ [] _ _ = Refl
iterDistRCoInstR d (_ : ts) a0 a1 = case iterDistRCoInstR (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistRCoCoInst :: foreach (d :: Nat) (ts :: List Arg) (a0 :: RCo) (a1 :: Co) -> iterSubstRCo d ts (RCoCoInst a0 a1) :~: RCoCoInst (iterSubstRCo d ts a0) (iterSubstCo d ts a1)
iterDistRCoCoInst _ [] _ _ = Refl
iterDistRCoCoInst d (_ : ts) a0 a1 = case iterDistRCoCoInst (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistRCoRCoArrL :: foreach (d :: Nat) (ts :: List Arg) (a0 :: RCo) -> iterSubstRCo d ts (RCoRCoArrL a0) :~: RCoRCoArrL (iterSubstRCo d ts a0)
iterDistRCoRCoArrL _ [] _ = Refl
iterDistRCoRCoArrL d (_ : ts) a0 = case iterDistRCoRCoArrL (Succ d) ts a0 of
    Refl -> Refl

iterDistRCoRCoArrR :: foreach (d :: Nat) (ts :: List Arg) (a0 :: RCo) -> iterSubstRCo d ts (RCoRCoArrR a0) :~: RCoRCoArrR (iterSubstRCo d ts a0)
iterDistRCoRCoArrR _ [] _ = Refl
iterDistRCoRCoArrR d (_ : ts) a0 = case iterDistRCoRCoArrR (Succ d) ts a0 of
    Refl -> Refl

iterDistRCoRCoInst :: foreach (d :: Nat) (ts :: List Arg) (a0 :: RCo) (a1 :: RCo) -> iterSubstRCo d ts (RCoRCoInst a0 a1) :~: RCoRCoInst (iterSubstRCo d ts a0) (iterSubstRCo d ts a1)
iterDistRCoRCoInst _ [] _ _ = Refl
iterDistRCoRCoInst d (_ : ts) a0 a1 = case iterDistRCoRCoInst (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistRCoField :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Nat) (a1 :: Nat) (a2 :: List Ty) (a3 :: List RArg) (a4 :: List Expr) (a5 :: RCo) -> iterSubstRCo d ts (RCoField a0 a1 a2 a3 a4 a5) :~: RCoField a0 a1 (iterSubstTys d ts a2) (iterSubstRArgs d ts a3) (iterSubstEs d ts a4) (iterSubstRCo d ts a5)
iterDistRCoField _ [] _ _ _ _ _ _ = Refl
iterDistRCoField d (_ : ts) a0 a1 a2 a3 a4 a5 = case iterDistRCoField (Succ d) ts a0 a1 a2 a3 a4 a5 of
    Refl -> Refl

iterDistRANom :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Co) -> iterSubstRArg d ts (RANom a0) :~: RANom (iterSubstCo d ts a0)
iterDistRANom _ [] _ = Refl
iterDistRANom d (_ : ts) a0 = case iterDistRANom (Succ d) ts a0 of
    Refl -> Refl

iterDistRARep :: foreach (d :: Nat) (ts :: List Arg) (a0 :: RCo) -> iterSubstRArg d ts (RARep a0) :~: RARep (iterSubstRCo d ts a0)
iterDistRARep _ [] _ = Refl
iterDistRARep d (_ : ts) a0 = case iterDistRARep (Succ d) ts a0 of
    Refl -> Refl

iterDistRAPhant :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) (a1 :: Ty) -> iterSubstRArg d ts (RAPhant a0 a1) :~: RAPhant (iterSubstTy d ts a0) (iterSubstTy d ts a1)
iterDistRAPhant _ [] _ _ = Refl
iterDistRAPhant d (_ : ts) a0 a1 = case iterDistRAPhant (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistNilRArgs :: foreach (d :: Nat) (ts :: List Arg) -> iterSubstRArgs d ts [] :~: []
iterDistNilRArgs _ [] = Refl
iterDistNilRArgs d (_ : ts) = case iterDistNilRArgs (Succ d) ts of
    Refl -> Refl

iterDistConsRArgs :: foreach (d :: Nat) (ts :: List Arg) (a :: RArg) (as :: List RArg) -> iterSubstRArgs d ts (a : as) :~: iterSubstRArg d ts a : iterSubstRArgs d ts as
iterDistConsRArgs _ [] _ _ = Refl
iterDistConsRArgs d (_ : ts) a as = case iterDistConsRArgs (Succ d) ts a as of
    Refl -> Refl

iterDistEMatch :: foreach (d :: Nat) (ts :: List Arg) (a0 :: MatchFlag) -> iterSubstE d ts (EMatch a0) :~: EMatch a0
iterDistEMatch _ [] _ = Refl
iterDistEMatch d (_ : ts) a0 = case iterDistEMatch (Succ d) ts a0 of
    Refl -> Refl

iterDistELam :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) (a1 :: Expr) -> iterSubstE d ts (ELam a0 a1) :~: ELam (iterSubstTy d ts a0) (iterSubstE (Succ d) ts a1)
iterDistELam _ [] _ _ = Refl
iterDistELam d (_ : ts) a0 a1 = case iterDistELam (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistELamR :: foreach (d :: Nat) (ts :: List Arg) (a0 :: RetVis) (a1 :: Ty) (a2 :: Expr) -> iterSubstE d ts (ELamR a0 a1 a2) :~: ELamR a0 (iterSubstTy d ts a1) (iterSubstE (Succ d) ts a2)
iterDistELamR _ [] _ _ _ = Refl
iterDistELamR d (_ : ts) a0 a1 a2 = case iterDistELamR (Succ d) ts a0 a1 a2 of
    Refl -> Refl

iterDistEApp :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Expr) (a1 :: Expr) -> iterSubstE d ts (EApp a0 a1) :~: EApp (iterSubstE d ts a0) (iterSubstE d ts a1)
iterDistEApp _ [] _ _ = Refl
iterDistEApp d (_ : ts) a0 a1 = case iterDistEApp (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistETLam :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Kind) (a1 :: Expr) -> iterSubstE d ts (ETLam a0 a1) :~: ETLam (iterSubstKind d ts a0) (iterSubstE (Succ d) ts a1)
iterDistETLam _ [] _ _ = Refl
iterDistETLam d (_ : ts) a0 a1 = case iterDistETLam (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistETApp :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Expr) (a1 :: Ty) -> iterSubstE d ts (ETApp a0 a1) :~: ETApp (iterSubstE d ts a0) (iterSubstTy d ts a1)
iterDistETApp _ [] _ _ = Refl
iterDistETApp d (_ : ts) a0 a1 = case iterDistETApp (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistECoLam :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) (a1 :: Ty) (a2 :: Expr) -> iterSubstE d ts (ECoLam a0 a1 a2) :~: ECoLam (iterSubstTy d ts a0) (iterSubstTy d ts a1) (iterSubstE (Succ d) ts a2)
iterDistECoLam _ [] _ _ _ = Refl
iterDistECoLam d (_ : ts) a0 a1 a2 = case iterDistECoLam (Succ d) ts a0 a1 a2 of
    Refl -> Refl

iterDistECoLamR :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) (a1 :: Ty) (a2 :: Expr) -> iterSubstE d ts (ECoLamR a0 a1 a2) :~: ECoLamR (iterSubstTy d ts a0) (iterSubstTy d ts a1) (iterSubstE (Succ d) ts a2)
iterDistECoLamR _ [] _ _ _ = Refl
iterDistECoLamR d (_ : ts) a0 a1 a2 = case iterDistECoLamR (Succ d) ts a0 a1 a2 of
    Refl -> Refl

iterDistEPack :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) (a1 :: Ty) (a2 :: Expr) -> iterSubstE d ts (EPack a0 a1 a2) :~: EPack (iterSubstTy d ts a0) (iterSubstTy d ts a1) (iterSubstE d ts a2)
iterDistEPack _ [] _ _ _ = Refl
iterDistEPack d (_ : ts) a0 a1 a2 = case iterDistEPack (Succ d) ts a0 a1 a2 of
    Refl -> Refl

iterDistEUnpack :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) (a1 :: Expr) (a2 :: Ty) (a3 :: Expr) -> iterSubstE d ts (EUnpack a0 a1 a2 a3) :~: EUnpack (iterSubstTy d ts a0) (iterSubstE d ts a1) (iterSubstTy d ts a2) (iterSubstE (Succ (Succ d)) ts a3)
iterDistEUnpack _ [] _ _ _ _ = Refl
iterDistEUnpack d (_ : ts) a0 a1 a2 a3 = case iterDistEUnpack (Succ d) ts a0 a1 a2 a3 of
    Refl -> Refl

iterDistEObservedCase :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) (a1 :: Expr) (a2 :: Expr) (a3 :: Ty) (a4 :: List Expr) -> iterSubstE d ts (EObservedCase a0 a1 a2 a3 a4) :~: EObservedCase (iterSubstTy d ts a0) (iterSubstE d ts a1) (iterSubstE d ts a2) (iterSubstTy d ts a3) (iterSubstEs (Succ (Succ d)) ts a4)
iterDistEObservedCase _ [] _ _ _ _ _ = Refl
iterDistEObservedCase d (_ : ts) a0 a1 a2 a3 a4 = case iterDistEObservedCase (Succ d) ts a0 a1 a2 a3 a4 of
    Refl -> Refl

iterDistEObservedField :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) (a1 :: Expr) (a2 :: Expr) -> iterSubstE d ts (EObservedField a0 a1 a2) :~: EObservedField (iterSubstTy d ts a0) (iterSubstE d ts a1) (iterSubstE d ts a2)
iterDistEObservedField _ [] _ _ _ = Refl
iterDistEObservedField d (_ : ts) a0 a1 a2 = case iterDistEObservedField (Succ d) ts a0 a1 a2 of
    Refl -> Refl

iterDistEPrivateField :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) (a1 :: Expr) (a2 :: Expr) -> iterSubstE d ts (EPrivateField a0 a1 a2) :~: EPrivateField (iterSubstTy d ts a0) (iterSubstE d ts a1) (iterSubstE d ts a2)
iterDistEPrivateField _ [] _ _ _ = Refl
iterDistEPrivateField d (_ : ts) a0 a1 a2 = case iterDistEPrivateField (Succ d) ts a0 a1 a2 of
    Refl -> Refl

iterDistEUnpackNested :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) (a1 :: Expr) (a2 :: Ty) (a3 :: List Expr) -> iterSubstE d ts (EUnpackNested a0 a1 a2 a3) :~: EUnpackNested (iterSubstTy d ts a0) (iterSubstE d ts a1) (iterSubstTy d ts a2) (iterSubstEs (Succ (Succ d)) ts a3)
iterDistEUnpackNested _ [] _ _ _ _ = Refl
iterDistEUnpackNested d (_ : ts) a0 a1 a2 a3 = case iterDistEUnpackNested (Succ d) ts a0 a1 a2 a3 of
    Refl -> Refl

iterDistEUnpackCase :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) (a1 :: Expr) (a2 :: Ty) (a3 :: List Expr) -> iterSubstE d ts (EUnpackCase a0 a1 a2 a3) :~: EUnpackCase (iterSubstTy d ts a0) (iterSubstE d ts a1) (iterSubstTy d ts a2) (iterSubstEs (Succ d) ts a3)
iterDistEUnpackCase _ [] _ _ _ _ = Refl
iterDistEUnpackCase d (_ : ts) a0 a1 a2 a3 = case iterDistEUnpackCase (Succ d) ts a0 a1 a2 a3 of
    Refl -> Refl

iterDistEUnpackPack :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) (a1 :: Ty) (a2 :: Expr) (a3 :: Expr) -> iterSubstE d ts (EUnpackPack a0 a1 a2 a3) :~: EUnpackPack (iterSubstTy d ts a0) (iterSubstTy d ts a1) (iterSubstE d ts a2) (iterSubstE (Succ (Succ d)) ts a3)
iterDistEUnpackPack _ [] _ _ _ _ = Refl
iterDistEUnpackPack d (_ : ts) a0 a1 a2 a3 = case iterDistEUnpackPack (Succ d) ts a0 a1 a2 a3 of
    Refl -> Refl

iterDistECoApp :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Expr) (a1 :: Co) -> iterSubstE d ts (ECoApp a0 a1) :~: ECoApp (iterSubstE d ts a0) (iterSubstCo d ts a1)
iterDistECoApp _ [] _ _ = Refl
iterDistECoApp d (_ : ts) a0 a1 = case iterDistECoApp (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistECoAppR :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Expr) (a1 :: RCo) -> iterSubstE d ts (ECoAppR a0 a1) :~: ECoAppR (iterSubstE d ts a0) (iterSubstRCo d ts a1)
iterDistECoAppR _ [] _ _ = Refl
iterDistECoAppR d (_ : ts) a0 a1 = case iterDistECoAppR (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistECast :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Expr) (a1 :: Co) -> iterSubstE d ts (ECast a0 a1) :~: ECast (iterSubstE d ts a0) (iterSubstCo d ts a1)
iterDistECast _ [] _ _ = Refl
iterDistECast d (_ : ts) a0 a1 = case iterDistECast (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistECastR :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Expr) (a1 :: RCo) -> iterSubstE d ts (ECastR a0 a1) :~: ECastR (iterSubstE d ts a0) (iterSubstRCo d ts a1)
iterDistECastR _ [] _ _ = Refl
iterDistECastR d (_ : ts) a0 a1 = case iterDistECastR (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistECon :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Nat) (a1 :: Nat) (a2 :: List Ty) (a3 :: List SlotTag) (a4 :: List Ty) (a5 :: List RArg) (a6 :: List Expr) -> iterSubstE d ts (ECon a0 a1 a2 a3 a4 a5 a6) :~: ECon a0 a1 (iterSubstTys d ts a2) a3 (iterSubstTys d ts a4) (iterSubstRArgs d ts a5) (iterSubstEs d ts a6)
iterDistECon _ [] _ _ _ _ _ _ _ = Refl
iterDistECon d (_ : ts) a0 a1 a2 a3 a4 a5 a6 = case iterDistECon (Succ d) ts a0 a1 a2 a3 a4 a5 a6 of
    Refl -> Refl

iterDistECaseLit :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Expr) (a1 :: Ty) (a2 :: List PrimLit) (a3 :: List Expr) (a4 :: Expr) -> iterSubstE d ts (ECaseLit a0 a1 a2 a3 a4) :~: ECaseLit (iterSubstE d ts a0) (iterSubstTy d ts a1) a2 (iterSubstEs (Succ d) ts a3) (iterSubstE (Succ d) ts a4)
iterDistECaseLit _ [] _ _ _ _ _ = Refl
iterDistECaseLit d (_ : ts) a0 a1 a2 a3 a4 = case iterDistECaseLit (Succ d) ts a0 a1 a2 a3 a4 of
    Refl -> Refl

iterDistECase :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Expr) (a1 :: Ty) (a2 :: List Expr) -> iterSubstE d ts (ECase a0 a1 a2) :~: ECase (iterSubstE d ts a0) (iterSubstTy d ts a1) (iterSubstEs d ts a2)
iterDistECase _ [] _ _ _ = Refl
iterDistECase d (_ : ts) a0 a1 a2 = case iterDistECase (Succ d) ts a0 a1 a2 of
    Refl -> Refl

iterDistECaseMatch :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Expr) (a1 :: Ty) (a2 :: Expr) (a3 :: Expr) -> iterSubstE d ts (ECaseMatch a0 a1 a2 a3) :~: ECaseMatch (iterSubstE d ts a0) (iterSubstTy d ts a1) (iterSubstE d ts a2) (iterSubstE d ts a3)
iterDistECaseMatch _ [] _ _ _ _ = Refl
iterDistECaseMatch d (_ : ts) a0 a1 a2 a3 = case iterDistECaseMatch (Succ d) ts a0 a1 a2 a3 of
    Refl -> Refl

iterDistECaseR :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) (a1 :: Expr) (a2 :: Co) (a3 :: Ty) (a4 :: List Expr) -> iterSubstE d ts (ECaseR a0 a1 a2 a3 a4) :~: ECaseR (iterSubstTy d ts a0) (iterSubstE d ts a1) (iterSubstCo d ts a2) (iterSubstTy d ts a3) (iterSubstEs d ts a4)
iterDistECaseR _ [] _ _ _ _ _ = Refl
iterDistECaseR d (_ : ts) a0 a1 a2 a3 a4 = case iterDistECaseR (Succ d) ts a0 a1 a2 a3 a4 of
    Refl -> Refl

iterDistELet :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) (a1 :: Expr) (a2 :: Expr) -> iterSubstE d ts (ELet a0 a1 a2) :~: ELet (iterSubstTy d ts a0) (iterSubstE d ts a1) (iterSubstE (Succ d) ts a2)
iterDistELet _ [] _ _ _ = Refl
iterDistELet d (_ : ts) a0 a1 a2 = case iterDistELet (Succ d) ts a0 a1 a2 of
    Refl -> Refl

iterDistEFix :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) (a1 :: Expr) -> iterSubstE d ts (EFix a0 a1) :~: EFix (iterSubstTy d ts a0) (iterSubstE (Succ d) ts a1)
iterDistEFix _ [] _ _ = Refl
iterDistEFix d (_ : ts) a0 a1 = case iterDistEFix (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistELit :: foreach (d :: Nat) (ts :: List Arg) (a0 :: PrimLit) -> iterSubstE d ts (ELit a0) :~: ELit a0
iterDistELit _ [] _ = Refl
iterDistELit d (_ : ts) a0 = case iterDistELit (Succ d) ts a0 of
    Refl -> Refl

iterDistETy :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) -> iterSubstE d ts (ETy a0) :~: ETy (iterSubstTy d ts a0)
iterDistETy _ [] _ = Refl
iterDistETy d (_ : ts) a0 = case iterDistETy (Succ d) ts a0 of
    Refl -> Refl

iterDistEAbsurd :: foreach (d :: Nat) (ts :: List Arg) (a0 :: Ty) (a1 :: Co) -> iterSubstE d ts (EAbsurd a0 a1) :~: EAbsurd (iterSubstTy d ts a0) (iterSubstCo d ts a1)
iterDistEAbsurd _ [] _ _ = Refl
iterDistEAbsurd d (_ : ts) a0 a1 = case iterDistEAbsurd (Succ d) ts a0 a1 of
    Refl -> Refl

iterDistNilEs :: foreach (d :: Nat) (ts :: List Arg) -> iterSubstEs d ts [] :~: []
iterDistNilEs _ [] = Refl
iterDistNilEs d (_ : ts) = case iterDistNilEs (Succ d) ts of
    Refl -> Refl

iterDistConsEs :: foreach (d :: Nat) (ts :: List Arg) (a :: Expr) (as :: List Expr) -> iterSubstEs d ts (a : as) :~: iterSubstE d ts a : iterSubstEs d ts as
iterDistConsEs _ [] _ _ = Refl
iterDistConsEs d (_ : ts) a as = case iterDistConsEs (Succ d) ts a as of
    Refl -> Refl

substParamsEqIterK :: foreach (d :: Nat) (ts :: List Arg) (t :: Kind) -> AllCanonArgs ts -> I.ImageK (I.Bounds (addNat d (lenArgs ts)) (addNat d (lenArgs ts))) t -> substParamsKindD d (idVarsPrefix d ts) t :~: iterSubstKind d ts t
substParamsEqIterK d ts _ ac (I.ImageK (Is t) Refl) = scopedIterK d ts t ac

scopedIterK :: foreach (d :: Nat) (ts :: List Arg) (t :: I.Kind (I.Bounds (addNat d (lenArgs ts)) (addNat d (lenArgs ts)))) -> AllCanonArgs ts -> substParamsKindD d (idVarsPrefix d ts) (I.forgetK t) :~: iterSubstKind d ts (I.forgetK t)
scopedIterK d ts I.KType _ = case iterDistKType d ts of
    Refl -> Refl
scopedIterK d ts (I.KUnboxed x0) _ = case iterDistKUnboxed d ts x0 of
    Refl -> Refl
scopedIterK d ts (I.KTy x0) ac = case scopedIterTy d ts x0 ac of
    Refl -> case iterDistKTy d ts (I.forgetTy x0) of
        Refl -> Refl
scopedIterK d ts (I.KFun x0 x1 x2) ac = case scopedIterTy d ts x0 ac of
    Refl -> case scopedIterK d ts x1 ac of
        Refl -> case scopedIterK (Succ d) ts x2 ac of
            Refl -> case iterDistKFun d ts (I.forgetTy x0) (I.forgetK x1) (I.forgetK x2) of
                Refl -> Refl

substParamsEqIterTyD :: foreach (d :: Nat) (ts :: List Arg) (t :: Ty) -> AllCanonArgs ts -> I.ImageTy (I.Bounds (addNat d (lenArgs ts)) (addNat d (lenArgs ts))) t -> substParamsD d (idVarsPrefix d ts) t :~: iterSubstTy d ts t
substParamsEqIterTyD d ts _ ac (I.ImageTy (Is t) Refl) = scopedIterTy d ts t ac

scopedIterTy :: foreach (d :: Nat) (ts :: List Arg) (t :: I.Ty (I.Bounds (addNat d (lenArgs ts)) (addNat d (lenArgs ts)))) -> AllCanonArgs ts -> substParamsD d (idVarsPrefix d ts) (I.forgetTy t) :~: iterSubstTy d ts (I.forgetTy t)
scopedIterTy d ts (I.TVar i) ac = substParamsEqIterVar d ts (finToNat i) ac (I.finiteBound i)
scopedIterTy d ts I.TMatchability _ = case iterDistTMatchability d ts of
    Refl -> Refl
scopedIterTy d ts (I.THidden x0) ac = case scopedIterE d ts x0 ac of
    Refl -> case iterDistTHidden d ts (I.forgetE x0) of
        Refl -> Refl
scopedIterTy d ts (I.TArr x0 x1 x2) ac = case scopedIterTy d ts x0 ac of
    Refl -> case scopedIterTy d ts x1 ac of
        Refl -> case scopedIterTy d ts x2 ac of
            Refl -> case iterDistTArr d ts (I.forgetTy x0) (I.forgetTy x1) (I.forgetTy x2) of
                Refl -> Refl
scopedIterTy d ts (I.TAll x0 x1 x2) ac = case scopedIterTy d ts x0 ac of
    Refl -> case scopedIterK d ts x1 ac of
        Refl -> case scopedIterTy (Succ d) ts x2 ac of
            Refl -> case iterDistTAll d ts (I.forgetTy x0) (I.forgetK x1) (I.forgetTy x2) of
                Refl -> Refl
scopedIterTy d ts (I.TExists x0 x1 x2) ac = case scopedIterK d ts x1 ac of
    Refl -> case scopedIterTy (Succ d) ts x2 ac of
        Refl -> case iterDistTExists d ts x0 (I.forgetK x1) (I.forgetTy x2) of
            Refl -> Refl
scopedIterTy d ts (I.TPi x0 x1 x2) ac = case scopedIterTy d ts x1 ac of
    Refl -> case scopedIterTy (Succ d) ts x2 ac of
        Refl -> case iterDistTPi d ts x0 (I.forgetTy x1) (I.forgetTy x2) of
            Refl -> Refl
scopedIterTy d ts (I.TCoArr x0 x1 x2) ac = case scopedIterTy d ts x0 ac of
    Refl -> case scopedIterTy d ts x1 ac of
        Refl -> case scopedIterTy (Succ d) ts x2 ac of
            Refl -> case iterDistTCoArr d ts (I.forgetTy x0) (I.forgetTy x1) (I.forgetTy x2) of
                Refl -> Refl
scopedIterTy d ts (I.TCoArrR x0 x1 x2) ac = case scopedIterTy d ts x0 ac of
    Refl -> case scopedIterTy d ts x1 ac of
        Refl -> case scopedIterTy (Succ d) ts x2 ac of
            Refl -> case iterDistTCoArrR d ts (I.forgetTy x0) (I.forgetTy x1) (I.forgetTy x2) of
                Refl -> Refl
scopedIterTy d ts (I.TCon x0) _ = case iterDistTCon d ts x0 of
    Refl -> Refl
scopedIterTy d ts (I.TFam x0 x1) ac = case scopedIterTys d ts x1 ac of
    Refl -> case iterDistTFam d ts x0 (I.forgetTys x1) of
        Refl -> Refl
scopedIterTy d ts (I.TPrim x0) _ = case iterDistTPrim d ts x0 of
    Refl -> Refl
scopedIterTy d ts (I.TApp x0 x1) ac = case scopedIterTy d ts x0 ac of
    Refl -> case scopedIterTy d ts x1 ac of
        Refl -> case iterDistTApp d ts (I.forgetTy x0) (I.forgetTy x1) of
            Refl -> Refl
scopedIterTy d ts (I.TCast x0 x1) ac = case scopedIterTy d ts x0 ac of
    Refl -> case scopedIterRCo d ts x1 ac of
        Refl -> case iterDistTCast d ts (I.forgetTy x0) (I.forgetRCo x1) of
            Refl -> Refl
scopedIterTy d ts (I.TCo x0) ac = case scopedIterCo d ts x0 ac of
    Refl -> case iterDistTCo d ts (I.forgetCo x0) of
        Refl -> Refl
scopedIterTy d ts (I.TPro x0 x1 x2 x3) ac = case scopedIterTys d ts x2 ac of
    Refl -> case scopedIterTys d ts x3 ac of
        Refl -> case iterDistTPro d ts x0 x1 (I.forgetTys x2) (I.forgetTys x3) of
            Refl -> Refl
scopedIterTy d ts (I.TTm x0) ac = case scopedIterE d ts x0 ac of
    Refl -> case iterDistTTm d ts (I.forgetE x0) of
        Refl -> Refl

scopedIterTys :: foreach (d :: Nat) (ts :: List Arg) (t :: List (I.Ty (I.Bounds (addNat d (lenArgs ts)) (addNat d (lenArgs ts))))) -> AllCanonArgs ts -> substParamsListD d (idVarsPrefix d ts) (I.forgetTys t) :~: iterSubstTys d ts (I.forgetTys t)
scopedIterTys d ts [] _ = case iterDistNilTys d ts of
    Refl -> Refl
scopedIterTys d ts (x : xs) ac = case scopedIterTy d ts x ac of
    Refl -> case scopedIterTys d ts xs ac of
        Refl -> case iterDistConsTys d ts (I.forgetTy x) (I.forgetTys xs) of
            Refl -> Refl

scopedIterCo :: foreach (d :: Nat) (ts :: List Arg) (t :: I.Co (I.Bounds (addNat d (lenArgs ts)) (addNat d (lenArgs ts)))) -> AllCanonArgs ts -> substParamsCoD d (idVarsPrefix d ts) (I.forgetCo t) :~: iterSubstCo d ts (I.forgetCo t)
scopedIterCo d ts (I.CoVar i) _ = substParamsEqIterCoVar d ts (finToNat i) (I.finiteBound i)
scopedIterCo d ts (I.CoRefl x0) ac = case scopedIterTy d ts x0 ac of
    Refl -> case iterDistCoRefl d ts (I.forgetTy x0) of
        Refl -> Refl
scopedIterCo d ts (I.CoSym x0) ac = case scopedIterCo d ts x0 ac of
    Refl -> case iterDistCoSym d ts (I.forgetCo x0) of
        Refl -> Refl
scopedIterCo d ts (I.CoTrans x0 x1) ac = case scopedIterCo d ts x0 ac of
    Refl -> case scopedIterCo d ts x1 ac of
        Refl -> case iterDistCoTrans d ts (I.forgetCo x0) (I.forgetCo x1) of
            Refl -> Refl
scopedIterCo d ts (I.CoCon x0 x1) ac = case scopedIterCos d ts x1 ac of
    Refl -> case iterDistCoCon d ts x0 (I.forgetCos x1) of
        Refl -> Refl
scopedIterCo d ts (I.CoFamily x0 x1 x2 x3) ac = case scopedIterTys d ts x2 ac of
    Refl -> case scopedIterTys d ts x3 ac of
        Refl -> case iterDistCoFamily d ts x0 x1 (I.forgetTys x2) (I.forgetTys x3) of
            Refl -> Refl
scopedIterCo d ts (I.CoFamilyCong x0 x1) ac = case scopedIterCos d ts x1 ac of
    Refl -> case iterDistCoFamilyCong d ts x0 (I.forgetCos x1) of
        Refl -> Refl
scopedIterCo d ts (I.CoApp x0 x1) ac = case scopedIterCo d ts x0 ac of
    Refl -> case scopedIterCo d ts x1 ac of
        Refl -> case iterDistCoApp d ts (I.forgetCo x0) (I.forgetCo x1) of
            Refl -> Refl
scopedIterCo d ts (I.CoAppL x0) ac = case scopedIterCo d ts x0 ac of
    Refl -> case iterDistCoAppL d ts (I.forgetCo x0) of
        Refl -> Refl
scopedIterCo d ts (I.CoAppR x0) ac = case scopedIterCo d ts x0 ac of
    Refl -> case iterDistCoAppR d ts (I.forgetCo x0) of
        Refl -> Refl
scopedIterCo d ts (I.CoPro x0 x1 x2 x3) ac = case scopedIterTys d ts x2 ac of
    Refl -> case scopedIterCos d ts x3 ac of
        Refl -> case iterDistCoPro d ts x0 x1 (I.forgetTys x2) (I.forgetCos x3) of
            Refl -> Refl
scopedIterCo d ts (I.CoStep x0 x1) ac = case scopedIterE d ts x0 ac of
    Refl -> case scopedIterE d ts x1 ac of
        Refl -> case iterDistCoStep d ts (I.forgetE x0) (I.forgetE x1) of
            Refl -> Refl
scopedIterCo d ts (I.CoNth x0 x1) ac = case scopedIterCo d ts x1 ac of
    Refl -> case iterDistCoNth d ts x0 (I.forgetCo x1) of
        Refl -> Refl
scopedIterCo d ts (I.CoField x0 x1 x2 x3 x4 x5) ac = case scopedIterTys d ts x2 ac of
    Refl -> case scopedIterRArgs d ts x3 ac of
        Refl -> case scopedIterEs d ts x4 ac of
            Refl -> case scopedIterCo d ts x5 ac of
                Refl -> case iterDistCoField d ts x0 x1 (I.forgetTys x2) (I.forgetRArgs x3) (I.forgetEs x4) (I.forgetCo x5) of
                    Refl -> Refl
scopedIterCo d ts (I.CoCall x0 x1) ac = case scopedIterE d ts x0 ac of
    Refl -> case scopedIterCos d ts x1 ac of
        Refl -> case iterDistCoCall d ts (I.forgetE x0) (I.forgetCos x1) of
            Refl -> Refl
scopedIterCo d ts (I.CoCase x0 x1 x2) ac = case scopedIterCo d ts x0 ac of
    Refl -> case scopedIterCo d ts x1 ac of
        Refl -> case scopedIterCos d ts x2 ac of
            Refl -> case iterDistCoCase d ts (I.forgetCo x0) (I.forgetCo x1) (I.forgetCos x2) of
                Refl -> Refl
scopedIterCo d ts (I.CoCaseR x0 x1 x2 x3 x4 x5) ac = case scopedIterCo d ts x0 ac of
    Refl -> case scopedIterCo d ts x1 ac of
        Refl -> case scopedIterCo d ts x2 ac of
            Refl -> case scopedIterCo d ts x3 ac of
                Refl -> case scopedIterCo d ts x4 ac of
                    Refl -> case scopedIterCos d ts x5 ac of
                        Refl -> case iterDistCoCaseR d ts (I.forgetCo x0) (I.forgetCo x1) (I.forgetCo x2) (I.forgetCo x3) (I.forgetCo x4) (I.forgetCos x5) of
                            Refl -> Refl
scopedIterCo d ts (I.CoFieldR x0 x1 x2 x3 x4 x5) ac = case scopedIterTys d ts x2 ac of
    Refl -> case scopedIterRArgs d ts x3 ac of
        Refl -> case scopedIterEs d ts x4 ac of
            Refl -> case scopedIterRCo d ts x5 ac of
                Refl -> case iterDistCoFieldR d ts x0 x1 (I.forgetTys x2) (I.forgetRArgs x3) (I.forgetEs x4) (I.forgetRCo x5) of
                    Refl -> Refl
scopedIterCo d ts (I.CoCoArrL x0) ac = case scopedIterRCo d ts x0 ac of
    Refl -> case iterDistCoCoArrL d ts (I.forgetRCo x0) of
        Refl -> Refl
scopedIterCo d ts (I.CoCoArrR x0) ac = case scopedIterRCo d ts x0 ac of
    Refl -> case iterDistCoCoArrR d ts (I.forgetRCo x0) of
        Refl -> Refl
scopedIterCo d ts (I.CoAllDom x0) ac = case scopedIterRCo d ts x0 ac of
    Refl -> case iterDistCoAllDom d ts (I.forgetRCo x0) of
        Refl -> Refl
scopedIterCo d ts (I.CoArr x0 x1 x2) ac = case scopedIterTy d ts x0 ac of
    Refl -> case scopedIterCo d ts x1 ac of
        Refl -> case scopedIterCo d ts x2 ac of
            Refl -> case iterDistCoArr d ts (I.forgetTy x0) (I.forgetCo x1) (I.forgetCo x2) of
                Refl -> Refl
scopedIterCo d ts (I.CoAllIndexDom x0 x1 x2 x3) ac = case scopedIterTy d ts x0 ac of
    Refl -> case scopedIterTy d ts x1 ac of
        Refl -> case scopedIterCo d ts x2 ac of
            Refl -> case scopedIterTy d ts x3 ac of
                Refl -> case iterDistCoAllIndexDom d ts (I.forgetTy x0) (I.forgetTy x1) (I.forgetCo x2) (I.forgetTy x3) of
                    Refl -> Refl
scopedIterCo d ts (I.CoAllFunFlag x0 x1 x2 x3 x4) ac = case scopedIterTy d ts x0 ac of
    Refl -> case scopedIterCo d ts x1 ac of
        Refl -> case scopedIterK d ts x2 ac of
            Refl -> case scopedIterK (Succ d) ts x3 ac of
                Refl -> case scopedIterTy d ts x4 ac of
                    Refl -> case iterDistCoAllFunFlag d ts (I.forgetTy x0) (I.forgetCo x1) (I.forgetK x2) (I.forgetK x3) (I.forgetTy x4) of
                        Refl -> Refl
scopedIterCo d ts (I.CoAllFunBody x0 x1 x2 x3 x4) ac = case scopedIterTy d ts x0 ac of
    Refl -> case scopedIterCo d ts x1 ac of
        Refl -> case scopedIterK d ts x2 ac of
            Refl -> case scopedIterK (Succ d) ts x3 ac of
                Refl -> case scopedIterTy (Succ d) ts x4 ac of
                    Refl -> case iterDistCoAllFunBody d ts (I.forgetTy x0) (I.forgetCo x1) (I.forgetK x2) (I.forgetK x3) (I.forgetTy x4) of
                        Refl -> Refl
scopedIterCo d ts (I.CoAll x0 x1 x2) ac = case scopedIterTy d ts x0 ac of
    Refl -> case scopedIterK d ts x1 ac of
        Refl -> case scopedIterCo (Succ d) ts x2 ac of
            Refl -> case iterDistCoAll d ts (I.forgetTy x0) (I.forgetK x1) (I.forgetCo x2) of
                Refl -> Refl
scopedIterCo d ts (I.CoExists x0 x1) ac = case scopedIterCo d ts x1 ac of
    Refl -> case iterDistCoExists d ts x0 (I.forgetCo x1) of
        Refl -> Refl
scopedIterCo d ts (I.CoPi x0 x1 x2 x3) ac = case scopedIterTy d ts x2 ac of
    Refl -> case scopedIterCo (Succ d) ts x3 ac of
        Refl -> case iterDistCoPi d ts x0 x1 (I.forgetTy x2) (I.forgetCo x3) of
            Refl -> Refl
scopedIterCo d ts (I.CoPiD x0 x1 x2 x3) ac = case scopedIterCo d ts x2 ac of
    Refl -> case scopedIterCo (Succ d) ts x3 ac of
        Refl -> case iterDistCoPiD d ts x0 x1 (I.forgetCo x2) (I.forgetCo x3) of
            Refl -> Refl
scopedIterCo d ts (I.CoPiDom x0) ac = case scopedIterCo d ts x0 ac of
    Refl -> case iterDistCoPiDom d ts (I.forgetCo x0) of
        Refl -> Refl
scopedIterCo d ts (I.CoDom x0) ac = case scopedIterCo d ts x0 ac of
    Refl -> case iterDistCoDom d ts (I.forgetCo x0) of
        Refl -> Refl
scopedIterCo d ts (I.CoCod x0) ac = case scopedIterCo d ts x0 ac of
    Refl -> case iterDistCoCod d ts (I.forgetCo x0) of
        Refl -> Refl
scopedIterCo d ts (I.CoInst x0 x1) ac = case scopedIterCo d ts x0 ac of
    Refl -> case scopedIterCo d ts x1 ac of
        Refl -> case iterDistCoInst d ts (I.forgetCo x0) (I.forgetCo x1) of
            Refl -> Refl
scopedIterCo d ts (I.CoInstR x0 x1) ac = case scopedIterCo d ts x0 ac of
    Refl -> case scopedIterCo d ts x1 ac of
        Refl -> case iterDistCoInstR d ts (I.forgetCo x0) (I.forgetCo x1) of
            Refl -> Refl
scopedIterCo d ts (I.CoCoInst x0 x1 x2) ac = case scopedIterCo d ts x0 ac of
    Refl -> case scopedIterCo d ts x1 ac of
        Refl -> case scopedIterCo d ts x2 ac of
            Refl -> case iterDistCoCoInst d ts (I.forgetCo x0) (I.forgetCo x1) (I.forgetCo x2) of
                Refl -> Refl
scopedIterCo d ts (I.CoGRefl x0 x1) ac = case scopedIterTy d ts x0 ac of
    Refl -> case scopedIterCo d ts x1 ac of
        Refl -> case iterDistCoGRefl d ts (I.forgetTy x0) (I.forgetCo x1) of
            Refl -> Refl
scopedIterCo d ts (I.CoGReflFun x0 x1) ac = case scopedIterTy d ts x0 ac of
    Refl -> case scopedIterRCo d ts x1 ac of
        Refl -> case iterDistCoGReflFun d ts (I.forgetTy x0) (I.forgetRCo x1) of
            Refl -> Refl

scopedIterCos :: foreach (d :: Nat) (ts :: List Arg) (t :: List (I.Co (I.Bounds (addNat d (lenArgs ts)) (addNat d (lenArgs ts))))) -> AllCanonArgs ts -> substParamsCosD d (idVarsPrefix d ts) (I.forgetCos t) :~: iterSubstCos d ts (I.forgetCos t)
scopedIterCos d ts [] _ = case iterDistNilCos d ts of
    Refl -> Refl
scopedIterCos d ts (x : xs) ac = case scopedIterCo d ts x ac of
    Refl -> case scopedIterCos d ts xs ac of
        Refl -> case iterDistConsCos d ts (I.forgetCo x) (I.forgetCos xs) of
            Refl -> Refl

scopedIterRCo :: foreach (d :: Nat) (ts :: List Arg) (t :: I.RCo (I.Bounds (addNat d (lenArgs ts)) (addNat d (lenArgs ts)))) -> AllCanonArgs ts -> substParamsRCoD d (idVarsPrefix d ts) (I.forgetRCo t) :~: iterSubstRCo d ts (I.forgetRCo t)
scopedIterRCo d ts (I.RCoVar i) _ = substParamsEqIterRCoVar d ts (finToNat i) (I.finiteBound i)
scopedIterRCo d ts (I.RCoRefl x0) ac = case scopedIterTy d ts x0 ac of
    Refl -> case iterDistRCoRefl d ts (I.forgetTy x0) of
        Refl -> Refl
scopedIterRCo d ts (I.RCoReplay x0 x1 x2 x3) ac = case scopedIterTy d ts x0 ac of
    Refl -> case scopedIterTy d ts x1 ac of
        Refl -> case scopedIterE d ts x2 ac of
            Refl -> case scopedIterE d ts x3 ac of
                Refl -> case iterDistRCoReplay d ts (I.forgetTy x0) (I.forgetTy x1) (I.forgetE x2) (I.forgetE x3) of
                    Refl -> Refl
scopedIterRCo d ts (I.RCoPackPush x0 x1 x2 x3) ac = case scopedIterTy d ts x0 ac of
    Refl -> case scopedIterTy d ts x1 ac of
        Refl -> case scopedIterE d ts x2 ac of
            Refl -> case scopedIterRCo d ts x3 ac of
                Refl -> case iterDistRCoPackPush d ts (I.forgetTy x0) (I.forgetTy x1) (I.forgetE x2) (I.forgetRCo x3) of
                    Refl -> Refl
scopedIterRCo d ts (I.RCoSym x0) ac = case scopedIterRCo d ts x0 ac of
    Refl -> case iterDistRCoSym d ts (I.forgetRCo x0) of
        Refl -> Refl
scopedIterRCo d ts (I.RCoTrans x0 x1) ac = case scopedIterRCo d ts x0 ac of
    Refl -> case scopedIterRCo d ts x1 ac of
        Refl -> case iterDistRCoTrans d ts (I.forgetRCo x0) (I.forgetRCo x1) of
            Refl -> Refl
scopedIterRCo d ts (I.RCoSub x0) ac = case scopedIterCo d ts x0 ac of
    Refl -> case iterDistRCoSub d ts (I.forgetCo x0) of
        Refl -> Refl
scopedIterRCo d ts (I.RCoNew x0 x1) ac = case scopedIterTys d ts x1 ac of
    Refl -> case iterDistRCoNew d ts x0 (I.forgetTys x1) of
        Refl -> Refl
scopedIterRCo d ts (I.RCoArr x0 x1 x2) ac = case scopedIterTy d ts x0 ac of
    Refl -> case scopedIterRCo d ts x1 ac of
        Refl -> case scopedIterRCo d ts x2 ac of
            Refl -> case iterDistRCoArr d ts (I.forgetTy x0) (I.forgetRCo x1) (I.forgetRCo x2) of
                Refl -> Refl
scopedIterRCo d ts (I.RCoAll x0 x1 x2) ac = case scopedIterTy d ts x0 ac of
    Refl -> case scopedIterK d ts x1 ac of
        Refl -> case scopedIterRCo (Succ d) ts x2 ac of
            Refl -> case iterDistRCoAll d ts (I.forgetTy x0) (I.forgetK x1) (I.forgetRCo x2) of
                Refl -> Refl
scopedIterRCo d ts (I.RCoExists x0 x1) ac = case scopedIterRCo d ts x1 ac of
    Refl -> case iterDistRCoExists d ts x0 (I.forgetRCo x1) of
        Refl -> Refl
scopedIterRCo d ts (I.RCoPi x0 x1 x2 x3) ac = case scopedIterTy d ts x2 ac of
    Refl -> case scopedIterRCo (Succ d) ts x3 ac of
        Refl -> case iterDistRCoPi d ts x0 x1 (I.forgetTy x2) (I.forgetRCo x3) of
            Refl -> Refl
scopedIterRCo d ts (I.RCoPiD x0 x1 x2 x3) ac = case scopedIterCo d ts x2 ac of
    Refl -> case scopedIterRCo (Succ d) ts x3 ac of
        Refl -> case iterDistRCoPiD d ts x0 x1 (I.forgetCo x2) (I.forgetRCo x3) of
            Refl -> Refl
scopedIterRCo d ts (I.RCoCon x0 x1) ac = case scopedIterRArgs d ts x1 ac of
    Refl -> case iterDistRCoCon d ts x0 (I.forgetRArgs x1) of
        Refl -> Refl
scopedIterRCo d ts (I.RCoApp x0 x1) ac = case scopedIterRCo d ts x0 ac of
    Refl -> case scopedIterCo d ts x1 ac of
        Refl -> case iterDistRCoApp d ts (I.forgetRCo x0) (I.forgetCo x1) of
            Refl -> Refl
scopedIterRCo d ts (I.RCoDom x0) ac = case scopedIterRCo d ts x0 ac of
    Refl -> case iterDistRCoDom d ts (I.forgetRCo x0) of
        Refl -> Refl
scopedIterRCo d ts (I.RCoCod x0) ac = case scopedIterRCo d ts x0 ac of
    Refl -> case iterDistRCoCod d ts (I.forgetRCo x0) of
        Refl -> Refl
scopedIterRCo d ts (I.RCoInst x0 x1) ac = case scopedIterRCo d ts x0 ac of
    Refl -> case scopedIterTy d ts x1 ac of
        Refl -> case iterDistRCoInst d ts (I.forgetRCo x0) (I.forgetTy x1) of
            Refl -> Refl
scopedIterRCo d ts (I.RCoInstK x0 x1) ac = case scopedIterRCo d ts x0 ac of
    Refl -> case scopedIterTy d ts x1 ac of
        Refl -> case iterDistRCoInstK d ts (I.forgetRCo x0) (I.forgetTy x1) of
            Refl -> Refl
scopedIterRCo d ts (I.RCoInstArr x0 x1) ac = case scopedIterRCo d ts x0 ac of
    Refl -> case scopedIterTy d ts x1 ac of
        Refl -> case iterDistRCoInstArr d ts (I.forgetRCo x0) (I.forgetTy x1) of
            Refl -> Refl
scopedIterRCo d ts (I.RCoFunDom x0) ac = case scopedIterRCo d ts x0 ac of
    Refl -> case iterDistRCoFunDom d ts (I.forgetRCo x0) of
        Refl -> Refl
scopedIterRCo d ts (I.RCoFunInst x0 x1) ac = case scopedIterRCo d ts x0 ac of
    Refl -> case scopedIterE d ts x1 ac of
        Refl -> case iterDistRCoFunInst d ts (I.forgetRCo x0) (I.forgetE x1) of
            Refl -> Refl
scopedIterRCo d ts (I.RCoPiDom x0) ac = case scopedIterRCo d ts x0 ac of
    Refl -> case iterDistRCoPiDom d ts (I.forgetRCo x0) of
        Refl -> Refl
scopedIterRCo d ts (I.RCoInstR x0 x1) ac = case scopedIterRCo d ts x0 ac of
    Refl -> case scopedIterE d ts x1 ac of
        Refl -> case iterDistRCoInstR d ts (I.forgetRCo x0) (I.forgetE x1) of
            Refl -> Refl
scopedIterRCo d ts (I.RCoCoInst x0 x1) ac = case scopedIterRCo d ts x0 ac of
    Refl -> case scopedIterCo d ts x1 ac of
        Refl -> case iterDistRCoCoInst d ts (I.forgetRCo x0) (I.forgetCo x1) of
            Refl -> Refl
scopedIterRCo d ts (I.RCoRCoArrL x0) ac = case scopedIterRCo d ts x0 ac of
    Refl -> case iterDistRCoRCoArrL d ts (I.forgetRCo x0) of
        Refl -> Refl
scopedIterRCo d ts (I.RCoRCoArrR x0) ac = case scopedIterRCo d ts x0 ac of
    Refl -> case iterDistRCoRCoArrR d ts (I.forgetRCo x0) of
        Refl -> Refl
scopedIterRCo d ts (I.RCoRCoInst x0 x1) ac = case scopedIterRCo d ts x0 ac of
    Refl -> case scopedIterRCo d ts x1 ac of
        Refl -> case iterDistRCoRCoInst d ts (I.forgetRCo x0) (I.forgetRCo x1) of
            Refl -> Refl
scopedIterRCo d ts (I.RCoField x0 x1 x2 x3 x4 x5) ac = case scopedIterTys d ts x2 ac of
    Refl -> case scopedIterRArgs d ts x3 ac of
        Refl -> case scopedIterEs d ts x4 ac of
            Refl -> case scopedIterRCo d ts x5 ac of
                Refl -> case iterDistRCoField d ts x0 x1 (I.forgetTys x2) (I.forgetRArgs x3) (I.forgetEs x4) (I.forgetRCo x5) of
                    Refl -> Refl

scopedIterRArg :: foreach (d :: Nat) (ts :: List Arg) (t :: I.RArg (I.Bounds (addNat d (lenArgs ts)) (addNat d (lenArgs ts)))) -> AllCanonArgs ts -> substParamsRArgD d (idVarsPrefix d ts) (I.forgetRArg t) :~: iterSubstRArg d ts (I.forgetRArg t)
scopedIterRArg d ts (I.RANom x0) ac = case scopedIterCo d ts x0 ac of
    Refl -> case iterDistRANom d ts (I.forgetCo x0) of
        Refl -> Refl
scopedIterRArg d ts (I.RARep x0) ac = case scopedIterRCo d ts x0 ac of
    Refl -> case iterDistRARep d ts (I.forgetRCo x0) of
        Refl -> Refl
scopedIterRArg d ts (I.RAPhant x0 x1) ac = case scopedIterTy d ts x0 ac of
    Refl -> case scopedIterTy d ts x1 ac of
        Refl -> case iterDistRAPhant d ts (I.forgetTy x0) (I.forgetTy x1) of
            Refl -> Refl

scopedIterRArgs :: foreach (d :: Nat) (ts :: List Arg) (t :: List (I.RArg (I.Bounds (addNat d (lenArgs ts)) (addNat d (lenArgs ts))))) -> AllCanonArgs ts -> substParamsRArgsD d (idVarsPrefix d ts) (I.forgetRArgs t) :~: iterSubstRArgs d ts (I.forgetRArgs t)
scopedIterRArgs d ts [] _ = case iterDistNilRArgs d ts of
    Refl -> Refl
scopedIterRArgs d ts (x : xs) ac = case scopedIterRArg d ts x ac of
    Refl -> case scopedIterRArgs d ts xs ac of
        Refl -> case iterDistConsRArgs d ts (I.forgetRArg x) (I.forgetRArgs xs) of
            Refl -> Refl

scopedIterE :: foreach (d :: Nat) (ts :: List Arg) (t :: I.Expr (I.Bounds (addNat d (lenArgs ts)) (addNat d (lenArgs ts)))) -> AllCanonArgs ts -> substParamsED d (idVarsPrefix d ts) (I.forgetE t) :~: iterSubstE d ts (I.forgetE t)
scopedIterE d ts (I.EVar i) _ = substParamsEqIterEVar d ts (finToNat i) (I.finiteBound i)
scopedIterE d ts (I.EMatch x0) _ = case iterDistEMatch d ts x0 of
    Refl -> Refl
scopedIterE d ts (I.ELam x0 x1) ac = case scopedIterTy d ts x0 ac of
    Refl -> case scopedIterE (Succ d) ts x1 ac of
        Refl -> case iterDistELam d ts (I.forgetTy x0) (I.forgetE x1) of
            Refl -> Refl
scopedIterE d ts (I.ELamR x0 x1 x2) ac = case scopedIterTy d ts x1 ac of
    Refl -> case scopedIterE (Succ d) ts x2 ac of
        Refl -> case iterDistELamR d ts x0 (I.forgetTy x1) (I.forgetE x2) of
            Refl -> Refl
scopedIterE d ts (I.EApp x0 x1) ac = case scopedIterE d ts x0 ac of
    Refl -> case scopedIterE d ts x1 ac of
        Refl -> case iterDistEApp d ts (I.forgetE x0) (I.forgetE x1) of
            Refl -> Refl
scopedIterE d ts (I.ETLam x0 x1) ac = case scopedIterK d ts x0 ac of
    Refl -> case scopedIterE (Succ d) ts x1 ac of
        Refl -> case iterDistETLam d ts (I.forgetK x0) (I.forgetE x1) of
            Refl -> Refl
scopedIterE d ts (I.ETApp x0 x1) ac = case scopedIterE d ts x0 ac of
    Refl -> case scopedIterTy d ts x1 ac of
        Refl -> case iterDistETApp d ts (I.forgetE x0) (I.forgetTy x1) of
            Refl -> Refl
scopedIterE d ts (I.ECoLam x0 x1 x2) ac = case scopedIterTy d ts x0 ac of
    Refl -> case scopedIterTy d ts x1 ac of
        Refl -> case scopedIterE (Succ d) ts x2 ac of
            Refl -> case iterDistECoLam d ts (I.forgetTy x0) (I.forgetTy x1) (I.forgetE x2) of
                Refl -> Refl
scopedIterE d ts (I.ECoLamR x0 x1 x2) ac = case scopedIterTy d ts x0 ac of
    Refl -> case scopedIterTy d ts x1 ac of
        Refl -> case scopedIterE (Succ d) ts x2 ac of
            Refl -> case iterDistECoLamR d ts (I.forgetTy x0) (I.forgetTy x1) (I.forgetE x2) of
                Refl -> Refl
scopedIterE d ts (I.EPack x0 x1 x2) ac = case scopedIterTy d ts x0 ac of
    Refl -> case scopedIterTy d ts x1 ac of
        Refl -> case scopedIterE d ts x2 ac of
            Refl -> case iterDistEPack d ts (I.forgetTy x0) (I.forgetTy x1) (I.forgetE x2) of
                Refl -> Refl
scopedIterE d ts (I.EUnpack x0 x1 x2 x3) ac = case scopedIterTy d ts x0 ac of
    Refl -> case scopedIterE d ts x1 ac of
        Refl -> case scopedIterTy d ts x2 ac of
            Refl -> case scopedIterE (Succ (Succ d)) ts x3 ac of
                Refl -> case iterDistEUnpack d ts (I.forgetTy x0) (I.forgetE x1) (I.forgetTy x2) (I.forgetE x3) of
                    Refl -> Refl
scopedIterE d ts (I.EObservedCase x0 x1 x2 x3 x4) ac = case scopedIterTy d ts x0 ac of
    Refl -> case scopedIterE d ts x1 ac of
        Refl -> case scopedIterE d ts x2 ac of
            Refl -> case scopedIterTy d ts x3 ac of
                Refl -> case scopedIterEs (Succ (Succ d)) ts x4 ac of
                    Refl -> case iterDistEObservedCase d ts (I.forgetTy x0) (I.forgetE x1) (I.forgetE x2) (I.forgetTy x3) (I.forgetEs x4) of
                        Refl -> Refl
scopedIterE d ts (I.EObservedField x0 x1 x2) ac = case scopedIterTy d ts x0 ac of
    Refl -> case scopedIterE d ts x1 ac of
        Refl -> case scopedIterE d ts x2 ac of
            Refl -> case iterDistEObservedField d ts (I.forgetTy x0) (I.forgetE x1) (I.forgetE x2) of
                Refl -> Refl
scopedIterE d ts (I.EPrivateField x0 x1 x2) ac = case scopedIterTy d ts x0 ac of
    Refl -> case scopedIterE d ts x1 ac of
        Refl -> case scopedIterE d ts x2 ac of
            Refl -> case iterDistEPrivateField d ts (I.forgetTy x0) (I.forgetE x1) (I.forgetE x2) of
                Refl -> Refl
scopedIterE d ts (I.EUnpackNested x0 x1 x2 x3) ac = case scopedIterTy d ts x0 ac of
    Refl -> case scopedIterE d ts x1 ac of
        Refl -> case scopedIterTy d ts x2 ac of
            Refl -> case scopedIterEs (Succ (Succ d)) ts x3 ac of
                Refl -> case iterDistEUnpackNested d ts (I.forgetTy x0) (I.forgetE x1) (I.forgetTy x2) (I.forgetEs x3) of
                    Refl -> Refl
scopedIterE d ts (I.EUnpackCase x0 x1 x2 x3) ac = case scopedIterTy d ts x0 ac of
    Refl -> case scopedIterE d ts x1 ac of
        Refl -> case scopedIterTy d ts x2 ac of
            Refl -> case scopedIterEs (Succ d) ts x3 ac of
                Refl -> case iterDistEUnpackCase d ts (I.forgetTy x0) (I.forgetE x1) (I.forgetTy x2) (I.forgetEs x3) of
                    Refl -> Refl
scopedIterE d ts (I.EUnpackPack x0 x1 x2 x3) ac = case scopedIterTy d ts x0 ac of
    Refl -> case scopedIterTy d ts x1 ac of
        Refl -> case scopedIterE d ts x2 ac of
            Refl -> case scopedIterE (Succ (Succ d)) ts x3 ac of
                Refl -> case iterDistEUnpackPack d ts (I.forgetTy x0) (I.forgetTy x1) (I.forgetE x2) (I.forgetE x3) of
                    Refl -> Refl
scopedIterE d ts (I.ECoApp x0 x1) ac = case scopedIterE d ts x0 ac of
    Refl -> case scopedIterCo d ts x1 ac of
        Refl -> case iterDistECoApp d ts (I.forgetE x0) (I.forgetCo x1) of
            Refl -> Refl
scopedIterE d ts (I.ECoAppR x0 x1) ac = case scopedIterE d ts x0 ac of
    Refl -> case scopedIterRCo d ts x1 ac of
        Refl -> case iterDistECoAppR d ts (I.forgetE x0) (I.forgetRCo x1) of
            Refl -> Refl
scopedIterE d ts (I.ECast x0 x1) ac = case scopedIterE d ts x0 ac of
    Refl -> case scopedIterCo d ts x1 ac of
        Refl -> case iterDistECast d ts (I.forgetE x0) (I.forgetCo x1) of
            Refl -> Refl
scopedIterE d ts (I.ECastR x0 x1) ac = case scopedIterE d ts x0 ac of
    Refl -> case scopedIterRCo d ts x1 ac of
        Refl -> case iterDistECastR d ts (I.forgetE x0) (I.forgetRCo x1) of
            Refl -> Refl
scopedIterE d ts (I.ECon x0 x1 x2 x3 x4 x5 x6) ac = case scopedIterTys d ts x2 ac of
    Refl -> case scopedIterTys d ts x4 ac of
        Refl -> case scopedIterRArgs d ts x5 ac of
            Refl -> case scopedIterEs d ts x6 ac of
                Refl -> case iterDistECon d ts x0 x1 (I.forgetTys x2) x3 (I.forgetTys x4) (I.forgetRArgs x5) (I.forgetEs x6) of
                    Refl -> Refl
scopedIterE d ts (I.ECaseLit x0 x1 x2 x3 x4) ac = case scopedIterE d ts x0 ac of
    Refl -> case scopedIterTy d ts x1 ac of
        Refl -> case scopedIterEs (Succ d) ts x3 ac of
            Refl -> case scopedIterE (Succ d) ts x4 ac of
                Refl -> case iterDistECaseLit d ts (I.forgetE x0) (I.forgetTy x1) x2 (I.forgetEs x3) (I.forgetE x4) of
                    Refl -> Refl
scopedIterE d ts (I.ECase x0 x1 x2) ac = case scopedIterE d ts x0 ac of
    Refl -> case scopedIterTy d ts x1 ac of
        Refl -> case scopedIterEs d ts x2 ac of
            Refl -> case iterDistECase d ts (I.forgetE x0) (I.forgetTy x1) (I.forgetEs x2) of
                Refl -> Refl
scopedIterE d ts (I.ECaseMatch x0 x1 x2 x3) ac = case scopedIterE d ts x0 ac of
    Refl -> case scopedIterTy d ts x1 ac of
        Refl -> case scopedIterE d ts x2 ac of
            Refl -> case scopedIterE d ts x3 ac of
                Refl -> case iterDistECaseMatch d ts (I.forgetE x0) (I.forgetTy x1) (I.forgetE x2) (I.forgetE x3) of
                    Refl -> Refl
scopedIterE d ts (I.ECaseR x0 x1 x2 x3 x4) ac = case scopedIterTy d ts x0 ac of
    Refl -> case scopedIterE d ts x1 ac of
        Refl -> case scopedIterCo d ts x2 ac of
            Refl -> case scopedIterTy d ts x3 ac of
                Refl -> case scopedIterEs d ts x4 ac of
                    Refl -> case iterDistECaseR d ts (I.forgetTy x0) (I.forgetE x1) (I.forgetCo x2) (I.forgetTy x3) (I.forgetEs x4) of
                        Refl -> Refl
scopedIterE d ts (I.ELet x0 x1 x2) ac = case scopedIterTy d ts x0 ac of
    Refl -> case scopedIterE d ts x1 ac of
        Refl -> case scopedIterE (Succ d) ts x2 ac of
            Refl -> case iterDistELet d ts (I.forgetTy x0) (I.forgetE x1) (I.forgetE x2) of
                Refl -> Refl
scopedIterE d ts (I.EFix x0 x1) ac = case scopedIterTy d ts x0 ac of
    Refl -> case scopedIterE (Succ d) ts x1 ac of
        Refl -> case iterDistEFix d ts (I.forgetTy x0) (I.forgetE x1) of
            Refl -> Refl
scopedIterE d ts (I.ELit x0) _ = case iterDistELit d ts x0 of
    Refl -> Refl
scopedIterE d ts (I.ETy x0) ac = case scopedIterTy d ts x0 ac of
    Refl -> case iterDistETy d ts (I.forgetTy x0) of
        Refl -> Refl
scopedIterE d ts (I.EAbsurd x0 x1) ac = case scopedIterTy d ts x0 ac of
    Refl -> case scopedIterCo d ts x1 ac of
        Refl -> case iterDistEAbsurd d ts (I.forgetTy x0) (I.forgetCo x1) of
            Refl -> Refl

scopedIterEs :: foreach (d :: Nat) (ts :: List Arg) (t :: List (I.Expr (I.Bounds (addNat d (lenArgs ts)) (addNat d (lenArgs ts))))) -> AllCanonArgs ts -> substParamsEsD d (idVarsPrefix d ts) (I.forgetEs t) :~: iterSubstEs d ts (I.forgetEs t)
scopedIterEs d ts [] _ = case iterDistNilEs d ts of
    Refl -> Refl
scopedIterEs d ts (x : xs) ac = case scopedIterE d ts x ac of
    Refl -> case scopedIterEs d ts xs ac of
        Refl -> case iterDistConsEs d ts (I.forgetE x) (I.forgetEs xs) of
            Refl -> Refl

-- | Top-level equivalence of 'substParamsKindD' and 'iterSubstKind' on scoped kinds.
substParamsEqIterKind :: foreach (ts :: List Arg) (k :: Kind) -> AllCanonArgs ts -> I.ImageK (I.Bounds (lenArgs ts) (lenArgs ts)) k -> substParamsKindD Zero ts k :~: iterSubstKind Zero ts k
substParamsEqIterKind ts k ac sc = substParamsEqIterK Zero ts k ac sc

-- | Top-level equivalence of 'substParamsD' and 'iterSubstTy' on scoped types.
substParamsEqIterTy :: foreach (ts :: List Arg) (t :: Ty) -> AllCanonArgs ts -> I.ImageTy (I.Bounds (lenArgs ts) (lenArgs ts)) t -> substParamsD Zero ts t :~: iterSubstTy Zero ts t
substParamsEqIterTy ts t ac sc = substParamsEqIterTyD Zero ts t ac sc
