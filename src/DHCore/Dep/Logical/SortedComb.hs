{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Note [Sortedness of typed syntax]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Slice 3 of 13b-4b proves that typed syntax is sorted (see Note [Generic
identity law] in "DHCore.Dep.Logical.SortedId"). The statement has one shape.
For a judgment with subject @x@ in context @g@:

> SortedL Zero (clsList g) (toDescX x)

For 'HasKind', 'HasType', 'CoHas' and 'RCoHas' the types or kinds of the
index are sorted too (see "DHCore.Dep.Logical.SortedKernelSpec").

The proof is a fold over the judgment, one case for each rule. This module has
the combinators for the cases. A rule builds its subject with one
constructor. 'sCon' needs one 'SortedArg' for each field. 'argOne', 'argMany'
and 'argUnder' make the fields from sorted components. A binder rule has a
premise in the context @en : g@. Its sortedness is for the classes
@clsOf en : clsList g@. The conclusion needs the tail only ('sTail'), because
the bound variable is not free in the conclusion. A variable rule uses
'sVarAt'. The position @j@ of the lookup has class @clsOf en@. Every other
position sees an index that differs from its cutoff.

The sort of a bound variable comes from its binder. The predicate does not
check it at the occurrence: a field under a binder is sorted from cutoff 1,
and the variable 0 is not looked at. This is enough. A substitution for the
bound variable puts a replacement of the right sort there, and the
replacement is sorted by itself (see "DHCore.Dep.Logical.SortedSubstAll").
Where the body must be sorted for the variable 0 too, the proof gets it from
the kinding premise of the binder (for example by inversion of 'KExists').
-}
module DHCore.Dep.Logical.SortedComb (
    SortedIn,
    SortedArg (..),
    SortedArgs (..),
    SortedTms (..),
    sCon (..),
    argsNil (..),
    argsCons (..),
    argOne (..),
    argMany (..),
    argUnder (..),
    tmsNil (..),
    tmsCons (..),
    sTail (..),
    sBelow (..),
    ltPlusSucc (..),
    clsShift (..),
    clsAt (..),
    clsAtLookup (..),
    sVarAt (..),
    sVar (..),
) where

import DHCore.Arith (LE (..), LTNat, leRefl, leSuccR, plusComm, plusSucc, plusZero)
import DHCore.Dep.Context (Is (..), entryAt (..))
import DHCore.Dep.Desc (Arg4 (..), Tm4 (..), VarSort (..))
import DHCore.Dep.Logical.SortedId
import DHCore.Dep.Logical.SortedIdKernel (clsList (..), clsOf (..))
import DHCore.Dep.Typing (Entry (..), LookupEntry (..), shiftEntry (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Nat.Order.Dependent (Neq (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | The statement shape: a generic term is sorted in a context.
type SortedIn :: List Entry -> Tm4 tag -> Type
type SortedIn g t = SortedL Zero (clsList g) t

-- | 'OccArg4' at each position, for one constructor field.
type SortedArg :: forall {tag}. Nat -> List Cls -> Arg4 tag -> Type
data SortedArg c cs a where
    SArgNil :: SortedArg c [] a
    SArgCons :: OccArg4 c cls a -> SortedArg (Succ c) cs a -> SortedArg c (cls : cs) a

-- | 'OccArgs4' at each position, for a list of constructor fields.
type SortedArgs :: forall {tag}. Nat -> List Cls -> List (Arg4 tag) -> Type
data SortedArgs c cs as where
    SArgsNil :: SortedArgs c [] as
    SArgsCons :: OccArgs4 c cls as -> SortedArgs (Succ c) cs as -> SortedArgs c (cls : cs) as

-- | 'OccTms4' at each position, for a list of terms.
type SortedTms :: forall {tag}. Nat -> List Cls -> List (Tm4 tag) -> Type
data SortedTms c cs ts where
    STmsNil :: SortedTms c [] ts
    STmsCons :: OccTms4 c cls ts -> SortedTms (Succ c) cs ts -> SortedTms c (cls : cs) ts

-- | A constructor is sorted if its fields are.
sCon :: forall {tag} c cs (as :: List (Arg4 tag)) tg. SortedArgs c cs as -> SortedL c cs (DCon tg as)
sCon SArgsNil = SortNil
sCon (SArgsCons o r) = SortCons (OccCon4 o) (sCon r)

-- | No fields are sorted.
argsNil :: forall {tag} cs c. foreach (cs :: List Cls) -> SortedArgs c cs ([] :: List (Arg4 tag))
argsNil [] = SArgsNil
argsNil (_ : cs) = SArgsCons OccArgsNil4 (argsNil cs)

-- | Fields are sorted one by one.
argsCons :: forall {tag} c cs (a :: Arg4 tag) as. SortedArg c cs a -> SortedArgs c cs as -> SortedArgs c cs (a : as)
argsCons SArgNil SArgsNil = SArgsNil
argsCons (SArgCons o r) (SArgsCons os rs) = SArgsCons (OccArgsCons4 o os) (argsCons r rs)

-- | A field with one term.
argOne :: forall {tag} c cs (t :: Tm4 tag). SortedL c cs t -> SortedArg c cs (AOne t)
argOne SortNil = SArgNil
argOne (SortCons o r) = SArgCons (OccOne4 o) (argOne r)

-- | A field with a list of terms.
argMany :: forall {tag} c cs (ts :: List (Tm4 tag)). SortedTms c cs ts -> SortedArg c cs (AMany ts)
argMany STmsNil = SArgNil
argMany (STmsCons o r) = SArgCons (OccMany4 o) (argMany r)

-- | A field under one binder: the sortedness starts one cutoff higher.
argUnder :: forall {tag} c cs (a :: Arg4 tag). SortedArg (Succ c) cs a -> SortedArg c cs (AUnder a)
argUnder SArgNil = SArgNil
argUnder (SArgCons o r) = SArgCons (OccUnder4 o) (argUnder r)

-- | The empty list of terms is sorted.
tmsNil :: forall {tag} c. foreach (cs :: List Cls) -> SortedTms c cs ([] :: List (Tm4 tag))
tmsNil [] = STmsNil
tmsNil (_ : cs) = STmsCons OccTmsNil4 (tmsNil cs)

-- | Terms are sorted one by one.
tmsCons :: forall {tag} c cs (t :: Tm4 tag) ts. SortedL c cs t -> SortedTms c cs ts -> SortedTms c cs (t : ts)
tmsCons SortNil STmsNil = STmsNil
tmsCons (SortCons o r) (STmsCons os rs) = STmsCons (OccTmsCons4 o os) (tmsCons r rs)

-- | A binder premise gives the sortedness of the conclusion.
sTail :: forall {tag} c cls cs (t :: Tm4 tag). SortedL c (cls : cs) t -> SortedL (Succ c) cs t
sTail (SortCons _ r) = r

-- | A variable below every cutoff is sorted.
sBelow :: forall {tag} v. foreach (cs :: List Cls) (c :: Nat) (x :: Nat) -> LTNat x c -> SortedL c cs (DVar v x :: Tm4 tag)
sBelow [] _ _ _ = SortNil
sBelow (_ : cs) c x lt = SortCons (OccNeq4 (NeqGt lt)) (sBelow cs (Succ c) x (leSuccR lt))

-- | The cutoff is below @plus c (Succ x)@.
ltPlusSucc :: foreach (c :: Nat) (x :: Nat) -> LTNat c (plus c (Succ x))
ltPlusSucc c x = case plusSucc c x of
    Refl -> LESucc (case plusComm c x of Refl -> leAddL x c)

-- | Shifting an entry keeps its class.
clsShift :: foreach (en :: Entry) -> clsOf (shiftEntry Zero en) :~: clsOf en
clsShift (EType _) = Refl
clsShift (ETerm _) = Refl
clsShift (ERet _) = Refl
clsShift (ETypeR _) = Refl
clsShift (ECoer _ _) = Refl
clsShift (ECoerR _ _) = Refl
clsShift (ESizeOrd _) = Refl
clsShift (ESizeSub _ _) = Refl

-- | The class of position @j@ of a context.
clsAt :: List Entry -> Nat -> Cls
clsAt [] _ = CTm
clsAt (en : _) Zero = clsOf en
clsAt (_ : g) (Succ j) = clsAt g j

-- | The class of a looked-up entry is the class of its position.
clsAtLookup :: forall j en. foreach (g :: List Entry) -> LookupEntry g j en -> clsAt g j :~: clsOf en
clsAtLookup (en0 : _) EHere = case clsShift en0 of Refl -> Refl
clsAtLookup (_ : g) (EThere l) = case entryAt g l of
    Is en' -> case clsAtLookup g l of
        Refl -> case clsShift en' of Refl -> Refl

-- | A variable of an accepted sort at position @j@, at any cutoff.
sVarAt :: forall {tag} v. foreach (g :: List Entry) (c :: Nat) (j :: Nat) -> Accepts (clsAt g j) v -> SortedL c (clsList g) (DVar v (plus c j) :: Tm4 tag)
sVarAt [] _ _ _ = SortNil
sVarAt (_ : g) c Zero acc = case plusZero c of
    Refl -> SortCons (OccHit4 acc) (sBelow (clsList g) (Succ c) c (LESucc (leRefl c)))
sVarAt (_ : g) c (Succ j) acc =
    SortCons (OccNeq4 (NeqLt (ltPlusSucc c j))) (case plusSucc c j of Refl -> sVarAt g (Succ c) j acc)

-- | A variable rule: the entry of the lookup accepts the sort.
sVar :: forall {tag} v en. foreach (g :: List Entry) (j :: Nat) -> LookupEntry g j en -> Accepts (clsOf en) v -> SortedIn g (DVar v j :: Tm4 tag)
sVar g j l acc = case clsAtLookup g l of
    Refl -> sVarAt g Zero j acc
