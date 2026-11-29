{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
-- A dependent case must list every constructor, also the ones that the types
-- exclude, and GHC warns about these alternatives.
{-# OPTIONS_GHC -Wno-inaccessible-code #-}

{- | The rewrite relation on types, its confluence, and the compatibility of
joinable types. The consistency of closed coercions follows from these
facts and from the completeness lemma in "DHCore.Dep.Complete".

See Note [Consistency of the second kernel].
-}
module DHCore.Dep.Consistency (
    isTyE (..),
    Red (..),
    RedArgs (..),
    RedStar (..),
    RedStarArgs (..),
    Joinable (..),
    JoinArgs (..),
    Rigid (..),
    joinRefl (..),
    joinSym (..),
    joinTrans (..),
    confluence (..),
    joinCon (..),
    joinPro (..),
    joinConArgs (..),
    joinProArgs (..),
    joinArgsNil (..),
    joinArgsCons (..),
    joinNth (..),
    reflectForm (..),
    ReflectForm (..),
    joinRigid (..),
    JoinCon (..),
    JoinPro (..),
) where

import DHCore.Dep.Sig
import DHCore.Dep.Step
import DHCore.Dep.Syntax
import Data.Kind (Type)
import Data.Nat.Dependent (Nat)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Consistency of the second kernel]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Progress needs consistency, as in Pico (Eisenberg's thesis, section 5.10):
a closed coercion relates compatible types. The proof has the structure of
the thesis, simplified for the coercions of this kernel, which have no
axioms, no kind coercions and no congruence under binders:

  * The rewrite relation 'Red' (section 5.10.2) steps the expression of a
    'TTm' at a position that the congruences reach (arguments of 'TCon' and
    'TPro'). The step relation is deterministic and two positions are
    equal or disjoint, so 'Red' has the diamond property, and 'confluence'
    follows by the strip lemma. This replaces the parallel rewrite relation
    and the local diamond lemma C.54 of the thesis.
  * Completeness (section 5.10.3, Lemma C.62): the two types of a closed
    coercion are joinable ("DHCore.Dep.Complete").
  * From completeness to consistency (section 5.10.4, Lemma C.72): 'Red'
    keeps the head of a datatype type and of a promoted constructor, and
    it does not reach or leave a function type ('joinRigid', 'joinCon').

A step of 'Red' must not give 'ETy', so that the type form of the result
('reflect') is a variable, a promoted constructor or a 'TTm', never a
function type or a datatype type ('ReflectForm'). A well-typed expression is
never 'ETy', and 'reflectForm' gives the evidence from 'isTyE'.
-}

-- | Whether an expression is 'ETy'.
isTyE :: Expr -> Bool
isTyE (EVar _) = False
isTyE (ELam _ _) = False
isTyE (ELamR _ _) = False
isTyE (EApp _ _) = False
isTyE (ETLam _ _) = False
isTyE (ETApp _ _) = False
isTyE (ECoLam _ _ _) = False
isTyE (ECoApp _ _) = False
isTyE (ECast _ _) = False
isTyE (ECon _ _ _ _ _ _) = False
isTyE (ECase _ _ _) = False
isTyE (ECaseR _ _ _ _ _) = False
isTyE (ELet _ _ _) = False
isTyE (EFix _ _) = False
isTyE (ETy _) = True
isTyE (EAbsurd _ _) = False

-- | One rewrite step of a type. See Note [Consistency of the second kernel].
type Red :: Sig -> Ty -> Ty -> Type
data Red sig t t' where
    RedTm :: Step sig e e' -> ReflectForm (reflect e') -> Red sig (TTm e) (reflect e')
    RedCon :: RedArgs sig ts ts' -> Red sig (TCon d ts) (TCon d ts')
    RedPro :: RedArgs sig ts ts' -> Red sig (TPro d i ts) (TPro d i ts')

-- | One rewrite step in one argument of a list.
type RedArgs :: Sig -> List Ty -> List Ty -> Type
data RedArgs sig ts ts' where
    RHead :: Red sig t t' -> RedArgs sig (t : ts) (t' : ts)
    RTail :: RedArgs sig ts ts' -> RedArgs sig (t : ts) (t : ts')

-- | Many rewrite steps.
type RedStar :: Sig -> Ty -> Ty -> Type
data RedStar sig t t' where
    RNone :: RedStar sig t t
    RMore :: Red sig t t1 -> RedStar sig t1 t2 -> RedStar sig t t2

-- | Many rewrite steps of a list.
type RedStarArgs :: Sig -> List Ty -> List Ty -> Type
data RedStarArgs sig ts ts' where
    RANone :: RedStarArgs sig ts ts
    RAMore :: RedArgs sig ts ts1 -> RedStarArgs sig ts1 ts2 -> RedStarArgs sig ts ts2

-- | Two types with a common reduct.
type Joinable :: Sig -> Ty -> Ty -> Type
data Joinable sig t1 t2 where
    Join :: RedStar sig t1 u -> RedStar sig t2 u -> Joinable sig t1 t2

-- | Two lists with a common reduct.
type JoinArgs :: Sig -> List Ty -> List Ty -> Type
data JoinArgs sig ts1 ts2 where
    JoinArgs :: RedStarArgs sig ts1 us -> RedStarArgs sig ts2 us -> JoinArgs sig ts1 ts2

-- | The types without rewrite steps and outside the results of steps.
type Rigid :: Ty -> Type
data Rigid t where
    RigArr :: Rigid (TArr a b)
    RigAll :: Rigid (TAll k b)
    RigPi :: Rigid (TPi a b)
    RigCoArr :: Rigid (TCoArr t1 t2 b)

-- | Zero or one rewrite step.
type RedOpt :: Sig -> Ty -> Ty -> Type
data RedOpt sig t t' where
    ROZero :: RedOpt sig t t
    ROOne :: Red sig t t' -> RedOpt sig t t'

-- | The result of the diamond lemma: the same type, or a common reduct.
type Diamond :: Sig -> Ty -> Ty -> Type
data Diamond sig t1 t2 where
    DSame :: Diamond sig t t
    DJoin :: Red sig t1 u -> Red sig t2 u -> Diamond sig t1 t2

-- | 'Diamond' for lists.
type DiamondArgs :: Sig -> List Ty -> List Ty -> Type
data DiamondArgs sig ts1 ts2 where
    DASame :: DiamondArgs sig ts ts
    DAJoin :: RedArgs sig ts1 us -> RedArgs sig ts2 us -> DiamondArgs sig ts1 ts2

-- | Two rewrite steps of a type end in the same type or meet in one step.
redDiamond :: Red sig t t1 -> Red sig t t2 -> Diamond sig t1 t2
redDiamond (RedTm s1 _) (RedTm s2 _) = case stepUnique s1 s2 of
    Refl -> DSame
redDiamond (RedCon a1) (RedCon a2) = case argsDiamond a1 a2 of
    DASame -> DSame
    DAJoin x y -> DJoin (RedCon x) (RedCon y)
redDiamond (RedPro a1) (RedPro a2) = case argsDiamond a1 a2 of
    DASame -> DSame
    DAJoin x y -> DJoin (RedPro x) (RedPro y)

-- | 'redDiamond' for lists.
argsDiamond :: RedArgs sig ts ts1 -> RedArgs sig ts ts2 -> DiamondArgs sig ts1 ts2
argsDiamond (RHead r1) (RHead r2) = case redDiamond r1 r2 of
    DSame -> DASame
    DJoin x y -> DAJoin (RHead x) (RHead y)
argsDiamond (RHead r1) (RTail a2) = DAJoin (RTail a2) (RHead r1)
argsDiamond (RTail a1) (RHead r2) = DAJoin (RHead r2) (RTail a1)
argsDiamond (RTail a1) (RTail a2) = case argsDiamond a1 a2 of
    DASame -> DASame
    DAJoin x y -> DAJoin (RTail x) (RTail y)

-- | The result of the strip lemma.
type Strip :: Sig -> Ty -> Ty -> Type
data Strip sig t1 t2 where
    Strip :: RedStar sig t1 u -> RedOpt sig t2 u -> Strip sig t1 t2

-- | A step and many steps from the same type meet.
strip :: Red sig t t1 -> RedStar sig t t2 -> Strip sig t1 t2
strip r RNone = Strip RNone (ROOne r)
strip r (RMore r2 rest) = case redDiamond r r2 of
    DSame -> Strip rest ROZero
    DJoin x y -> case strip y rest of
        Strip a b -> Strip (RMore x a) b

-- | Append many rewrite steps.
starAppend :: RedStar sig t1 t2 -> RedStar sig t2 t3 -> RedStar sig t1 t3
starAppend RNone s = s
starAppend (RMore r rest) s = RMore r (starAppend rest s)

-- | Zero or one step, then many steps.
optStar :: RedOpt sig t1 t2 -> RedStar sig t2 t3 -> RedStar sig t1 t3
optStar ROZero s = s
optStar (ROOne r) s = RMore r s

-- | The rewrite relation is confluent.
confluence :: RedStar sig t t1 -> RedStar sig t t2 -> Joinable sig t1 t2
confluence RNone s2 = Join s2 RNone
confluence (RMore r rest) s2 = case strip r s2 of
    Strip a b -> case confluence rest a of
        Join x y -> Join x (optStar b y)

-- | 'Joinable' is reflexive.
joinRefl :: Joinable sig t t
joinRefl = Join RNone RNone

-- | 'Joinable' is symmetric.
joinSym :: Joinable sig t1 t2 -> Joinable sig t2 t1
joinSym (Join a b) = Join b a

-- | 'Joinable' is transitive, by confluence.
joinTrans :: Joinable sig t1 t2 -> Joinable sig t2 t3 -> Joinable sig t1 t3
joinTrans (Join a b) (Join c d) = case confluence b c of
    Join x y -> Join (starAppend a x) (starAppend d y)

{- | The type form of an expression other than 'ETy': a variable, a
promoted constructor or a 'TTm'.
-}
type ReflectForm :: Ty -> Type
data ReflectForm t where
    RFVar :: ReflectForm (TVar x)
    RFPro :: ReflectForm (TPro d i ts)
    RFTm :: ReflectForm (TTm e)

-- | See 'ReflectForm'.
reflectForm :: foreach (e :: Expr) -> isTyE e :~: False -> ReflectForm (reflect e)
reflectForm (EVar _) _ = RFVar
reflectForm (ECon d i ts xs kos es) _ = reflectConForm d i ts xs kos es
reflectForm (ELam _ _) _ = RFTm
reflectForm (ELamR _ _) _ = RFTm
reflectForm (EApp _ _) _ = RFTm
reflectForm (ETLam _ _) _ = RFTm
reflectForm (ETApp _ _) _ = RFTm
reflectForm (ECoLam _ _ _) _ = RFTm
reflectForm (ECoApp _ _) _ = RFTm
reflectForm (ECast _ _) _ = RFTm
reflectForm (ECase _ _ _) _ = RFTm
reflectForm (ECaseR _ _ _ _ _) _ = RFTm
reflectForm (ELet _ _ _) _ = RFTm
reflectForm (EFix _ _) _ = RFTm
reflectForm (ETy _) eq = case eq of {}
reflectForm (EAbsurd _ _) _ = RFTm

-- | 'reflectForm' for a constructor.
reflectConForm ::
    foreach (d :: Nat) (i :: Nat) (ts :: List Ty) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    ReflectForm (reflectCon d i ts xs kos es)
reflectConForm _ _ [] [] [] _ = RFPro
reflectConForm _ _ (_ : _) _ _ _ = RFTm
reflectConForm _ _ [] (_ : _) _ _ = RFTm
reflectConForm _ _ [] [] (_ : _) _ = RFTm

{- | The target of a step that a 'Red' derivation of a type form cannot
reach. The step from 'TTm' needs the expression of its result, which is
erased in 'Red', so the target is an argument.
-}
type NotFrom :: Ty -> Type
data NotFrom t where
    NotFromArr :: NotFrom (TArr a b)
    NotFromAll :: NotFrom (TAll k b)
    NotFromPi :: NotFrom (TPi a b)
    NotFromCoArr :: NotFrom (TCoArr t1 t2 b)
    NotFromCon :: NotFrom (TCon d ts)

-- | A type form is not a function type or a datatype type.
formNotFrom :: ReflectForm t -> NotFrom t -> a
formNotFrom RFVar n = case n of {}
formNotFrom RFPro n = case n of {}
formNotFrom RFTm n = case n of {}

-- | A rigid type has no rewrite step.
rigidNoRed :: Rigid t -> Red sig t u -> a
rigidNoRed RigArr r = case r of {}
rigidNoRed RigAll r = case r of {}
rigidNoRed RigPi r = case r of {}
rigidNoRed RigCoArr r = case r of {}

-- | No rewrite step ends in a rigid type.
rigidNoTarget :: Rigid u -> Red sig t u -> a
rigidNoTarget rg (RedTm _ rf) = formNotFrom rf (rigidNotFrom rg)
rigidNoTarget rg (RedCon _) = case rg of {}
rigidNoTarget rg (RedPro _) = case rg of {}

-- | A rigid type is a function type.
rigidNotFrom :: Rigid t -> NotFrom t
rigidNotFrom RigArr = NotFromArr
rigidNotFrom RigAll = NotFromAll
rigidNotFrom RigPi = NotFromPi
rigidNotFrom RigCoArr = NotFromCoArr

-- | Many steps from a rigid type end in the same type.
starFromRigid :: Rigid t -> RedStar sig t u -> u :~: t
starFromRigid _ RNone = Refl
starFromRigid rg (RMore r _) = rigidNoRed rg r

-- | Many steps to a rigid type start in the same type.
starToRigid :: Rigid u -> RedStar sig t u -> t :~: u
starToRigid _ RNone = Refl
starToRigid rg (RMore r rest) = case starToRigid rg rest of
    Refl -> rigidNoTarget rg r

-- | A rigid type is joinable only with itself.
joinRigid :: Rigid t1 -> Joinable sig t1 t2 -> t2 :~: t1
joinRigid rg (Join a b) = case starFromRigid rg a of
    Refl -> starToRigid rg b

-- | Many steps from a datatype type: the same datatype, with steps of the arguments.
type FromCon :: Sig -> Nat -> List Ty -> Ty -> Type
data FromCon sig d ts u where
    FromCon :: RedStarArgs sig ts us -> FromCon sig d ts (TCon d us)

-- | See 'FromCon'.
starFromCon :: RedStar sig (TCon d ts) u -> FromCon sig d ts u
starFromCon RNone = FromCon RANone
starFromCon (RMore (RedCon a) rest) = case starFromCon rest of
    FromCon as -> FromCon (RAMore a as)

-- | Many steps to a datatype type: from the same datatype.
type ToCon :: Sig -> Ty -> Nat -> List Ty -> Type
data ToCon sig t d us where
    ToCon :: RedStarArgs sig ts us -> ToCon sig (TCon d ts) d us

-- | See 'ToCon'.
starToCon :: RedStar sig t (TCon d us) -> ToCon sig t d us
starToCon RNone = ToCon RANone
starToCon (RMore r rest) = case starToCon rest of
    ToCon as -> case r of
        RedCon a -> ToCon (RAMore a as)
        RedTm _ rf -> formNotFrom rf NotFromCon

-- | Many steps from a promoted constructor.
type FromPro :: Sig -> Nat -> Nat -> List Ty -> Ty -> Type
data FromPro sig d i ts u where
    FromPro :: RedStarArgs sig ts us -> FromPro sig d i ts (TPro d i us)

-- | See 'FromPro'.
starFromPro :: RedStar sig (TPro d i ts) u -> FromPro sig d i ts u
starFromPro RNone = FromPro RANone
starFromPro (RMore (RedPro a) rest) = case starFromPro rest of
    FromPro as -> FromPro (RAMore a as)

-- | The result of 'joinCon': the same datatype, with joinable arguments.
type JoinCon :: Sig -> Nat -> List Ty -> Ty -> Type
data JoinCon sig d ts1 t2 where
    JoinCon :: JoinArgs sig ts1 ts2 -> JoinCon sig d ts1 (TCon d ts2)

-- | A type joinable with a datatype type is the same datatype, with joinable arguments.
joinCon :: Joinable sig (TCon d ts1) t2 -> JoinCon sig d ts1 t2
joinCon (Join a b) = case starFromCon a of
    FromCon as -> case starToCon b of
        ToCon bs -> JoinCon (JoinArgs as bs)

-- | The result of 'joinPro'.
type JoinPro :: Sig -> Nat -> Nat -> List Ty -> Ty -> Type
data JoinPro sig d i ts1 t2 where
    JoinPro :: JoinArgs sig ts1 ts2 -> JoinPro sig d i ts1 (TPro d i ts2)

{- | Two promoted constructors that are joinable are the same constructor,
with joinable arguments. (Unlike a datatype type, a promoted constructor
can be the result of a step of a 'TTm', so this lemma needs both sides.)
-}
joinPro :: Joinable sig (TPro d1 i1 ts1) (TPro d2 i2 ts2) -> JoinPro sig d1 i1 ts1 (TPro d2 i2 ts2)
joinPro (Join a b) = case starFromPro a of
    FromPro as -> case starFromPro b of
        FromPro bs -> JoinPro (JoinArgs as bs)

-- | Lift steps of the arguments to steps of a datatype type.
liftCon :: RedStarArgs sig ts us -> RedStar sig (TCon d ts) (TCon d us)
liftCon RANone = RNone
liftCon (RAMore a rest) = RMore (RedCon a) (liftCon rest)

-- | Lift steps of the arguments to steps of a promoted constructor.
liftPro :: RedStarArgs sig ts us -> RedStar sig (TPro d i ts) (TPro d i us)
liftPro RANone = RNone
liftPro (RAMore a rest) = RMore (RedPro a) (liftPro rest)

-- | Joinable arguments give joinable datatype types.
joinConArgs :: JoinArgs sig ts1 ts2 -> Joinable sig (TCon d ts1) (TCon d ts2)
joinConArgs (JoinArgs a b) = Join (liftCon a) (liftCon b)

-- | Joinable arguments give joinable promoted constructors.
joinProArgs :: JoinArgs sig ts1 ts2 -> Joinable sig (TPro d i ts1) (TPro d i ts2)
joinProArgs (JoinArgs a b) = Join (liftPro a) (liftPro b)

-- | Steps of the head of a list.
headStar :: RedStar sig t u -> RedStarArgs sig (t : ts) (u : ts)
headStar RNone = RANone
headStar (RMore r rest) = RAMore (RHead r) (headStar rest)

-- | Steps of the tail of a list.
tailStar :: RedStarArgs sig ts us -> RedStarArgs sig (t : ts) (t : us)
tailStar RANone = RANone
tailStar (RAMore a rest) = RAMore (RTail a) (tailStar rest)

-- | Append many steps of a list.
starArgsAppend :: RedStarArgs sig ts1 ts2 -> RedStarArgs sig ts2 ts3 -> RedStarArgs sig ts1 ts3
starArgsAppend RANone s = s
starArgsAppend (RAMore a rest) s = RAMore a (starArgsAppend rest s)

-- | Empty lists are joinable.
joinArgsNil :: JoinArgs sig [] []
joinArgsNil = JoinArgs RANone RANone

-- | Joinable heads and joinable tails give joinable lists.
joinArgsCons :: Joinable sig t1 t2 -> JoinArgs sig ts1 ts2 -> JoinArgs sig (t1 : ts1) (t2 : ts2)
joinArgsCons (Join a b) (JoinArgs as bs) =
    JoinArgs (starArgsAppend (headStar a) (tailStar as)) (starArgsAppend (headStar b) (tailStar bs))

-- | An element after steps of a list.
type AfterArgs :: Sig -> List Ty -> Nat -> Ty -> Type
data AfterArgs sig us k t where
    AfterArgs :: Lookup us k u -> RedStar sig t u -> AfterArgs sig us k t

-- | An element of a list moves with the steps of the list.
lookupAfter :: RedStarArgs sig ts us -> Lookup ts k t -> AfterArgs sig us k t
lookupAfter RANone l = AfterArgs l RNone
lookupAfter (RAMore a rest) l = case lookupStep a l of
    AfterOne l1 o -> case lookupAfter rest l1 of
        AfterArgs l2 s -> AfterArgs l2 (optStar o s)

-- | An element after one step of a list.
type AfterOne :: Sig -> List Ty -> Nat -> Ty -> Type
data AfterOne sig us k t where
    AfterOne :: Lookup us k u -> RedOpt sig t u -> AfterOne sig us k t

-- | An element moves with one step of a list.
lookupStep :: RedArgs sig ts ts1 -> Lookup ts k t -> AfterOne sig ts1 k t
lookupStep (RHead r) Here = AfterOne Here (ROOne r)
lookupStep (RHead _) (There l) = AfterOne (There l) ROZero
lookupStep (RTail _) Here = AfterOne Here ROZero
lookupStep (RTail a) (There l) = case lookupStep a l of
    AfterOne l1 o -> AfterOne (There l1) o

-- | The elements at a position of joinable lists are joinable.
joinNth :: JoinArgs sig ts1 ts2 -> Lookup ts1 k t1 -> Lookup ts2 k t2 -> Joinable sig t1 t2
joinNth (JoinArgs a b) l1 l2 = case lookupAfter a l1 of
    AfterArgs m1 s1 -> case lookupAfter b l2 of
        AfterArgs m2 s2 -> case lookupUnique m1 m2 of
            Refl -> Join s1 s2
