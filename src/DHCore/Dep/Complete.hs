{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
-- A dependent case must list every constructor, also the ones that the types
-- exclude, and GHC warns about these alternatives.
{-# OPTIONS_GHC -Wno-inaccessible-code #-}

{- | Completeness of the parallel rewrite relation for closed coercions
(Eisenberg's thesis, section 5.10.3, Lemma C.62), and the consistency of
promoted constructors (section 5.10.4, Lemma C.72). See Note [Parallel
reduction] in "DHCore.Dep.Par" and Note [Erased terms] in
"DHCore.Dep.Erase".
-}
module DHCore.Dep.Complete (
    complete (..),
    proIndex (..),
) where

import DHCore.Dep.Agree (envTysFromAppend)
import DHCore.Dep.Context (Got (..), IsTy (..), IsTy2 (..), IsTys (..), IsTys2 (..), coEnds, coEndsArgs, conArgs, fieldVal, lookupVal, proArgs)
import DHCore.Dep.Ends (pushEsOrd (..))
import DHCore.Dep.Erase
import DHCore.Dep.Par
import DHCore.Dep.Sig (FoField (..), FoFields (..), envTysFrom (..), slotOrder (..))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import DHCore.Dep.Untyped
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- | Completeness (Lemma C.62): the erasures of the two types of a closed
coercion are joinable.
-}
complete :: foreach (sig :: Sig) (co :: Co) -> CoHas sig [] co t1 t2 -> Join (eraseTy t1) (eraseTy t2)
complete _ (CoRefl _) CRefl = joinRefl
complete sig (CoSym co) (CSym c) = joinSym (complete sig co c)
complete sig (CoTrans c1 c2) (CTrans d1 d2) = case coEnds sig [] c1 d1 of
    IsTy2 _ m -> joinTrans (eraseTy m) (complete sig c1 d1) (complete sig c2 d2)
complete _ (CoVar _) (CVar l) = case l of {}
complete sig (CoCon d kos) (CCon cs) = case coEnds sig [] (CoCon d kos) (CCon cs) of
    IsTy2 u1 u2 -> case conArgs (IsTy u1) of
        IsTys ts1 Refl -> case conArgs (IsTy u2) of
            IsTys ts2 Refl -> joinNode Zero d (eraseTys ts1) (eraseTys ts2) (completeArgs sig kos cs)
complete sig (CoPro d i kos) (CPro cs) = case coEnds sig [] (CoPro d i kos) (CPro cs) of
    IsTy2 u1 u2 -> case proArgs (IsTy u1) of
        IsTys ts1 Refl -> case proArgs (IsTy u2) of
            IsTys ts2 Refl -> joinConArgs d i (eraseTys ts1) (eraseTys ts2) (completeArgs sig kos cs)
complete sig (CoStep e e') (CStep st _) = case eraseReflect e' of
    Refl -> joinStep (stepPar sig e st)
complete sig (CoNth k co) (CNthCon c l1 l2) = case coEnds sig [] co c of
    IsTy2 u1 u2 -> case conArgs (IsTy u1) of
        IsTys ts1 Refl -> case conArgs (IsTy u2) of
            IsTys ts2 Refl -> case nodeJoin (eraseTys ts1) (eraseTys ts2) (complete sig co c) of
                NodeJoin ja -> case lookupErase l1 of
                    Refl -> case lookupErase l2 of
                        Refl -> joinNth ja k
complete sig (CoNth k co) (CNthPro c l1 l2) = case coEnds sig [] co c of
    IsTy2 u1 u2 -> case proArgs (IsTy u1) of
        IsTys ts1 Refl -> case proArgs (IsTy u2) of
            IsTys ts2 Refl -> case conJoin (eraseTys ts1) (eraseTys ts2) (complete sig co c) of
                ConJoin ja -> case lookupErase l1 of
                    Refl -> case lookupErase l2 of
                        Refl -> joinNth ja k
complete sig (CoCall f kos) (CCall cs) = case coEndsArgs sig [] kos cs of
    IsTys2 ts1 ts2 Refl Refl -> case callErase f ts1 of
        Refl -> case callErase f ts2 of
            Refl -> joinApply (eraseE f) (eraseTys ts1) (eraseTys ts2) (completeArgs sig kos cs)
complete sig (CoField j _ xs kos es co) (CField c ld lc lf fo ok) = case coEnds sig [] co c of
    IsTy2 u1 u2 -> case conArgs (IsTy u1) of
        IsTys ts1 Refl -> case conArgs (IsTy u2) of
            IsTys ts2 Refl -> case nodeJoin (eraseTys ts1) (eraseTys ts2) (complete sig co c) of
                NodeJoin ja -> case fieldVal sig ld lc lf of
                    IsTy f -> case lookupVal sig ld of
                        Got decl Refl -> case decl of
                            MkDecl _ cs' -> case lookupVal cs' lc of
                                Got con Refl -> case con of
                                    MkCon slots -> case envTysFromAppend ts1 slots xs es of
                                        Refl -> case envTysFromAppend ts2 slots xs (pushEsOrd (slotOrder slots) j co xs Zero kos es kos es) of
                                            Refl ->
                                                joinParams
                                                    (envTysFrom ts1 slots xs es)
                                                    (envTysFrom ts2 slots xs (pushEsOrd (slotOrder slots) j co xs Zero kos es kos es))
                                                    f
                                                    fo
                                                    (joinEnvTys j co xs Zero kos es slots xs kos es ts1 ts2 ok ja)

-- | The erasure of the type of a call at the canonical expressions of types.
callErase :: foreach (f :: Expr) (ts :: List Ty) -> eraseTy (reflect (applyArgs f (unreflects ts))) :~: applyU (eraseE f) (eraseTys ts)
callErase f ts = case eraseReflect (applyArgs f (unreflects ts)) of
    Refl -> case eraseApplyArgs f (unreflects ts) of
        Refl -> case eraseUnreflects ts of
            Refl -> Refl

-- | 'complete' on each coercion of a list.
completeArgs :: foreach (sig :: Sig) (kos :: List Co) -> CoArgs sig [] kos ts1 ts2 -> JoinArgs (eraseTys ts1) (eraseTys ts2)
completeArgs _ [] CoArgsNil = JANil
completeArgs sig (co : kos) (CoArgsCons c cs) = JACons (complete sig co c) (completeArgs sig kos cs)

-- | The erasure of a type at its position in a list.
lookupErase :: Lookup ts k t -> nthU (eraseTys ts) k :~: eraseTy t
lookupErase Here = Refl
lookupErase (There l) = lookupErase l

-- | 'nthU' on the erasure of a list, also out of range.
nthErase :: foreach (ts :: List Ty) (p :: Nat) -> nthU (eraseTys ts) p :~: eraseTy (nthTy ts p)
nthErase [] _ = Refl
nthErase (_ : _) Zero = Refl
nthErase (_ : ts) (Succ p) = nthErase ts p

-- | Joinable lists, with the same types appended, are joinable.
joinAppendTys ::
    foreach (ts1 :: List Ty) (ts2 :: List Ty) (xs :: List Ty) ->
    JoinArgs (eraseTys ts1) (eraseTys ts2) ->
    JoinArgs (eraseTys (appendTys ts1 xs)) (eraseTys (appendTys ts2 xs))
joinAppendTys [] [] xs JANil = joinArgsRefl (eraseTys xs)
joinAppendTys (_ : ts1) (_ : ts2) xs (JACons j ja) = JACons j (joinAppendTys ts1 ts2 xs ja)
joinAppendTys [] (_ : _) _ ja = case ja of {}
joinAppendTys (_ : _) [] _ ja = case ja of {}

-- | Joinable lists, with joinable types at the end, are joinable.
joinSnoc ::
    foreach (ts1 :: List Ty) (ts2 :: List Ty) (t1 :: Ty) (t2 :: Ty) ->
    JoinArgs (eraseTys ts1) (eraseTys ts2) ->
    Join (eraseTy t1) (eraseTy t2) ->
    JoinArgs (eraseTys (snocTy ts1 t1)) (eraseTys (snocTy ts2 t2))
joinSnoc [] [] _ _ JANil j = JACons j JANil
joinSnoc (_ : ts1) (_ : ts2) t1 t2 (JACons j ja) j' = JACons j (joinSnoc ts1 ts2 t1 t2 ja j')
joinSnoc [] (_ : _) _ _ ja _ = case ja of {}
joinSnoc (_ : _) [] _ _ ja _ = case ja of {}

{- | The arguments of a slot type join before and after the push. The
entries of a telescope before the push join with the entries at the pushed
fields: an existential entry does not change, and a retained entry has
the erasure of its field on both sides ('eraseReflect'). The lists @xs0@,
@kos0@ and @es0@ are the full lists of the 'CoField' terms of the push.
-}
joinEnvTys ::
    foreach (j :: Nat) (co :: Co) (xs0 :: List Ty) (k :: Nat) (kos0 :: List Co) (es0 :: List Expr) (slots :: List Slot) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (env1 :: List Ty) (env2 :: List Ty) ->
    SlotsOk sig [] slots xs kos es env1 ->
    JoinArgs (eraseTys env1) (eraseTys env2) ->
    JoinArgs (eraseTys (envTysFrom env1 slots xs es)) (eraseTys (envTysFrom env2 slots xs (pushEsOrd (slotOrder slots) j co xs0 k kos es kos0 es0)))
joinEnvTys _ _ _ _ _ _ [] [] [] [] _ _ SlotsNil ja = ja
joinEnvTys _ _ _ _ _ _ [] (_ : _) _ _ _ _ ok _ = case ok of {}
joinEnvTys _ _ _ _ _ _ [] [] (_ : _) _ _ _ ok _ = case ok of {}
joinEnvTys _ _ _ _ _ _ [] [] [] (_ : _) _ _ ok _ = case ok of {}
joinEnvTys j co xs0 k kos0 es0 (s0 : slots) xs kos es env1 env2 ok ja = case s0 of
    SEx k0 -> joinEnvEx j co xs0 k kos0 es0 k0 slots xs kos es env1 env2 ok ja
    SEq (MkEqn l0 rt0) -> joinEnvEq j co xs0 k kos0 es0 l0 rt0 slots xs kos es env1 env2 ok ja
    SField f0 -> joinEnvField j co xs0 k kos0 es0 f0 slots xs kos es env1 env2 ok ja
    SRField f0 -> joinEnvFieldR j co xs0 k kos0 es0 f0 slots xs kos es env1 env2 ok ja

-- | 'joinEnvTys' at an existential slot.
joinEnvEx ::
    foreach (j :: Nat) (co :: Co) (xs0 :: List Ty) (k :: Nat) (kos0 :: List Co) (es0 :: List Expr) (k0 :: Kind) (slots :: List Slot) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (env1 :: List Ty) (env2 :: List Ty) ->
    SlotsOk sig [] (SEx k0 : slots) xs kos es env1 ->
    JoinArgs (eraseTys env1) (eraseTys env2) ->
    JoinArgs (eraseTys (envTysFrom env1 (SEx k0 : slots) xs es)) (eraseTys (envTysFrom env2 (SEx k0 : slots) xs (pushEsOrd (slotOrder (SEx k0 : slots)) j co xs0 k kos es kos0 es0)))
joinEnvEx j co xs0 k kos0 es0 _ slots (x : xs) kos es env1 env2 (SlotsEx _ rest) ja =
    joinEnvTys j co xs0 k kos0 es0 slots xs kos es (snocTy env1 x) (snocTy env2 x) rest (joinSnoc env1 env2 x x ja joinRefl)

-- | 'joinEnvTys' at an equation slot.
joinEnvEq ::
    foreach (j :: Nat) (co :: Co) (xs0 :: List Ty) (k :: Nat) (kos0 :: List Co) (es0 :: List Expr) (l0 :: Ty) (rt0 :: Ty) (slots :: List Slot) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (env1 :: List Ty) (env2 :: List Ty) ->
    SlotsOk sig [] (SEq (MkEqn l0 rt0) : slots) xs kos es env1 ->
    JoinArgs (eraseTys env1) (eraseTys env2) ->
    JoinArgs (eraseTys (envTysFrom env1 (SEq (MkEqn l0 rt0) : slots) xs es)) (eraseTys (envTysFrom env2 (SEq (MkEqn l0 rt0) : slots) xs (pushEsOrd (slotOrder (SEq (MkEqn l0 rt0) : slots)) j co xs0 k kos es kos0 es0)))
joinEnvEq j co xs0 k kos0 es0 _ _ slots xs (_ : kos) es env1 env2 (SlotsEq _ rest) ja =
    joinEnvTys j co xs0 (Succ (Succ k)) kos0 es0 slots xs kos es env1 env2 rest ja

-- | 'joinEnvTys' at a field slot.
joinEnvField ::
    foreach (j :: Nat) (co :: Co) (xs0 :: List Ty) (k :: Nat) (kos0 :: List Co) (es0 :: List Expr) (f0 :: Ty) (slots :: List Slot) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (env1 :: List Ty) (env2 :: List Ty) ->
    SlotsOk sig [] (SField f0 : slots) xs kos es env1 ->
    JoinArgs (eraseTys env1) (eraseTys env2) ->
    JoinArgs (eraseTys (envTysFrom env1 (SField f0 : slots) xs es)) (eraseTys (envTysFrom env2 (SField f0 : slots) xs (pushEsOrd (slotOrder (SField f0 : slots)) j co xs0 k kos es kos0 es0)))
joinEnvField j co xs0 k kos0 es0 _ slots xs kos (_ : es) env1 env2 (SlotsField _ rest) ja =
    joinEnvTys j co xs0 (Succ k) kos0 es0 slots xs kos es env1 env2 rest ja

-- | 'joinEnvTys' at a retained field slot.
joinEnvFieldR ::
    foreach (j :: Nat) (co :: Co) (xs0 :: List Ty) (k :: Nat) (kos0 :: List Co) (es0 :: List Expr) (f0 :: Ty) (slots :: List Slot) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (env1 :: List Ty) (env2 :: List Ty) ->
    SlotsOk sig [] (SRField f0 : slots) xs kos es env1 ->
    JoinArgs (eraseTys env1) (eraseTys env2) ->
    JoinArgs (eraseTys (envTysFrom env1 (SRField f0 : slots) xs es)) (eraseTys (envTysFrom env2 (SRField f0 : slots) xs (pushEsOrd (slotOrder (SRField f0 : slots)) j co xs0 k kos es kos0 es0)))
joinEnvFieldR j co xs0 k kos0 es0 _ slots xs kos (e : es) env1 env2 (SlotsFieldR _ rest) ja =
    joinEnvTys
        j
        co
        xs0
        (Succ k)
        kos0
        es0
        slots
        xs
        kos
        es
        (snocTy env1 (reflect e))
        (snocTy env2 (reflect (ECast e (CoField j k xs0 kos0 es0 co))))
        rest
        (joinSnoc env1 env2 (reflect e) (reflect (ECast e (CoField j k xs0 kos0 es0 co))) ja (joinCastReflect e (CoField j k xs0 kos0 es0 co)))

-- | A retained entry joins with the cast of its field: both erase to the field.
joinCastReflect :: foreach (e :: Expr) (c :: Co) -> Join (eraseTy (reflect e)) (eraseTy (reflect (ECast e c)))
joinCastReflect e c = case eraseReflect e of
    Refl -> case eraseReflect (ECast e c) of
        Refl -> joinRefl

-- | A first-order field type at joinable arguments gives joinable types.
joinParams ::
    foreach (env1 :: List Ty) (env2 :: List Ty) (f :: Ty) ->
    FoField f ->
    JoinArgs (eraseTys env1) (eraseTys env2) ->
    Join (eraseTy (substParams env1 f)) (eraseTy (substParams env2 f))
joinParams env1 env2 (TVar p) (FoVar _) ja = case nthErase env1 p of
    Refl -> case nthErase env2 p of
        Refl -> joinNth ja p
joinParams env1 env2 (TCon d us) (FoCon fos) ja =
    joinNode Zero d (eraseTys (substParamsList env1 us)) (eraseTys (substParamsList env2 us)) (joinParamsList env1 env2 us fos ja)
joinParams env1 env2 (TPro d i us) (FoPro fos) ja =
    joinConArgs d i (eraseTys (substParamsList env1 us)) (eraseTys (substParamsList env2 us)) (joinParamsList env1 env2 us fos ja)
joinParams _ _ (TArr _ _) fo _ = case fo of {}
joinParams _ _ (TAll _ _) fo _ = case fo of {}
joinParams _ _ (TPi _ _) fo _ = case fo of {}
joinParams _ _ (TCoArr _ _ _) fo _ = case fo of {}
joinParams _ _ (TTm _) fo _ = case fo of {}

-- | 'joinParams' on each type of a list.
joinParamsList ::
    foreach (env1 :: List Ty) (env2 :: List Ty) (us :: List Ty) ->
    FoFields us ->
    JoinArgs (eraseTys env1) (eraseTys env2) ->
    JoinArgs (eraseTys (substParamsList env1 us)) (eraseTys (substParamsList env2 us))
joinParamsList _ _ [] FoNil _ = JANil
joinParamsList env1 env2 (u : us) (FoCons fo fos) ja = JACons (joinParams env1 env2 u fo ja) (joinParamsList env1 env2 us fos ja)

{- | Consistency of promoted constructors (Lemma C.72): a closed coercion
between two promoted constructors relates the same constructor.
-}
proIndex :: foreach (sig :: Sig) (co :: Co) -> CoHas sig [] co (TPro d1 i1 ts1) (TPro d2 i2 ts2) -> i1 :~: i2
proIndex sig co c = case coEnds sig [] co c of
    IsTy2 u1 u2 -> case proArgs (IsTy u1) of
        IsTys ts1 Refl -> case proArgs (IsTy u2) of
            IsTys ts2 Refl -> case conJoin (eraseTys ts1) (eraseTys ts2) (complete sig co c) of
                ConJoin _ -> Refl
