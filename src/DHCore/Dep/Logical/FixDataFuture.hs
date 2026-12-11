{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Induct on the original fields before taking a constructor view at a future world.
module DHCore.Dep.Logical.FixDataFuture (FutureCastIH (..), OpenDataView (..), OpenNeutralView (..), BuildTrailCall, inductTrailDataO) where

import DHCore.Dep.Logical.FixDataForce (CastIH (..), ForcedFields, forceDataCon, wrapOpenCon)
import DHCore.Dep.Logical.FixDataInduction (DirectIH (..), inductDataO)
import DHCore.Dep.Logical.Neutral (NeReach, NeVal, forceNeVal)
import DHCore.Dep.Logical.Open.Mono (monoConVal, monoInterpFields, monoNeVal)
import DHCore.Dep.Logical.Open.Relation (AtO, ConValO, InterpFieldsO, MuDataO (..), World, worldComp, worldNoCoer, worldOk, worldTarget, worldWk)
import DHCore.Dep.Logical.Open.Steps (CastStack (..), wrapCS (..))
import DHCore.Dep.Logical.Skeleton (PosCode)
import DHCore.Dep.Logical.Wk (Wk, compWk (..), wkCoAt (..), wkCompE, wkCompTy, wkEAt (..), wkEsAt (..), wkRArgsAt (..), wkRCoAt (..), wkTyAt (..), wkTysAt (..))
import DHCore.Dep.Logical.WkCommute (wkEAtCast, wkEAtCastR, wkEsAtCons, wkEsAtNil)
import DHCore.Dep.Logical.WkInst (wkTConApp)
import DHCore.Dep.Logical.WkTyping (hasTypeWkOk)
import DHCore.Dep.Sig (Is (..), Lookup, RoleTable, Sig)
import DHCore.Dep.Syntax (Expr, RArg, SlotTag, Ty, tConApp (..))
import DHCore.Dep.Typing (Entry, HasType, WfSig)
import Data.Kind (Type)
import Data.List.Dependent.All (All2 (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | A direct induction hypothesis can handle a pending cast in any future world.
type FutureCastIH :: Sig -> List Entry -> Ty -> (Wk -> List Entry -> Expr -> Type) -> Expr -> Type
data FutureCastIH sig g ty p e where
    FutureCastIH ::
        ( forall (w :: Wk) (gt :: List Entry) (cs :: CastStack).
          World sig w gt g ->
          Is e ->
          Is cs ->
          HasType sig gt (wrapCS cs (wkEAt w Zero e)) (wkTyAt w Zero ty) ->
          p w gt (wrapCS cs (wkEAt w Zero e))
        ) ->
        FutureCastIH sig g ty p e

-- | Carry exactly the hypotheses of the original fields through one world extension.
futureFields ::
    foreach (w :: Wk) (es :: List Expr) ->
    World sig w gt g ->
    All2 (DirectIH (FutureCastIH sig g ty p)) cs es ->
    All2 (DirectIH (CastIH sig gt (wkTyAt w Zero ty) (p w gt))) cs (wkEsAt w Zero es)
futureFields w [] _ ANil2 = case wkEsAtNil @Zero w of Refl -> ANil2
futureFields w (e : es) wd (ACons2 ih rest) =
    case wkEsAtCons @Zero @e @es w of
        Refl -> case ih of
            AtSelf (FutureCastIH run) ->
                ACons2 (AtSelf (CastIH (\_ cast dt -> run wd (Is e) cast dt))) (futureFields w es wd rest)
            AtOther neq -> ACons2 (AtOther neq) (futureFields w es wd rest)

-- | A neutral branch also stays neutral under a future pending cast.
futureNeutral ::
    foreach (sig :: Sig) (g :: List Entry) ->
    ( forall (w :: Wk) (gt :: List Entry) (v :: Expr).
      World sig w gt g ->
      Is v ->
      HasType sig gt v (wkTyAt w Zero ty) ->
      NeReach sig gt v ->
      p w gt v
    ) ->
    NeVal sig g e ->
    FutureCastIH sig g ty p e
futureNeutral sig g run source =
    FutureCastIH
        ( \wd (Is e) (Is cast) dt -> case worldWk wd of
            Is w ->
                run
                    wd
                    (Is (wrapCS cast (wkEAt w Zero e)))
                    dt
                    (forceNeVal cast (monoNeVal sig w g e wd source))
        )

-- | The field interpretation persists along each future world.
type FutureEnv sig env g =
    forall (w :: Wk) (gt :: List Entry) (n :: Nat) (e :: Expr).
    World sig w gt g ->
    Is n ->
    Is e ->
    AtO sig env n g e ->
    AtO sig env n gt (wkEAt w Zero e)

-- | A constructor callback at the world where the case demands its input.
type FutureTypedCase sig rt d args env codes g p r =
    forall v.
    foreach (w :: Wk) (gt :: List Entry) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (cs :: List PosCode) ->
    World sig w gt g ->
    Lookup codes j cs ->
    InterpFieldsO sig env (MuDataO sig rt d env codes) cs gt es ->
    All2 (DirectIH (CastIH sig gt (tConApp d (wkTysAt w Zero args)) (p w gt))) cs es ->
    Is v ->
    HasType sig gt v (tConApp d (wkTysAt w Zero args)) ->
    ForcedFields sig gt d v j ord es ->
    MuDataO sig rt d env codes gt v ->
    r w gt v

-- | Rebuild the demanding constructor evidence while retaining original induction hypotheses.
atFutureConstructor ::
    foreach (sig :: Sig) (g :: List Entry) (d :: Nat) (args :: List Ty) ->
    WfSig sig ->
    FutureEnv sig env g ->
    FutureTypedCase sig rt d args env codes g p r ->
    forall e.
    foreach (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (cs :: List PosCode) ->
    Lookup codes j cs ->
    ConValO sig d g e j ts ord xs kos es ->
    InterpFieldsO sig env (MuDataO sig rt d env codes) cs g es ->
    All2 (DirectIH (FutureCastIH sig g (tConApp d args) p)) cs es ->
    FutureCastIH sig g (tConApp d args) r e
atFutureConstructor sig g d args ws mono eval j ts ord xs kos es cs at cv fields ih =
    FutureCastIH
        ( \wd (Is e) (Is cast) dt -> case worldWk wd of
            Is w -> case worldTarget g wd of
                Is gt -> case wkTConApp w Zero d args of
                    Refl ->
                        let args' = wkTysAt w Zero args
                            e' = wkEAt w Zero e
                            ts' = wkTysAt w Zero ts
                            xs' = wkTysAt w Zero xs
                            kos' = wkRArgsAt w Zero kos
                            es' = wkEsAt w Zero es
                            cv' = monoConVal sig w g e es wd cv
                            fields' = monoInterpFields sig d w g wd (mono wd) es fields
                            ih' = futureFields w es wd ih
                            v = wrapCS cast e'
                            forced = forceDataCon sig gt d args' ws (worldNoCoer wd) cast e' j ts' ord xs' kos' es' dt cv'
                            related = MkMuData j ts' ord xs' kos' es' cs at (wrapOpenCon cast e' cv') fields'
                         in eval w gt j ts' ord xs' kos' es' cs wd at fields' ih' (Is v) dt forced related
        )

-- | The field hypotheses retain their original structural provenance.
type OpenDataView :: Sig -> RoleTable -> Nat -> List Ty -> List (List Entry -> Expr -> Type) -> List (List PosCode) -> (Wk -> List Entry -> Expr -> Type) -> Wk -> List Entry -> Expr -> Type
data OpenDataView sig rt d args env codes p w gt v where
    ODVConstructor ::
        foreach (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (cs :: List PosCode) ->
        Lookup codes j cs ->
        InterpFieldsO sig env (MuDataO sig rt d env codes) cs gt es ->
        All2 (DirectIH (CastIH sig gt (tConApp d (wkTysAt w Zero args)) (p w gt))) cs es ->
        HasType sig gt v (tConApp d (wkTysAt w Zero args)) ->
        ForcedFields sig gt d v j ord es ->
        MuDataO sig rt d env codes gt v ->
        OpenDataView sig rt d args env codes p w gt v

-- | Delay forcing until the consumer demands the view's constructor fields.
futureDataView ::
    foreach (sig :: Sig) (g :: List Entry) (d :: Nat) (args :: List Ty) ->
    WfSig sig ->
    FutureEnv sig env g ->
    forall e.
    foreach (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (cs :: List PosCode) ->
    Lookup codes j cs ->
    ConValO sig d g e j ts ord xs kos es ->
    InterpFieldsO sig env (MuDataO sig rt d env codes) cs g es ->
    All2 (DirectIH (FutureCastIH sig g (tConApp d args) p)) cs es ->
    FutureCastIH sig g (tConApp d args) (OpenDataView sig rt d args env codes p) e
futureDataView sig g d args ws mono =
    atFutureConstructor
        sig
        g
        d
        args
        ws
        mono
        (\_ _ j ts ord xs kos es cs _ pos fields ih _ dt forced related -> ODVConstructor j ts ord xs kos es cs pos fields ih dt forced related)

-- | Weakening acts on the cast annotation too.
wkCastStack :: Wk -> CastStack -> CastStack
wkCastStack _ CSNone = CSNone
wkCastStack w (CSNom c) = CSNom (wkCoAt w Zero c)
wkCastStack w (CSRep c) = CSRep (wkRCoAt w Zero c)

-- | Weakening commutes with the pending cast around the scrutinee.
wkWrapCS :: foreach (w :: Wk) (c :: CastStack) (v :: Expr) -> wkEAt w Zero (wrapCS c v) :~: wrapCS (wkCastStack w c) (wkEAt w Zero v)
wkWrapCS _ CSNone _ = Refl
wkWrapCS w (CSNom c) v = wkEAtCast @Zero @v @c w
wkWrapCS w (CSRep c) v = wkEAtCastR @Zero @v @c w

-- | A further world can reuse the hypothesis of the original scrutinee.
laterInputO ::
    foreach (sig :: Sig) (g :: List Entry) (t :: Ty) (v :: Expr) (c :: CastStack) ->
    World sig w1 first g ->
    World sig w2 final first ->
    HasType sig first (wrapCS c (wkEAt w1 Zero v)) (wkTyAt w1 Zero t) ->
    FutureCastIH sig g t leaf v ->
    leaf (compWk w2 w1) final (wkEAt w2 Zero (wrapCS c (wkEAt w1 Zero v)))
laterInputO sig g t v c initial later dt (FutureCastIH run) =
    case worldWk initial of
        Is w1 -> case worldTarget g initial of
            Is first -> case worldWk later of
                Is w2 -> case wkWrapCS w2 c (wkEAt w1 Zero v) of
                    Refl -> case wkCompE w2 w1 Zero v of
                        Refl -> case wkCompTy w2 w1 Zero t of
                            Refl ->
                                run
                                    (worldComp later initial)
                                    (Is v)
                                    (Is (wkCastStack w2 c))
                                    (hasTypeWkOk sig w2 first (wrapCS c (wkEAt w1 Zero v)) (worldOk later) dt)

-- | Building the curried call only consumes the constructor at the final world.
type BuildTrailCall :: Sig -> List Entry -> Ty -> (Wk -> List Entry -> Expr -> Type) -> (Wk -> List Entry -> Expr -> Type) -> Type
type BuildTrailCall sig g t leaf p =
    forall w first v.
    World sig w first g ->
    Is v ->
    HasType sig first v (wkTyAt w Zero t) ->
    ( forall w2 final.
      World sig w2 final first ->
      leaf (compWk w2 w) final (wkEAt w2 Zero v)
    ) ->
    p w first v

-- | Lift a final-world constructor or neutral premise through the argument telescope.
liftTrailFuture ::
    foreach (sig :: Sig) (g :: List Entry) (t :: Ty) ->
    BuildTrailCall sig g t leaf p ->
    FutureCastIH sig g t leaf e ->
    FutureCastIH sig g t p e
liftTrailFuture sig g t build delayed =
    FutureCastIH
        ( \wd (Is e) (Is cast) dt -> case worldWk wd of
            Is w ->
                build
                    wd
                    (Is (wrapCS cast (wkEAt w Zero e)))
                    dt
                    (\next -> laterInputO sig g t e cast wd next dt delayed)
        )

-- | A neutral scrutinee remains neutral in each later argument world.
type OpenNeutralView :: Sig -> Wk -> List Entry -> Expr -> Type
newtype OpenNeutralView sig w gt v = OpenNeutralView (NeReach sig gt v)

-- | The smaller witnesses are from the original values, even after weakening.
inductTrailDataO ::
    foreach (sig :: Sig) (g :: List Entry) (d :: Nat) (args :: List Ty) ->
    WfSig sig ->
    FutureEnv sig env g ->
    BuildTrailCall sig g (tConApp d args) (OpenDataView sig rt d args env codes p) p ->
    BuildTrailCall sig g (tConApp d args) (OpenNeutralView sig) p ->
    MuDataO sig rt d env codes g e ->
    FutureCastIH sig g (tConApp d args) p e
inductTrailDataO sig g d args ws mono build neutral =
    inductDataO
        ( \j ts ord xs kos es cs at cv fields ih ->
            liftTrailFuture sig g (tConApp d args) build (futureDataView sig g d args ws mono j ts ord xs kos es cs at cv fields ih)
        )
        (\nv -> liftTrailFuture sig g (tConApp d args) neutral (futureNeutral sig g (\_ _ _ nr -> OpenNeutralView nr) nv))
