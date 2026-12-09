{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Monotonicity of the open relation of Slice 13b-3 (step 13b-3b): each
predicate is stable under a 'World'.

See Note [Monotonicity of the open relation].
-}
module DHCore.Dep.Logical.Open.Mono (
    monoNeVal,
    monoMatchVal,
    monoMultVal,
    monoPrimVal,
    monoArrVal,
    monoRedArr,
    monoBoxVal,
    monoRedBox,
    monoCoArrVal,
    monoRedCoArr,
    monoCoArrRVal,
    monoRedCoArrR,
    monoConVal,
    monoMuData,
    monoInterpFields,
    monoInterpPos,
    monoRed0,
    monoAtRed0List,
    monoBareArrVal,
    monoRed1,
    skelWkRuntime,
) where

import DHCore.Dep.Logical.Neutral (NeVal (..), neWkOk)
import DHCore.Dep.Logical.Open.Relation
import DHCore.Dep.Logical.Skeleton (SkelTy (..), declBases (..), instOpenSkels (..), skel0 (..))
import DHCore.Dep.Logical.Typing (Level (..), LogicalKind, LogicalRuntimeType (..))
import DHCore.Dep.Logical.Wk (
    Wk (..),
    wkCoAt (..),
    wkCompE,
    wkCompTy,
    wkEAt (..),
    wkEsAt (..),
    wkRArgsAt (..),
    wkRCoAt (..),
    wkTyAt (..),
    wkTysAt (..),
 )
import DHCore.Dep.Logical.WkCommute (
    wkEAtCast,
    wkEAtCastR,
    wkEAtCoLam,
    wkEAtCoLamR,
    wkEAtCon,
    wkEAtLam,
    wkEAtLamR,
    wkEAtLit,
    wkEAtMatch,
    wkEAtMultMany,
    wkEAtMultMul,
    wkEAtMultOne,
    wkEAtTLam,
    wkEsAtCons,
    wkEsAtNil,
    wkKindAtTy,
    wkKindAtType,
    wkTyAtAll,
    wkTyAtArr,
    wkTyAtCoArr,
    wkTyAtCoArrR,
    wkTyAtPi,
    wkTyAtPrim,
 )
import DHCore.Dep.Logical.WkInst (skelWkOk)
import DHCore.Dep.Logical.WkStep (nonCastWkOk, readyWkAt, stepsWkOk)
import DHCore.Dep.Logical.WkTyping (logicalKindWkOk, logicalRuntimeWkOk)
import DHCore.Dep.Sig
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Monotonicity of the open relation]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Each lemma takes a 'World' @w@ from @g@ to @g'@ and a witness at @g@ for
@e@. It gives the witness at @g'@ for @wkEAt w Zero e@. The lemmas
retain the context and the expression, because 'stepsWkOk' and
'nonCastWkOk' retain them.

  * A trace weakens by 'stepsWkOk' or 'nonCastWkOk'. Then a commutation
    of "DHCore.Dep.Logical.WkCommute" moves the weakening into the value.
  * A Kripke field composes the worlds ('worldComp'). 'wkCompE' and
    'wkCompTy' rewrite the weakened lambda and the result type. The field
    does not recurse into the parameters @pa@ and @pb@.
  * 'monoMuData', 'monoInterpFields' and 'monoInterpPos' recurse through
    'IPSelf'. The callback gives the monotonicity of the predicates of the
    environment, as in 'monoMuDataK' of "DHCore.Dep.Logical.KripkeProbe".
  * 'monoRed1' at 'R1Base' and the domain of 'R1Arr' and 'R1Pi' use
    'skelWkOk': the skeleton of a weakened type is the skeleton of the
    type. It needs 'NoTypeVarCtx' of the target of the world.
-}

-- | Monotonicity of a 'NeVal'.
monoNeVal ::
    forall {g'}.
    foreach (sig :: Sig) (w :: Wk) (g :: List Entry) (e :: Expr) ->
    World sig w g' g ->
    NeVal sig g e ->
    NeVal sig g' (wkEAt w Zero e)
monoNeVal sig w g e wd (NVBase n ne ncs) =
    NVBase (wkEAt w Zero n) (neWkOk w g (worldOk wd) ne) (nonCastWkOk sig w g e (worldOk wd) ncs)
monoNeVal sig w g e wd (NVNom e0 c0 nv ncs) = case wkEAtCast @Zero @e0 @c0 w of
    Refl -> NVNom (wkEAt w Zero e0) (wkCoAt w Zero c0) (monoNeVal sig w g e0 wd nv) (nonCastWkOk sig w g e (worldOk wd) ncs)
monoNeVal sig w g e wd (NVRep e0 r0 nv ncs) = case wkEAtCastR @Zero @e0 @r0 w of
    Refl -> NVRep (wkEAt w Zero e0) (wkRCoAt w Zero r0) (monoNeVal sig w g e0 wd nv) (nonCastWkOk sig w g e (worldOk wd) ncs)

-- | Monotonicity of 'MatchValO'.
monoMatchVal ::
    forall {g'}.
    foreach (sig :: Sig) (w :: Wk) (g :: List Entry) (e :: Expr) ->
    World sig w g' g ->
    MatchValO sig g e ->
    MatchValO sig g' (wkEAt w Zero e)
monoMatchVal sig w g e wd (MVBare im@(Is m) st) = case wkEAtMatch @Zero @m w of
    Refl -> MVBare im (stepsWkOk sig w g e (worldOk wd) st)
monoMatchVal sig w g e wd (MVCast im@(Is m) (Is r0) st) = case wkEAtCastR @Zero @(EMatch m) @r0 w of
    Refl -> case wkEAtMatch @Zero @m w of
        Refl -> MVCast im (Is (wkRCoAt w Zero r0)) (stepsWkOk sig w g e (worldOk wd) st)
monoMatchVal sig w g e wd (MVNe nv) = MVNe (monoNeVal sig w g e wd nv)

-- | Monotonicity of 'MultValO'.
monoMultVal ::
    forall {g'}.
    foreach (sig :: Sig) (w :: Wk) (g :: List Entry) (e :: Expr) ->
    World sig w g' g ->
    MultValO sig g e ->
    MultValO sig g' (wkEAt w Zero e)
monoMultVal sig w g e wd (MLVOneBare st) = case wkEAtMultOne @Zero w of
    Refl -> MLVOneBare (stepsWkOk sig w g e (worldOk wd) st)
monoMultVal sig w g e wd (MLVOneCast (Is r0) st) = case wkEAtCastR @Zero @EMultOne @r0 w of
    Refl -> case wkEAtMultOne @Zero w of
        Refl -> MLVOneCast (Is (wkRCoAt w Zero r0)) (stepsWkOk sig w g e (worldOk wd) st)
monoMultVal sig w g e wd (MLVManyBare st) = case wkEAtMultMany @Zero w of
    Refl -> MLVManyBare (stepsWkOk sig w g e (worldOk wd) st)
monoMultVal sig w g e wd (MLVManyCast (Is r0) st) = case wkEAtCastR @Zero @EMultMany @r0 w of
    Refl -> case wkEAtMultMany @Zero w of
        Refl -> MLVManyCast (Is (wkRCoAt w Zero r0)) (stepsWkOk sig w g e (worldOk wd) st)
monoMultVal sig w g e wd (MLVMulBare (Is p) (Is q) st) = case wkEAtMultMul @Zero @p @q w of
    Refl -> MLVMulBare (Is (wkEAt w Zero p)) (Is (wkEAt w Zero q)) (stepsWkOk sig w g e (worldOk wd) st)
monoMultVal sig w g e wd (MLVMulCast (Is p) (Is q) (Is r0) st) = case wkEAtCastR @Zero @(EMultMul p q) @r0 w of
    Refl -> case wkEAtMultMul @Zero @p @q w of
        Refl -> MLVMulCast (Is (wkEAt w Zero p)) (Is (wkEAt w Zero q)) (Is (wkRCoAt w Zero r0)) (stepsWkOk sig w g e (worldOk wd) st)
monoMultVal sig w g e wd (MLVNe nv) = MLVNe (monoNeVal sig w g e wd nv)

-- | Monotonicity of 'PrimValO'.
monoPrimVal ::
    forall {g'} {p}.
    foreach (sig :: Sig) (w :: Wk) (g :: List Entry) (e :: Expr) ->
    World sig w g' g ->
    PrimValO sig p g e ->
    PrimValO sig p g' (wkEAt w Zero e)
monoPrimVal sig w g e wd (PVBare il@(Is l) eq st) = case wkEAtLit @Zero @l w of
    Refl -> PVBare il eq (stepsWkOk sig w g e (worldOk wd) st)
monoPrimVal sig w g e wd (PVCast il@(Is l) (Is r0) eq st) = case wkEAtCastR @Zero @(ELit l) @r0 w of
    Refl -> case wkEAtLit @Zero @l w of
        Refl -> PVCast il (Is (wkRCoAt w Zero r0)) eq (stepsWkOk sig w g e (worldOk wd) st)
monoPrimVal sig w g e wd (PVNe nv) = PVNe (monoNeVal sig w g e wd nv)

-- | Monotonicity of 'ArrValO'.
monoArrVal ::
    forall {g'} {lam}.
    foreach (sig :: Sig) (w :: Wk) (g :: List Entry) (e :: Expr) ->
    World sig w g' g ->
    ArrValO sig g e lam ->
    ArrValO sig g' (wkEAt w Zero e) (wkEAt w Zero lam)
monoArrVal sig w g e wd (AVBareLam itm@(Is tm) (Is mp) (Is a) (Is b) st) = case wkEAtLam @Zero @tm @mp @a @b w of
    Refl -> AVBareLam itm (Is (wkTyAt w Zero mp)) (Is (wkTyAt w Zero a)) (Is (wkEAt w (Succ Zero) b)) (stepsWkOk sig w g e (worldOk wd) st)
monoArrVal sig w g e wd (AVBareLamR itm@(Is tm) ivis@(Is vis) (Is mp) (Is a) (Is b) st) = case wkEAtLamR @Zero @tm @vis @mp @a @b w of
    Refl -> AVBareLamR itm ivis (Is (wkTyAt w Zero mp)) (Is (wkTyAt w Zero a)) (Is (wkEAt w (Succ Zero) b)) (stepsWkOk sig w g e (worldOk wd) st)
monoArrVal sig w g e wd (AVCastLam itm@(Is tm) (Is mp) (Is a) (Is b) (Is r0) st) =
    case wkEAtCastR @Zero @(ELam tm mp a b) @r0 w of
        Refl -> case wkEAtLam @Zero @tm @mp @a @b w of
            Refl ->
                AVCastLam
                    itm
                    (Is (wkTyAt w Zero mp))
                    (Is (wkTyAt w Zero a))
                    (Is (wkEAt w (Succ Zero) b))
                    (Is (wkRCoAt w Zero r0))
                    (stepsWkOk sig w g e (worldOk wd) st)
monoArrVal sig w g e wd (AVCastLamR itm@(Is tm) ivis@(Is vis) (Is mp) (Is a) (Is b) (Is r0) st) =
    case wkEAtCastR @Zero @(ELamR tm vis mp a b) @r0 w of
        Refl -> case wkEAtLamR @Zero @tm @vis @mp @a @b w of
            Refl ->
                AVCastLamR
                    itm
                    ivis
                    (Is (wkTyAt w Zero mp))
                    (Is (wkTyAt w Zero a))
                    (Is (wkEAt w (Succ Zero) b))
                    (Is (wkRCoAt w Zero r0))
                    (stepsWkOk sig w g e (worldOk wd) st)

-- | Monotonicity of 'RedArrO'. The Kripke field composes the worlds. See Note [Monotonicity of the open relation].
monoRedArr ::
    forall {g1} {pa} {pb}.
    foreach (sig :: Sig) (w2 :: Wk) (g :: List Entry) (e :: Expr) ->
    World sig w2 g1 g ->
    RedArrO sig pa pb g e ->
    RedArrO sig pa pb g1 (wkEAt w2 Zero e)
monoRedArr sig w2 g e wd2 (RedArrO (Is lam) av fn) =
    RedArrO
        (Is (wkEAt w2 Zero lam))
        (monoArrVal sig w2 g e wd2 av)
        ( \wd1 iu d pu -> case worldWk wd1 of
            Is w1 -> case wkCompE w1 w2 Zero lam of
                Refl -> fn (worldComp wd1 wd2) iu d pu
        )
monoRedArr sig w2 g e wd2 (RANe nv) = RANe (monoNeVal sig w2 g e wd2 nv)

-- | Monotonicity of 'BoxValO'.
monoBoxVal ::
    forall {g'} {lam}.
    foreach (sig :: Sig) (w :: Wk) (g :: List Entry) (e :: Expr) ->
    World sig w g' g ->
    BoxValO sig g e lam ->
    BoxValO sig g' (wkEAt w Zero e) (wkEAt w Zero lam)
monoBoxVal sig w g e wd (BVBare itm@(Is tm) (Is a) (Is b) st) = case wkEAtTLam @Zero @tm @(KTy a) @b w of
    Refl -> case wkKindAtTy @Zero @a w of
        Refl -> BVBare itm (Is (wkTyAt w Zero a)) (Is (wkEAt w (Succ Zero) b)) (stepsWkOk sig w g e (worldOk wd) st)
monoBoxVal sig w g e wd (BVCast itm@(Is tm) (Is a) (Is b) (Is r0) st) = case wkEAtCastR @Zero @(ETLam tm (KTy a) b) @r0 w of
    Refl -> case wkEAtTLam @Zero @tm @(KTy a) @b w of
        Refl -> case wkKindAtTy @Zero @a w of
            Refl -> BVCast itm (Is (wkTyAt w Zero a)) (Is (wkEAt w (Succ Zero) b)) (Is (wkRCoAt w Zero r0)) (stepsWkOk sig w g e (worldOk wd) st)

-- | Monotonicity of 'RedBoxO'.
monoRedBox ::
    forall {g1} {pb}.
    foreach (sig :: Sig) (w2 :: Wk) (g :: List Entry) (e :: Expr) ->
    World sig w2 g1 g ->
    RedBoxO sig pb g e ->
    RedBoxO sig pb g1 (wkEAt w2 Zero e)
monoRedBox sig w2 g e wd2 (RedBoxO (Is lam) bv fn) =
    RedBoxO
        (Is (wkEAt w2 Zero lam))
        (monoBoxVal sig w2 g e wd2 bv)
        ( \wd1 it d -> case worldWk wd1 of
            Is w1 -> case wkCompE w1 w2 Zero lam of
                Refl -> fn (worldComp wd1 wd2) it d
        )
monoRedBox sig w2 g e wd2 (RBNe nv) = RBNe (monoNeVal sig w2 g e wd2 nv)

-- | Monotonicity of 'CoArrValO'.
monoCoArrVal ::
    forall {g'} {lam}.
    foreach (sig :: Sig) (w :: Wk) (g :: List Entry) (e :: Expr) ->
    World sig w g' g ->
    CoArrValO sig g e lam ->
    CoArrValO sig g' (wkEAt w Zero e) (wkEAt w Zero lam)
monoCoArrVal sig w g e wd (CAVBare (Is t1) (Is t2) (Is b) st) = case wkEAtCoLam @Zero @t1 @t2 @b w of
    Refl -> CAVBare (Is (wkTyAt w Zero t1)) (Is (wkTyAt w Zero t2)) (Is (wkEAt w (Succ Zero) b)) (stepsWkOk sig w g e (worldOk wd) st)
monoCoArrVal sig w g e wd (CAVCast (Is t1) (Is t2) (Is b) (Is r0) st) = case wkEAtCastR @Zero @(ECoLam t1 t2 b) @r0 w of
    Refl -> case wkEAtCoLam @Zero @t1 @t2 @b w of
        Refl ->
            CAVCast (Is (wkTyAt w Zero t1)) (Is (wkTyAt w Zero t2)) (Is (wkEAt w (Succ Zero) b)) (Is (wkRCoAt w Zero r0)) (stepsWkOk sig w g e (worldOk wd) st)

-- | Monotonicity of 'RedCoArrO'.
monoRedCoArr ::
    forall {g1} {pb}.
    foreach (sig :: Sig) (w2 :: Wk) (g :: List Entry) (e :: Expr) ->
    World sig w2 g1 g ->
    RedCoArrO sig pb g e ->
    RedCoArrO sig pb g1 (wkEAt w2 Zero e)
monoRedCoArr sig w2 g e wd2 (RedCoArrO (Is lam) cv fn) =
    RedCoArrO
        (Is (wkEAt w2 Zero lam))
        (monoCoArrVal sig w2 g e wd2 cv)
        ( \wd1 ic d -> case worldWk wd1 of
            Is w1 -> case wkCompE w1 w2 Zero lam of
                Refl -> fn (worldComp wd1 wd2) ic d
        )
monoRedCoArr sig w2 g e wd2 (RCNe nv) = RCNe (monoNeVal sig w2 g e wd2 nv)

-- | Monotonicity of 'CoArrRValO'.
monoCoArrRVal ::
    forall {g'} {lam}.
    foreach (sig :: Sig) (w :: Wk) (g :: List Entry) (e :: Expr) ->
    World sig w g' g ->
    CoArrRValO sig g e lam ->
    CoArrRValO sig g' (wkEAt w Zero e) (wkEAt w Zero lam)
monoCoArrRVal sig w g e wd (CARBare (Is t1) (Is t2) (Is b) st) = case wkEAtCoLamR @Zero @t1 @t2 @b w of
    Refl -> CARBare (Is (wkTyAt w Zero t1)) (Is (wkTyAt w Zero t2)) (Is (wkEAt w (Succ Zero) b)) (stepsWkOk sig w g e (worldOk wd) st)
monoCoArrRVal sig w g e wd (CARCast (Is t1) (Is t2) (Is b) (Is r0) st) = case wkEAtCastR @Zero @(ECoLamR t1 t2 b) @r0 w of
    Refl -> case wkEAtCoLamR @Zero @t1 @t2 @b w of
        Refl ->
            CARCast (Is (wkTyAt w Zero t1)) (Is (wkTyAt w Zero t2)) (Is (wkEAt w (Succ Zero) b)) (Is (wkRCoAt w Zero r0)) (stepsWkOk sig w g e (worldOk wd) st)

-- | Monotonicity of 'RedCoArrRO'.
monoRedCoArrR ::
    forall {g1} {pb}.
    foreach (sig :: Sig) (w2 :: Wk) (g :: List Entry) (e :: Expr) ->
    World sig w2 g1 g ->
    RedCoArrRO sig pb g e ->
    RedCoArrRO sig pb g1 (wkEAt w2 Zero e)
monoRedCoArrR sig w2 g e wd2 (RedCoArrRO (Is lam) cv fn) =
    RedCoArrRO
        (Is (wkEAt w2 Zero lam))
        (monoCoArrRVal sig w2 g e wd2 cv)
        ( \wd1 ic d -> case worldWk wd1 of
            Is w1 -> case wkCompE w1 w2 Zero lam of
                Refl -> fn (worldComp wd1 wd2) ic d
        )
monoRedCoArrR sig w2 g e wd2 (RCRNe nv) = RCRNe (monoNeVal sig w2 g e wd2 nv)

-- | Monotonicity of 'ConValO'.
monoConVal ::
    forall {g'} d j ts ord xs kos.
    foreach (sig :: Sig) (w :: Wk) (g :: List Entry) (e :: Expr) (es :: List Expr) ->
    World sig w g' g ->
    ConValO sig d g e j ts ord xs kos es ->
    ConValO sig d g' (wkEAt w Zero e) j (wkTysAt w Zero ts) ord (wkTysAt w Zero xs) (wkRArgsAt w Zero kos) (wkEsAt w Zero es)
monoConVal sig w g e es wd (CVBare ncs rdy) = case wkEAtCon @Zero @d @j @ts @ord @xs @kos @es w of
    Refl -> CVBare (nonCastWkOk sig w g e (worldOk wd) ncs) (readyWkAt w Zero es rdy)
monoConVal sig w g e es wd (CVNom e0 c0 cv0 ncs) = case wkEAtCast @Zero @e0 @c0 w of
    Refl ->
        CVNom
            (wkEAt w Zero e0)
            (wkCoAt w Zero c0)
            (monoConVal @d @j @ts @ord @xs @kos sig w g e0 es wd cv0)
            (nonCastWkOk sig w g e (worldOk wd) ncs)
monoConVal sig w g e es wd (CVRep e0 r0 cv0 ncs) = case wkEAtCastR @Zero @e0 @r0 w of
    Refl ->
        CVRep
            (wkEAt w Zero e0)
            (wkRCoAt w Zero r0)
            (monoConVal @d @j @ts @ord @xs @kos sig w g e0 es wd cv0)
            (nonCastWkOk sig w g e (worldOk wd) ncs)

{- | Monotonicity of 'MuDataO'. The recursion goes through 'IPSelf'. The
callback gives the monotonicity of the predicates of the environment.
-}
monoMuData ::
    forall {g'} {rt} {env} {codes}.
    foreach (sig :: Sig) (d :: Nat) (w :: Wk) (g :: List Entry) (e :: Expr) ->
    World sig w g' g ->
    (forall (n :: Nat) (e0 :: Expr). Is n -> Is e0 -> AtO sig env n g e0 -> AtO sig env n g' (wkEAt w Zero e0)) ->
    MuDataO sig rt d env codes g e ->
    MuDataO sig rt d env codes g' (wkEAt w Zero e)
monoMuData sig d w g e wd mono (MkMuData j ts ord xs kos es conCodes lc cv ifs) =
    MkMuData
        j
        (wkTysAt w Zero ts)
        ord
        (wkTysAt w Zero xs)
        (wkRArgsAt w Zero kos)
        (wkEsAt w Zero es)
        conCodes
        lc
        (monoConVal sig w g e es wd cv)
        (monoInterpFields sig d w g wd mono es ifs)
monoMuData sig _ w g e wd _ (MuNe nv) = MuNe (monoNeVal sig w g e wd nv)

-- | Monotonicity of the fields of a 'MuDataO' constructor.
monoInterpFields ::
    forall {g'} {rt} {env} {codes} {cs}.
    foreach (sig :: Sig) (d :: Nat) (w :: Wk) (g :: List Entry) ->
    World sig w g' g ->
    (forall (n :: Nat) (e0 :: Expr). Is n -> Is e0 -> AtO sig env n g e0 -> AtO sig env n g' (wkEAt w Zero e0)) ->
    foreach (es :: List Expr) ->
    InterpFieldsO sig env (MuDataO sig rt d env codes) cs g es ->
    InterpFieldsO sig env (MuDataO sig rt d env codes) cs g' (wkEsAt w Zero es)
monoInterpFields _ _ w _ _ _ [] IFNil = case wkEsAtNil @Zero w of Refl -> IFNil
monoInterpFields sig d w g wd mono (e : es) (IFCons p ps) =
    case wkEsAtCons @Zero @e @es w of
        Refl -> IFCons (monoInterpPos sig d w g e wd mono p) (monoInterpFields sig d w g wd mono es ps)

-- | Monotonicity of one field of a 'MuDataO' constructor.
monoInterpPos ::
    forall {g'} {rt} {env} {codes} {code}.
    foreach (sig :: Sig) (d :: Nat) (w :: Wk) (g :: List Entry) (e :: Expr) ->
    World sig w g' g ->
    (forall (n :: Nat) (e0 :: Expr). Is n -> Is e0 -> AtO sig env n g e0 -> AtO sig env n g' (wkEAt w Zero e0)) ->
    InterpPosO sig env (MuDataO sig rt d env codes) code g e ->
    InterpPosO sig env (MuDataO sig rt d env codes) code g' (wkEAt w Zero e)
monoInterpPos _ _ _ _ e _ mono (IPBase n x) = IPBase n (mono n (Is e) x)
monoInterpPos sig d w g e wd mono (IPSelf mu) = IPSelf (monoMuData sig d w g e wd mono mu)
monoInterpPos sig _ w g e wd _ (IPArr r) = IPArr (monoRedArr sig w g e wd r)
monoInterpPos sig _ w g e wd _ (IPBox r) = IPBox (monoRedBox sig w g e wd r)
monoInterpPos sig _ w g e wd _ (IPCoArr r) = IPCoArr (monoRedCoArr sig w g e wd r)
monoInterpPos sig _ w g e wd _ (IPCoArrR r) = IPCoArrR (monoRedCoArrR sig w g e wd r)

{- | Monotonicity of 'Red0O'. The case 'SKCon' calls 'monoMuData' with a
callback on the instantiated base skeletons, which are not subterms of
the skeleton.
-}
monoRed0 ::
    forall {g'}.
    foreach (sig :: Sig) (rt :: RoleTable) (s :: SkelTy) (w :: Wk) (g :: List Entry) (e :: Expr) ->
    World sig w g' g ->
    Red0O sig rt s g e ->
    Red0O sig rt s g' (wkEAt w Zero e)
monoRed0 sig _ SKMatch w g e wd r = monoMatchVal sig w g e wd r
monoRed0 sig _ SKMult w g e wd r = monoMultVal sig w g e wd r
monoRed0 sig _ (SKPrim _) w g e wd r = monoPrimVal sig w g e wd r
monoRed0 sig _ (SKArr _ _) w g e wd r = monoRedArr sig w g e wd r
monoRed0 sig _ (SKBox _) w g e wd r = monoRedBox sig w g e wd r
monoRed0 sig _ (SKCoArr _) w g e wd r = monoRedCoArr sig w g e wd r
monoRed0 sig _ (SKCoArrR _) w g e wd r = monoRedCoArrR sig w g e wd r
monoRed0 sig rt (SKCon d args) w g e wd r =
    monoMuData
        sig
        d
        w
        g
        e
        wd
        (\(Is n) (Is e0) x -> monoAtRed0List sig rt (instOpenSkels args (declBases sig rt d)) n w g e0 wd x)
        r

-- | Monotonicity of one predicate of 'Red0ListO'.
monoAtRed0List ::
    forall {g'}.
    foreach (sig :: Sig) (rt :: RoleTable) (ss :: List SkelTy) (n :: Nat) (w :: Wk) (g :: List Entry) (e :: Expr) ->
    World sig w g' g ->
    AtO sig (Red0ListO sig rt ss) n g e ->
    AtO sig (Red0ListO sig rt ss) n g' (wkEAt w Zero e)
monoAtRed0List sig _ [] _ w g e wd r = monoMatchVal sig w g e wd r
monoAtRed0List sig rt (s : _) Zero w g e wd r = monoRed0 sig rt s w g e wd r
monoAtRed0List sig rt (_ : ss) (Succ n) w g e wd r = monoAtRed0List sig rt ss n w g e wd r

-- | Monotonicity of 'BareArrValO'.
monoBareArrVal ::
    forall {g'} {lam}.
    foreach (sig :: Sig) (w :: Wk) (g :: List Entry) (e :: Expr) ->
    World sig w g' g ->
    BareArrValO sig g e lam ->
    BareArrValO sig g' (wkEAt w Zero e) (wkEAt w Zero lam)
monoBareArrVal sig w g e wd (BAVLam itm@(Is tm) (Is mp) (Is a) (Is b) st) = case wkEAtLam @Zero @tm @mp @a @b w of
    Refl -> BAVLam itm (Is (wkTyAt w Zero mp)) (Is (wkTyAt w Zero a)) (Is (wkEAt w (Succ Zero) b)) (stepsWkOk sig w g e (worldOk wd) st)
monoBareArrVal sig w g e wd (BAVLamR itm@(Is tm) ivis@(Is vis) (Is mp) (Is a) (Is b) st) = case wkEAtLamR @Zero @tm @vis @mp @a @b w of
    Refl -> BAVLamR itm ivis (Is (wkTyAt w Zero mp)) (Is (wkTyAt w Zero a)) (Is (wkEAt w (Succ Zero) b)) (stepsWkOk sig w g e (worldOk wd) st)

-- | The skeleton of a weakened runtime type is the skeleton of the type.
skelWkRuntime ::
    forall {g'}.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (w :: Wk) (g :: List Entry) (t :: Ty) ->
    World sig w g' g ->
    LogicalRuntimeType sig g L0 t ->
    skel0 sig rt (wkTyAt w Zero t) :~: skel0 sig rt t
skelWkRuntime sig rt rsig w g t wd (LLiftedResult kt) = skelWkOk sig rt rsig w g t (worldOk wd) (worldNoTypeVar wd) kt
skelWkRuntime _ _ _ w _ (TPrim p) _ LPrimitiveResult = case wkTyAtPrim @Zero @p w of Refl -> Refl

-- | The skeleton of a weakened type of kind 'KType' is the skeleton of the type.
skelWkKind ::
    forall {g'}.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (w :: Wk) (g :: List Entry) (t :: Ty) ->
    World sig w g' g ->
    LogicalKind sig g L0 t KType ->
    skel0 sig rt (wkTyAt w Zero t) :~: skel0 sig rt t
skelWkKind sig rt rsig w g t wd kt = skelWkOk sig rt rsig w g t (worldOk wd) (worldNoTypeVar wd) kt

{- | Monotonicity of 'Red1O'. Each Kripke field composes the worlds. See
Note [Monotonicity of the open relation].
-}
monoRed1 ::
    forall {g1}.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (t :: Ty) (w2 :: Wk) (g :: List Entry) (e :: Expr) ->
    World sig w2 g1 g ->
    Red1O sig rt t g e ->
    Red1O sig rt (wkTyAt w2 Zero t) g1 (wkEAt w2 Zero e)
monoRed1 sig rt rsig t w2 g e wd2 (R1Base lrt r0) = case skelWkRuntime sig rt rsig w2 g t wd2 lrt of
    Refl -> R1Base (logicalRuntimeWkOk sig w2 g t (worldOk wd2) lrt) (monoRed0 sig rt (skel0 sig rt t) w2 g e wd2 r0)
monoRed1 sig rt _ (TAll tm mf KType b) w2 g e wd2 (R1AllType itm (Is body) st fn) =
    case wkTyAtAll @Zero @tm @mf @KType @b w2 of
        Refl -> case wkKindAtType @Zero w2 of
            Refl -> case wkEAtTLam @Zero @tm @KType @body w2 of
                Refl ->
                    R1AllType
                        itm
                        (Is (wkEAt w2 (Succ Zero) body))
                        (stepsWkOk sig w2 g e (worldOk wd2) st)
                        ( \wd1 iu ku d -> case worldWk wd1 of
                            Is w1 -> case wkCompE w1 w2 Zero (ETLam tm KType body) of
                                Refl -> case wkCompTy w1 w2 (Succ Zero) b of
                                    Refl -> fn (worldComp wd1 wd2) iu ku d
                        )
monoRed1 sig rt _ (TAll tm mf (KTy a) b) w2 g e wd2 (R1AllIdx itm (Is body) st fn) =
    case wkTyAtAll @Zero @tm @mf @(KTy a) @b w2 of
        Refl -> case wkKindAtTy @Zero @a w2 of
            Refl -> case wkEAtTLam @Zero @tm @(KTy a) @body w2 of
                Refl ->
                    R1AllIdx
                        itm
                        (Is (wkEAt w2 (Succ Zero) body))
                        (stepsWkOk sig w2 g e (worldOk wd2) st)
                        ( \wd1 it kt d -> case worldWk wd1 of
                            Is w1 -> case wkCompE w1 w2 Zero (ETLam tm (KTy a) body) of
                                Refl -> case wkCompTy w1 w2 (Succ Zero) b of
                                    Refl -> case wkCompTy w1 w2 Zero a of
                                        Refl -> fn (worldComp wd1 wd2) it kt d
                        )
monoRed1 sig rt rsig (TArr tm mf mp a b) w2 g e wd2 (R1Arr (Is lam) bav ka fn) =
    case wkTyAtArr @Zero @tm @mf @mp @a @b w2 of
        Refl -> case skelWkKind sig rt rsig w2 g a wd2 ka of
            Refl -> case wkKindAtType @Zero w2 of
                Refl ->
                    R1Arr
                        (Is (wkEAt w2 Zero lam))
                        (monoBareArrVal sig w2 g e wd2 bav)
                        (logicalKindWkOk sig w2 g a (worldOk wd2) ka)
                        ( \wd1 iu d r0 -> case worldWk wd1 of
                            Is w1 -> case wkCompE w1 w2 Zero lam of
                                Refl -> case wkCompTy w1 w2 Zero b of
                                    Refl -> fn (worldComp wd1 wd2) iu d r0
                        )
monoRed1 sig rt rsig (TPi tm vis mp a b) w2 g e wd2 (R1Pi itm (Is body) st ka fn) =
    case wkTyAtPi @Zero @tm @vis @mp @a @b w2 of
        Refl -> case skelWkKind sig rt rsig w2 g a wd2 ka of
            Refl -> case wkKindAtType @Zero w2 of
                Refl -> case wkEAtLamR @Zero @tm @vis @mp @a @body w2 of
                    Refl ->
                        R1Pi
                            itm
                            (Is (wkEAt w2 (Succ Zero) body))
                            (stepsWkOk sig w2 g e (worldOk wd2) st)
                            (logicalKindWkOk sig w2 g a (worldOk wd2) ka)
                            ( \wd1 iu d r0 -> case worldWk wd1 of
                                Is w1 -> case wkCompE w1 w2 Zero (ELamR tm vis mp a body) of
                                    Refl -> case wkCompTy w1 w2 (Succ Zero) b of
                                        Refl -> fn (worldComp wd1 wd2) iu d r0
                            )
monoRed1 sig _ _ (TCoArr t1 t2 b) w2 g e wd2 (R1CoArr (Is body) st fn) =
    case wkTyAtCoArr @Zero @t1 @t2 @b w2 of
        Refl -> case wkEAtCoLam @Zero @t1 @t2 @body w2 of
            Refl ->
                R1CoArr
                    (Is (wkEAt w2 (Succ Zero) body))
                    (stepsWkOk sig w2 g e (worldOk wd2) st)
                    ( \wd1 ic hc d -> case worldWk wd1 of
                        Is w1 -> case wkCompE w1 w2 Zero (ECoLam t1 t2 body) of
                            Refl -> case wkCompTy w1 w2 (Succ Zero) b of
                                Refl -> case wkCompTy w1 w2 Zero t1 of
                                    Refl -> case wkCompTy w1 w2 Zero t2 of
                                        Refl -> fn (worldComp wd1 wd2) ic hc d
                    )
monoRed1 sig _ _ (TCoArrR t1 t2 b) w2 g e wd2 (R1CoArrR (Is body) st fn) =
    case wkTyAtCoArrR @Zero @t1 @t2 @b w2 of
        Refl -> case wkEAtCoLamR @Zero @t1 @t2 @body w2 of
            Refl ->
                R1CoArrR
                    (Is (wkEAt w2 (Succ Zero) body))
                    (stepsWkOk sig w2 g e (worldOk wd2) st)
                    ( \wd1 ic hc d -> case worldWk wd1 of
                        Is w1 -> case wkCompE w1 w2 Zero (ECoLamR t1 t2 body) of
                            Refl -> case wkCompTy w1 w2 (Succ Zero) b of
                                Refl -> case wkCompTy w1 w2 Zero t1 of
                                    Refl -> case wkCompTy w1 w2 Zero t2 of
                                        Refl -> fn (worldComp wd1 wd2) ic hc d
                    )
monoRed1 sig _ _ _ w2 g e wd2 (R1Ne nv) = R1Ne (monoNeVal sig w2 g e wd2 nv)
