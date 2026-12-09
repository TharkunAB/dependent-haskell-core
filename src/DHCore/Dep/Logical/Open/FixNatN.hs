{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The open reducibility of a fixed point of recursor shape with more
leading lambdas (PLAN.md, Slice 15, D1, step 1c).

See Note [Open recursor-shaped fixed points with more lambdas].
-}
module DHCore.Dep.Logical.Open.FixNatN (
    -- * List lemmas
    wkRArgAtK,
    wkSLApp,
    lenWkSL,
    actEAtPos,
    actEAtPosF,
    dropEF,
    dropTyF,
    dropPreTy,
    actNatCaseNO,
    natStepEqNO,

    -- * The open telescope relation
    TelRedO (..),
    NatZeroHypNO,
    NatSuccHypNO,
    NatLeafO (..),
    wkZeroTrace,
    wkSuccTrace,
    wkNatLeafO,
    natLeafRedO,
    natTelO,

    -- * The fixed point
    fixNatRedNO,
) where

import DHCore.Arith (LE (..), leRefl)
import DHCore.Dep.Context (Is (..))
import DHCore.Dep.Lemmas (substShiftE (..), substShiftTy (..), substSubstE (..))
import DHCore.Dep.Logical.FixNat (LamB (..), NatDecl, TelLeaf (..), appSL (..), lamsE (..), lamsLen (..), natCaseN (..), natCodes (..), natFixN (..), shiftLamBs (..), skArrs (..))
import DHCore.Dep.Logical.FixNatAct (actEAtFix, actReplAtTerm, actTyAtTCon)
import DHCore.Dep.Logical.NbE (DummyK, SubList (..), lenEntries (..), shiftEN (..), shiftRArgN (..))
import DHCore.Dep.Logical.Neutral (Ne (..), NeReach (..), NeVal (..), neWkOk (..))
import DHCore.Dep.Logical.Open.Elim (reflect0)
import DHCore.Dep.Logical.Open.FixNat (actTyAtConsShift, natIndO, wkTyAtTCon)
import DHCore.Dep.Logical.Open.Mono (monoRed0)
import DHCore.Dep.Logical.Open.Relation
import DHCore.Dep.Logical.Open.SemSub (wkActE, wkActTy, wkRArgAt (..), wkSL (..))
import DHCore.Dep.Logical.Open.Steps (CastStack (..), ncsTrans, stepsCaseScrut, wrapCS (..))
import DHCore.Dep.Logical.Skeleton (SkelTy (..))
import DHCore.Dep.Logical.SubAction (actEAt (..), actEShift, actTyAt (..), actTyShift, lenSL (..))
import DHCore.Dep.Logical.SubActionCompE (actESubst)
import DHCore.Dep.Logical.SubActionCon (actEAtApp, actEAtCase, actEAtLam, actEAtVarZero, actEsAtCons, actEsAtNil, actTyAtArr)
import DHCore.Dep.Logical.Wk (Wk (..), WkOk, wkEAt (..), wkRArgsAt (..), wkTyAt (..), wkTysAt (..))
import DHCore.Dep.Logical.WkCommute (wkEAtApp, wkEAtCon, wkEsAtCons, wkEsAtNil)
import DHCore.Dep.Logical.WkStep (stepsWkOk)
import DHCore.Dep.Logical.WkTyping (hasTypeWkOk)
import DHCore.Dep.Reflect (shiftReflect (..))
import DHCore.Dep.Sig
import DHCore.Dep.Step (Star (..), Step (..), StepsTo)
import DHCore.Dep.StrictFields (FieldsReady (..), LazySlot (..))
import DHCore.Dep.Syntax hiding (shiftEN)
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Nat.Dependent.Properties (plusSucc, plusZero)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Open recursor-shaped fixed points with more lambdas]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module is the open form of Note [Recursor-shaped fixed points with
more lambdas] in "DHCore.Dep.Logical.FixNat" (PLAN.md, Slice 15, D1, step
1c). 'fixNatRedNO' shows that the fixed point

    natFixN d a tm mp bs q r z tm2 mp2 a2 s

under the semantic list @sl@ at the context @gt@ is reducible at the
skeleton @SKArr (SKCon d []) (skArrs sks skB)@. Its premises are the
typing of the fixed point under @sl@ and the branch hypotheses
'NatZeroHypNO' and 'NatSuccHypNO'.

The branch hypotheses are the open forms of 'NatZeroHypN' and
'NatSuccHypN'. They hold at each world from @gt@ and for each related
scrutinee @u@. They give a 'TelRedO' at the list @u : sl@ (weakened). A
'TelRedO' is a 'TelRed' with worlds: each binder of the telescope takes a
world, and the list action replaces the closing list. At a leaf, the
branch is reducible under the extended list. For the step body @s@, the
leaf list is @i : p : sl'@: @p@ is the predecessor and @i@ is the
hypothesis @rec p@. The type of @i@ is a type @bty@ in the context of @s@
without @ih@, under the list @p : sl'@. 'fixNatRedNO' takes for @bty@ the
codomain @b@ shifted past @pred@, the telescope and @x@. This is the type
of @rec pred@, because the codomain @b@ is in the context of the fixed
point.

The rule of the logical fragment for the fixed point (D1 step 3) has
'FundIH' premises for @z@ and @s@. Step 3 owes the conversion from these
premises to 'TelRedO'. The conversion goes by induction on the telescope.
At each binder it extends the semantic substitution ('semSubExt') and
relates the skeleton of the annotation to the skeleton in @sks@. Step 3
also fixes the form of the annotations of the telescope.

The proof keeps each term in the form "list action on the syntax"
(action outermost). 'wkActE' moves a weakening into the action. Thus each
binder of the telescope, with its own world, has the same proof. This
differs from "DHCore.Dep.Logical.Open.FixNat", which pushes the action
into the components of 'natFix'.

The proof has these parts.

  * One 'SFix' step unfolds the fixed point. The unfolded lambda is the
    action of the list @F : sl@ on the lambda of the fixed point, where
    @F@ is the fixed point under @sl@ ('actEAtFix').
  * The Kripke field of the arrow goes to the world @g1@ and applies
    'natIndO' to the scrutinee.
  * 'natTelO' goes through the telescope (structural on the telescope).
    At each binder it takes the world of the Kripke field, moves the facts
    about the scrutinee to it ('wkNatLeafO'), and drops @F@ from the
    annotation ('dropTyF'). It does the work of 'lamsRed' and 'transTel'
    of the closed case in one recursion.
  * 'natLeafRedO' reduces the case at the leaf. At zero the case gives the
    zero branch ('dropEF'). At a successor it gives the step body with
    @rec p@ for @ih@ ('natStepEqNO'). At a neutral scrutinee the case is
    neutral ('NeCase'). 'natIndO' gives the typing and the relation of the
    neutral scrutinee, so the zero hypothesis gives the telescope for the
    neutral case.

The list lemmas are the action forms of 'atPosW', 'atPosF', 'fxDropE' and
'fxDropT'. The closed lemmas state 'closeEAt' with the fixed tail
@[w, f]@, so they do not apply to the action with the tail @sl@. The open
lemmas have the same proofs, with the action lemmas in place of the
closing lemmas.
-}

--------------------------------------------------------------------------------
-- List lemmas
--------------------------------------------------------------------------------

-- | A weakening fixes the dummy evidence.
wkRArgAtK :: foreach (w :: Wk) (c :: Nat) -> wkRArgAt w c DummyK :~: DummyK
wkRArgAtK WkId _ = Refl
wkRArgAtK (WkStep w) c = case wkRArgAtK w c of Refl -> Refl
wkRArgAtK (WkLift w) c = wkRArgAtK w (Succ c)

-- | 'wkSL' commutes with 'appSL'.
wkSLApp :: foreach (w :: Wk) (ys :: SubList) (rest :: SubList) -> wkSL w (appSL ys rest) :~: appSL (wkSL w ys) (wkSL w rest)
wkSLApp _ SLNil _ = Refl
wkSLApp w (SLCons _ _ ys) rest = case wkSLApp w ys rest of Refl -> Refl

-- | 'wkSL' keeps the length.
lenWkSL :: foreach (w :: Wk) (ys :: SubList) -> lenSL (wkSL w ys) :~: lenSL ys
lenWkSL _ SLNil = Refl
lenWkSL w (SLCons _ _ ys) = case lenWkSL w ys of Refl -> Refl

-- | The entry after the prefix @ys@. The action form of 'atPosW'.
actEAtPos :: foreach (n :: Nat) (ys :: SubList) (k :: RArg) (e :: Expr) (rest :: SubList) -> actEAt n Zero (appSL ys (SLCons k e rest)) (EVar (lenSL ys)) :~: e
actEAtPos n SLNil _ _ rest = case actEAtVarZero n Zero rest of Refl -> Refl
actEAtPos n (SLCons k0 e0 ys) k e rest =
    case actEShift Zero Zero n LEZero (appSL ys (SLCons k e rest)) (EVar (lenSL ys)) of
        Refl -> case actEAtPos n ys k e rest of
            Refl -> substShiftE Zero (cohEvidence k0 e0) e

-- | The entry @f@ after the prefix @ys@ and @w@. The action form of 'atPosF'.
actEAtPosF :: foreach (n :: Nat) (ys :: SubList) (w :: Expr) (f :: Expr) (rest :: SubList) -> actEAt n Zero (appSL ys (SLCons DummyK w (SLCons DummyK f rest))) (EVar (Succ (lenSL ys))) :~: f
actEAtPosF n SLNil w f rest =
    case actEShift Zero Zero n LEZero (SLCons (RANom (CoRefl unitBody)) f rest) (EVar Zero) of
        Refl -> case actEAtVarZero n Zero rest of
            Refl -> substShiftE Zero (cohEvidence (RANom (CoRefl unitBody)) w) f
actEAtPosF n (SLCons k0 e0 ys) w f rest =
    case actEShift Zero Zero n LEZero (appSL ys (SLCons (RANom (CoRefl unitBody)) w (SLCons (RANom (CoRefl unitBody)) f rest))) (EVar (Succ (lenSL ys))) of
        Refl -> case actEAtPosF n ys w f rest of
            Refl -> substShiftE Zero (cohEvidence k0 e0) f

-- | The entry @f@ drops out of the list for a term shifted at its index. The action form of 'fxDropE'.
dropEF :: foreach (n :: Nat) (c :: Nat) (ys :: SubList) (k :: RArg) (w :: Expr) (kf :: RArg) (f :: Expr) (rest :: SubList) (e :: Expr) -> actEAt n c (appSL ys (SLCons k w (SLCons kf f rest))) (shiftE (plus c (Succ (lenSL ys))) e) :~: actEAt n c (appSL ys (SLCons k w rest)) e
dropEF n c SLNil _ _ kf f rest e = case plusSucc c Zero of
    Refl -> case plusZero c of
        Refl -> case actEShift (Succ c) (Succ c) n (leRefl (Succ c)) rest e of
            Refl -> case substShiftE (Succ c) (cohEvidence (shiftRArgN (Succ c) kf) (shiftEN (Succ c) f)) (actEAt n (Succ c) rest e) of
                Refl -> Refl
dropEF n c (SLCons _ _ ys) k w kf f rest e = case plusSucc c (Succ (lenSL ys)) of
    Refl -> case dropEF n (Succ c) ys k w kf f rest e of
        Refl -> Refl

-- | 'dropEF' for types. The action form of 'fxDropT'.
dropTyF :: foreach (n :: Nat) (c :: Nat) (ys :: SubList) (k :: RArg) (w :: Expr) (kf :: RArg) (f :: Expr) (rest :: SubList) (t :: Ty) -> actTyAt n c (appSL ys (SLCons k w (SLCons kf f rest))) (shiftTy (plus c (Succ (lenSL ys))) t) :~: actTyAt n c (appSL ys (SLCons k w rest)) t
dropTyF n c SLNil _ _ kf f rest t = case plusSucc c Zero of
    Refl -> case plusZero c of
        Refl -> case actTyShift (Succ c) (Succ c) n (leRefl (Succ c)) rest t of
            Refl -> case substShiftTy (Succ c) (cohEvidence (shiftRArgN (Succ c) kf) (shiftEN (Succ c) f)) (actTyAt n (Succ c) rest t) of
                Refl -> Refl
dropTyF n c (SLCons _ _ ys) k w kf f rest t = case plusSucc c (Succ (lenSL ys)) of
    Refl -> case dropTyF n (Succ c) ys k w kf f rest t of
        Refl -> Refl

-- | The prefix @ys@ and the entry @w@ drop out of the list for a type shifted past them.
dropPreTy :: foreach (n :: Nat) (ys :: SubList) (k :: RArg) (w :: Expr) (rest :: SubList) (t :: Ty) -> actTyAt n Zero (appSL ys (SLCons k w rest)) (shiftTyN (Succ (lenSL ys)) t) :~: actTyAt n Zero rest t
dropPreTy n SLNil k w rest t = actTyAtConsShift n k w rest t
dropPreTy n (SLCons k0 e0 ys) k w rest t =
    case actTyAtConsShift n k0 e0 (appSL ys (SLCons k w rest)) (shiftTyN (Succ (lenSL ys)) t) of
        Refl -> dropPreTy n ys k w rest t

-- | 'natCaseN' under the list action. The action form of 'closeNatCaseN'.
actNatCaseNO ::
    foreach (k :: Nat) (sl :: SubList) (n :: Nat) (q :: Ty) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) ->
    actEAt k Zero sl (natCaseN n q r z tm2 mp2 a2 s)
        :~: ECase
                (actTyAt k Zero sl q)
                (actEAt k Zero sl (EVar n))
                (actTyAt k Zero sl r)
                [ actEAt k Zero sl (shiftE (Succ n) z)
                , ELam
                    tm2
                    (actTyAt k Zero sl mp2)
                    (actTyAt k Zero sl a2)
                    (actEAt k (Succ Zero) sl (substE Zero (termRepl (EApp (EVar (Succ (Succ n))) (EVar Zero))) (shiftE (Succ (Succ (Succ n))) s)))
                ]
actNatCaseNO k sl n q r z tm2 mp2 a2 s =
    case actEAtCase k Zero sl q (EVar n) r [shiftE (Succ n) z, ELam tm2 mp2 a2 (substE Zero (termRepl (EApp (EVar (Succ (Succ n))) (EVar Zero))) (shiftE (Succ (Succ (Succ n))) s))] of
        Refl -> case actEsAtCons k Zero sl (shiftE (Succ n) z) [ELam tm2 mp2 a2 (substE Zero (termRepl (EApp (EVar (Succ (Succ n))) (EVar Zero))) (shiftE (Succ (Succ (Succ n))) s))] of
            Refl -> case actEsAtCons k Zero sl (ELam tm2 mp2 a2 (substE Zero (termRepl (EApp (EVar (Succ (Succ n))) (EVar Zero))) (shiftE (Succ (Succ (Succ n))) s))) [] of
                Refl -> case actEsAtNil k Zero sl of
                    Refl -> case actEAtLam k Zero sl tm2 mp2 a2 (substE Zero (termRepl (EApp (EVar (Succ (Succ n))) (EVar Zero))) (shiftE (Succ (Succ (Succ n))) s)) of
                        Refl -> Refl

{- | One unfolding of the step branch under the prefix @ys@ gives the step
body under @[EApp f p, p] ++ ys ++ [w] ++ sl@. The action form of
'natStepEqN'. See Note [Open recursor-shaped fixed points with more
lambdas].
-}
natStepEqNO ::
    foreach (n :: Nat) (ys :: SubList) (w :: Expr) (f :: Expr) (sl :: SubList) (p :: Expr) (s :: Expr) ->
    actEAt
        n
        Zero
        (SLCons DummyK p (appSL ys (SLCons DummyK w (SLCons DummyK f sl))))
        (substE Zero (termRepl (EApp (EVar (Succ (Succ (lenSL ys)))) (EVar Zero))) (shiftE (Succ (Succ (Succ (lenSL ys)))) s))
        :~: actEAt n Zero (SLCons DummyK (EApp f p) (SLCons DummyK p (appSL ys (SLCons DummyK w sl)))) s
natStepEqNO n ys w f sl p s =
    case actESubst Zero (Succ Zero) n LEZero (appSL ys (SLCons (RANom (CoRefl unitBody)) w (SLCons (RANom (CoRefl unitBody)) f sl))) (termRepl (EApp (EVar (Succ (Succ (lenSL ys)))) (EVar Zero))) (shiftE (Succ (Succ (Succ (lenSL ys)))) s) of
        Refl -> case actReplAtTerm n (Succ Zero) (appSL ys (SLCons (RANom (CoRefl unitBody)) w (SLCons (RANom (CoRefl unitBody)) f sl))) (EApp (EVar (Succ (Succ (lenSL ys)))) (EVar Zero)) of
            Refl -> case actEAtApp n (Succ Zero) (appSL ys (SLCons (RANom (CoRefl unitBody)) w (SLCons (RANom (CoRefl unitBody)) f sl))) (EVar (Succ (Succ (lenSL ys)))) (EVar Zero) of
                Refl -> case actEAtVarZero n Zero (appSL ys (SLCons (RANom (CoRefl unitBody)) w (SLCons (RANom (CoRefl unitBody)) f sl))) of
                    Refl -> case actEShift Zero Zero n LEZero (appSL ys (SLCons (RANom (CoRefl unitBody)) w (SLCons (RANom (CoRefl unitBody)) f sl))) (EVar (Succ (lenSL ys))) of
                        Refl -> case actEAtPosF n ys w f sl of
                            Refl -> case dropEF n (Succ (Succ Zero)) ys (RANom (CoRefl unitBody)) w (RANom (CoRefl unitBody)) f sl s of
                                Refl -> case substSubstE Zero Zero LEZero (termRepl p) (termRepl (EApp (shiftE Zero f) (EVar Zero))) (actEAt n (Succ (Succ Zero)) (appSL ys (SLCons (RANom (CoRefl unitBody)) w sl)) s) of
                                    Refl -> case substShiftE Zero (termRepl p) f of
                                        Refl -> case shiftReflect Zero p of
                                            Refl -> Refl

--------------------------------------------------------------------------------
-- The open telescope relation
--------------------------------------------------------------------------------

{- | Reducibility through a telescope at the context @g@: the open form of
'TelRed'. Each binder takes a world. At a leaf, the branch is reducible
under the list @sl@. See Note [Open recursor-shaped fixed points with more
lambdas].
-}
type TelRedO :: Sig -> RoleTable -> List LamB -> List SkelTy -> SkelTy -> List Entry -> SubList -> TelLeaf -> Type
data TelRedO sig rt bs sks skB g sl leaf where
    TROLeaf ::
        Red0O sig rt skB g (actEAt (lenEntries g) Zero sl b) ->
        TelRedO sig rt [] [] skB g sl (LeafE b)
    TROStep ::
        ( forall (p :: Expr) (i :: Expr).
          Is p ->
          Is i ->
          HasType sig g p (TCon d) ->
          HasType sig g i (actTyAt (lenEntries g) Zero (SLCons DummyK p sl) bty) ->
          Red0O sig rt (SKCon d []) g p ->
          Red0O sig rt skR g i ->
          Red0O sig rt skB g (actEAt (lenEntries g) Zero (SLCons DummyK i (SLCons DummyK p sl)) s)
        ) ->
        TelRedO sig rt [] [] skB g sl (LeafStep d bty skR s)
    TROCons ::
        ( forall (w :: Wk) (g' :: List Entry) (u :: Expr).
          World sig w g' g ->
          Is u ->
          HasType sig g' u (actTyAt (lenEntries g') Zero (wkSL w sl) a) ->
          Red0O sig rt sk g' u ->
          TelRedO sig rt bs sks skB g' (SLCons DummyK u (wkSL w sl)) leaf
        ) ->
        TelRedO sig rt (MkLamB tm mp a : bs) (sk : sks) skB g sl leaf

-- | The zero branch @z@ is reducible through the telescope at each world and for each related scrutinee @u@.
type NatZeroHypNO :: Sig -> RoleTable -> Nat -> List LamB -> List SkelTy -> SkelTy -> List Entry -> SubList -> Expr -> Type
type NatZeroHypNO sig rt d bs sks skB g sl z =
    forall (w :: Wk) (g' :: List Entry) (u :: Expr).
    World sig w g' g ->
    Is u ->
    HasType sig g' u (TCon d) ->
    Red0O sig rt (SKCon d []) g' u ->
    TelRedO sig rt bs sks skB g' (SLCons DummyK u (wkSL w sl)) (LeafE z)

-- | The step body @s@ is reducible through the telescope at each world and for each related scrutinee @u@.
type NatSuccHypNO :: Sig -> RoleTable -> Nat -> List LamB -> List SkelTy -> SkelTy -> Ty -> List Entry -> SubList -> Expr -> Type
type NatSuccHypNO sig rt d bs sks skB bty g sl s =
    forall (w :: Wk) (g' :: List Entry) (u :: Expr).
    World sig w g' g ->
    Is u ->
    HasType sig g' u (TCon d) ->
    Red0O sig rt (SKCon d []) g' u ->
    TelRedO sig rt bs sks skB g' (SLCons DummyK u (wkSL w sl)) (LeafStep d bty (skArrs sks skB) s)

{- | The facts about the scrutinee @w0@ at a leaf: it reduces to zero, to a
successor, or to a neutral term. For a successor, @f@ is the fixed point
and @EApp f p@ is the hypothesis. See Note [Open recursor-shaped fixed
points with more lambdas].
-}
type NatLeafO :: Sig -> RoleTable -> Nat -> Ty -> SkelTy -> Expr -> Expr -> Nat -> List Entry -> Expr -> Expr -> SubList -> TelLeaf -> Type
data NatLeafO sig rt d b skR z s nTot g w0 f sl leaf where
    NLZero ::
        StepsTo sig g w0 (ECon d Zero ts [] xs kos []) ->
        NatLeafO sig rt d b skR z s nTot g w0 f sl (LeafE z)
    NLSucc ::
        Is p ->
        StepsTo sig g w0 (ECon d (Succ Zero) ts [TagTm] xs kos [p]) ->
        HasType sig g p (TCon d) ->
        HasType sig g (EApp f p) (actTyAt (lenEntries g) Zero sl b) ->
        Red0O sig rt (SKCon d []) g p ->
        Red0O sig rt skR g (EApp f p) ->
        NatLeafO sig rt d b skR z s nTot g w0 f sl (LeafStep d (shiftTyN (Succ (Succ nTot)) b) skR s)
    NLNe ::
        NeReach sig g w0 ->
        NatLeafO sig rt d b skR z s nTot g w0 f sl leaf

-- | Weaken a reduction to zero.
wkZeroTrace ::
    forall (d :: Nat) (ts :: List Ty) (xs :: List Ty) (kos :: List RArg) (g' :: List Entry).
    foreach (sig :: Sig) (w :: Wk) (g :: List Entry) (e :: Expr) ->
    WkOk w g' g ->
    StepsTo sig g e (ECon d Zero ts [] xs kos []) ->
    StepsTo sig g' (wkEAt w Zero e) (ECon d Zero (wkTysAt w Zero ts) [] (wkTysAt w Zero xs) (wkRArgsAt w Zero kos) [])
wkZeroTrace sig w g e wo st =
    case wkEAtCon @Zero @d @Zero @ts @[] @xs @kos @[] w of
        Refl -> case wkEsAtNil @Zero w of
            Refl -> stepsWkOk sig w g e wo st

-- | Weaken a reduction to a successor.
wkSuccTrace ::
    forall (d :: Nat) (ts :: List Ty) (xs :: List Ty) (kos :: List RArg) (p :: Expr) (g' :: List Entry).
    foreach (sig :: Sig) (w :: Wk) (g :: List Entry) (e :: Expr) ->
    WkOk w g' g ->
    StepsTo sig g e (ECon d (Succ Zero) ts [TagTm] xs kos [p]) ->
    StepsTo sig g' (wkEAt w Zero e) (ECon d (Succ Zero) (wkTysAt w Zero ts) [TagTm] (wkTysAt w Zero xs) (wkRArgsAt w Zero kos) [wkEAt w Zero p])
wkSuccTrace sig w g e wo st =
    case wkEAtCon @Zero @d @(Succ Zero) @ts @[TagTm] @xs @kos @[p] w of
        Refl -> case wkEsAtCons @Zero @p @[] w of
            Refl -> case wkEsAtNil @Zero w of
                Refl -> stepsWkOk sig w g e wo st

-- | Move the facts about the scrutinee along a world.
wkNatLeafO ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (b :: Ty) (skR :: SkelTy) (g :: List Entry) (w0 :: Expr) (f :: Expr) (sl :: SubList) ->
    World sig w g' g ->
    NatLeafO sig rt d b skR z s nTot g w0 f sl leaf ->
    NatLeafO sig rt d b skR z s nTot g' (wkEAt w Zero w0) (wkEAt w Zero f) (wkSL w sl) leaf
wkNatLeafO sig rt d b skR g w0 f sl wd lf = case wd of
    World we _ _ _ -> case worldWk wd of
        Is wv -> case lf of
            NLZero st -> NLZero (wkZeroTrace sig wv g w0 (worldOk wd) st)
            NLSucc (Is p) st dp di rp ri -> case wkTyAtTCon wv Zero d of
                Refl -> case wkEAtApp @Zero @f @p wv of
                    Refl -> case wkActTy g Zero sl b we of
                        Refl ->
                            NLSucc
                                (Is (wkEAt wv Zero p))
                                (wkSuccTrace sig wv g w0 (worldOk wd) st)
                                (hasTypeWkOk sig wv g p (worldOk wd) dp)
                                (hasTypeWkOk sig wv g (EApp f p) (worldOk wd) di)
                                (monoRed0 sig rt (SKCon d []) wv g p wd rp)
                                (monoRed0 sig rt skR wv g (EApp f p) wd ri)
            NLNe (NeReach n st ne) -> NLNe (NeReach (wkEAt wv Zero n) (stepsWkOk sig wv g w0 (worldOk wd) st) (neWkOk wv g (worldOk wd) ne))

{- | The case at the leaf of the telescope. See Note [Open recursor-shaped
fixed points with more lambdas].
-}
natLeafRedO ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (b :: Ty) (skR :: SkelTy) (q :: Ty) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) ->
    foreach (skB :: SkelTy) (g :: List Entry) (ys :: SubList) (w0 :: Expr) (f :: Expr) (sl :: SubList) ->
    NatLeafO sig rt d b skR z s (lenSL ys) g w0 f sl leaf ->
    TelRedO sig rt [] [] skB g (appSL ys (SLCons DummyK w0 sl)) leaf ->
    Red0O sig rt skB g (actEAt (lenEntries g) Zero (appSL ys (SLCons DummyK w0 (SLCons DummyK f sl))) (natCaseN (lenSL ys) q r z tm2 mp2 a2 s))
natLeafRedO sig rt d b skR q r z tm2 mp2 a2 s skB g ys w0 f sl lf tr =
    case actNatCaseNO (lenEntries g) (appSL ys (SLCons (RANom (CoRefl unitBody)) w0 (SLCons (RANom (CoRefl unitBody)) f sl))) (lenSL ys) q r z tm2 mp2 a2 s of
        Refl -> case actEAtPos (lenEntries g) ys (RANom (CoRefl unitBody)) w0 (SLCons (RANom (CoRefl unitBody)) f sl) of
            Refl -> case lf of
                NLZero st -> case tr of
                    TROLeaf r0 -> case dropEF (lenEntries g) Zero ys (RANom (CoRefl unitBody)) w0 (RANom (CoRefl unitBody)) f sl z of
                        Refl -> red0Expand sig rt skB (ncsTrans (stepsCaseScrut st) (NCSStep Refl (SCase ReadyEnd LHere) NCSRefl)) r0
                NLSucc (Is p) st dp di rp ri -> case tr of
                    TROStep h -> case natStepEqNO (lenEntries g) ys w0 f sl p s of
                        Refl -> case actTyAtConsShift (lenEntries g) (RANom (CoRefl unitBody)) p (appSL ys (SLCons (RANom (CoRefl unitBody)) w0 sl)) (shiftTyN (Succ (lenSL ys)) b) of
                            Refl -> case dropPreTy (lenEntries g) ys (RANom (CoRefl unitBody)) w0 sl b of
                                Refl ->
                                    red0Expand
                                        sig
                                        rt
                                        skB
                                        (ncsTrans (stepsCaseScrut st) (NCSStep Refl (SCase (ReadyLazy LazyTm ReadyEnd) (LThere LHere)) (NCSStep Refl SBeta NCSRefl)))
                                        (h (Is p) (Is (EApp f p)) dp di rp ri)
                NLNe (NeReach n st ne) ->
                    reflect0
                        sig
                        rt
                        skB
                        ( NVBase
                            ( ECase
                                (actTyAt (lenEntries g) Zero (appSL ys (SLCons (RANom (CoRefl unitBody)) w0 (SLCons (RANom (CoRefl unitBody)) f sl))) q)
                                n
                                (actTyAt (lenEntries g) Zero (appSL ys (SLCons (RANom (CoRefl unitBody)) w0 (SLCons (RANom (CoRefl unitBody)) f sl))) r)
                                [ actEAt (lenEntries g) Zero (appSL ys (SLCons (RANom (CoRefl unitBody)) w0 (SLCons (RANom (CoRefl unitBody)) f sl))) (shiftE (Succ (lenSL ys)) z)
                                , ELam
                                    tm2
                                    (actTyAt (lenEntries g) Zero (appSL ys (SLCons (RANom (CoRefl unitBody)) w0 (SLCons (RANom (CoRefl unitBody)) f sl))) mp2)
                                    (actTyAt (lenEntries g) Zero (appSL ys (SLCons (RANom (CoRefl unitBody)) w0 (SLCons (RANom (CoRefl unitBody)) f sl))) a2)
                                    (actEAt (lenEntries g) (Succ Zero) (appSL ys (SLCons (RANom (CoRefl unitBody)) w0 (SLCons (RANom (CoRefl unitBody)) f sl))) (substE Zero (termRepl (EApp (EVar (Succ (Succ (lenSL ys)))) (EVar Zero))) (shiftE (Succ (Succ (Succ (lenSL ys)))) s)))
                                ]
                            )
                            (NeCase ne)
                            (stepsCaseScrut st)
                        )

{- | Reducibility of the telescope of the unfolded fixed point (structural on
the telescope). The list is @ys ++ [w0, f] ++ sl@: the arguments, the
scrutinee, the fixed point and the outer list. See Note [Open
recursor-shaped fixed points with more lambdas].
-}
natTelO ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (b :: Ty) (skR :: SkelTy) (q :: Ty) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) (nTot :: Nat) ->
    foreach (bs :: List LamB) (sks :: List SkelTy) (skB :: SkelTy) (g :: List Entry) (ys :: SubList) (w0 :: Expr) (f :: Expr) (sl :: SubList) ->
    NatLeafO sig rt d b skR z s nTot g w0 f sl leaf ->
    lamsLen (lenSL ys) bs :~: nTot ->
    TelRedO sig rt bs sks skB g (appSL ys (SLCons DummyK w0 sl)) leaf ->
    Red0O sig rt (skArrs sks skB) g (actEAt (lenEntries g) Zero (appSL ys (SLCons DummyK w0 (SLCons DummyK f sl))) (lamsE (shiftLamBs (Succ (lenSL ys)) bs) (natCaseN nTot q r z tm2 mp2 a2 s)))
natTelO sig rt d b skR q r z tm2 mp2 a2 s _ [] _ skB g ys w0 f sl lf Refl tr = case tr of
    TROLeaf _ -> natLeafRedO sig rt d b skR q r z tm2 mp2 a2 s skB g ys w0 f sl lf tr
    TROStep _ -> natLeafRedO sig rt d b skR q r z tm2 mp2 a2 s skB g ys w0 f sl lf tr
natTelO sig rt d b skR q r z tm2 mp2 a2 s nTot (MkLamB tm mp a : bs) (_ : sks) skB g ys w0 f sl lf eqN (TROCons h) =
    case actEAtLam
        (lenEntries g)
        Zero
        (appSL ys (SLCons (RANom (CoRefl unitBody)) w0 (SLCons (RANom (CoRefl unitBody)) f sl)))
        tm
        (shiftTy (Succ (lenSL ys)) mp)
        (shiftTy (Succ (lenSL ys)) a)
        (lamsE (shiftLamBs (Succ (Succ (lenSL ys))) bs) (natCaseN nTot q r z tm2 mp2 a2 s)) of
        Refl ->
            RedArrO
                ( Is
                    ( ELam
                        tm
                        (actTyAt (lenEntries g) Zero (appSL ys (SLCons (RANom (CoRefl unitBody)) w0 (SLCons (RANom (CoRefl unitBody)) f sl))) (shiftTy (Succ (lenSL ys)) mp))
                        (actTyAt (lenEntries g) Zero (appSL ys (SLCons (RANom (CoRefl unitBody)) w0 (SLCons (RANom (CoRefl unitBody)) f sl))) (shiftTy (Succ (lenSL ys)) a))
                        (actEAt (lenEntries g) (Succ Zero) (appSL ys (SLCons (RANom (CoRefl unitBody)) w0 (SLCons (RANom (CoRefl unitBody)) f sl))) (lamsE (shiftLamBs (Succ (Succ (lenSL ys))) bs) (natCaseN nTot q r z tm2 mp2 a2 s)))
                    )
                )
                ( AVBareLam
                    (Is tm)
                    (Is (actTyAt (lenEntries g) Zero (appSL ys (SLCons (RANom (CoRefl unitBody)) w0 (SLCons (RANom (CoRefl unitBody)) f sl))) (shiftTy (Succ (lenSL ys)) mp)))
                    (Is (actTyAt (lenEntries g) Zero (appSL ys (SLCons (RANom (CoRefl unitBody)) w0 (SLCons (RANom (CoRefl unitBody)) f sl))) (shiftTy (Succ (lenSL ys)) a)))
                    (Is (actEAt (lenEntries g) (Succ Zero) (appSL ys (SLCons (RANom (CoRefl unitBody)) w0 (SLCons (RANom (CoRefl unitBody)) f sl))) (lamsE (shiftLamBs (Succ (Succ (lenSL ys))) bs) (natCaseN nTot q r z tm2 mp2 a2 s))))
                    StarRefl
                )
                ( \wd (Is u) dApp ru -> case wd of
                    World we _ _ _ -> case worldWk wd of
                        Is wv -> case worldTarget g wd of
                            Is g' -> case wkActE g Zero (appSL ys (SLCons (RANom (CoRefl unitBody)) w0 (SLCons (RANom (CoRefl unitBody)) f sl))) (ELam tm (shiftTy (Succ (lenSL ys)) mp) (shiftTy (Succ (lenSL ys)) a) (lamsE (shiftLamBs (Succ (Succ (lenSL ys))) bs) (natCaseN nTot q r z tm2 mp2 a2 s))) we of
                                Refl -> case wkSLApp wv ys (SLCons (RANom (CoRefl unitBody)) w0 (SLCons (RANom (CoRefl unitBody)) f sl)) of
                                    Refl -> case wkSLApp wv ys (SLCons (RANom (CoRefl unitBody)) w0 sl) of
                                        Refl -> case wkRArgAtK wv Zero of
                                            Refl -> case lenWkSL wv ys of
                                                Refl -> case actEAtLam
                                                    (lenEntries g')
                                                    Zero
                                                    (appSL (wkSL wv ys) (SLCons (RANom (CoRefl unitBody)) (wkEAt wv Zero w0) (SLCons (RANom (CoRefl unitBody)) (wkEAt wv Zero f) (wkSL wv sl))))
                                                    tm
                                                    (shiftTy (Succ (lenSL ys)) mp)
                                                    (shiftTy (Succ (lenSL ys)) a)
                                                    (lamsE (shiftLamBs (Succ (Succ (lenSL ys))) bs) (natCaseN nTot q r z tm2 mp2 a2 s)) of
                                                    Refl -> case dApp of
                                                        TyAppR dLam _ -> case dLam of {}
                                                        TyApp dLam du -> case dLam of
                                                            TyLam _ _ _ _ -> case dropTyF (lenEntries g') Zero (wkSL wv ys) (RANom (CoRefl unitBody)) (wkEAt wv Zero w0) (RANom (CoRefl unitBody)) (wkEAt wv Zero f) (wkSL wv sl) a of
                                                                Refl ->
                                                                    red0Expand
                                                                        sig
                                                                        rt
                                                                        (skArrs sks skB)
                                                                        (NCSStep Refl SBeta NCSRefl)
                                                                        ( natTelO
                                                                            sig
                                                                            rt
                                                                            d
                                                                            b
                                                                            skR
                                                                            q
                                                                            r
                                                                            z
                                                                            tm2
                                                                            mp2
                                                                            a2
                                                                            s
                                                                            nTot
                                                                            bs
                                                                            sks
                                                                            skB
                                                                            g'
                                                                            (SLCons (RANom (CoRefl unitBody)) u (wkSL wv ys))
                                                                            (wkEAt wv Zero w0)
                                                                            (wkEAt wv Zero f)
                                                                            (wkSL wv sl)
                                                                            (wkNatLeafO sig rt d b skR g w0 f sl wd lf)
                                                                            eqN
                                                                            (h wd (Is u) du ru)
                                                                        )
                )

--------------------------------------------------------------------------------
-- The fixed point
--------------------------------------------------------------------------------

{- | A fixed point of recursor shape with more leading lambdas, under the
list @sl@, is reducible at the curried function type when its branches are
reducible through the telescope. See Note [Open recursor-shaped fixed
points with more lambdas].
-}
fixNatRedNO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (d :: Nat) (m :: Ty) ->
    Lookup sig d (NatDecl m d) ->
    foreach (gt :: List Entry) (sl :: SubList) ->
    foreach (a :: Ty) (tm :: TermMode) (mp :: Ty) (bs :: List LamB) (q :: Ty) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) ->
    foreach (tmA :: TermMode) (mfA :: Ty) (mpA :: Ty) (b :: Ty) (sks :: List SkelTy) (skB :: SkelTy) ->
    HasType sig gt (actEAt (lenEntries gt) Zero sl (natFixN d a tm mp bs q r z tm2 mp2 a2 s)) (actTyAt (lenEntries gt) Zero sl (TArr tmA mfA mpA (TCon d) b)) ->
    NatZeroHypNO sig rt d bs sks skB gt sl z ->
    NatSuccHypNO sig rt d bs sks skB (shiftTyN (Succ (Succ (lamsLen Zero bs))) b) gt sl s ->
    Red0O sig rt (SKArr (SKCon d []) (skArrs sks skB)) gt (actEAt (lenEntries gt) Zero sl (natFixN d a tm mp bs q r z tm2 mp2 a2 s))
fixNatRedNO sig rt ws d m lNat gt sl a tm mp bs q r z tm2 mp2 a2 s tmA mfA mpA b sks skB dF hZ hS =
    case actEAtFix (lenEntries gt) Zero sl a (ELam tm mp (TCon d) (lamsE (shiftLamBs (Succ Zero) bs) (natCaseN (lamsLen Zero bs) q r z tm2 mp2 a2 s))) of
        Refl -> case actEAtLam (lenEntries gt) Zero (SLCons (RANom (CoRefl unitBody)) (actEAt (lenEntries gt) Zero sl (natFixN d a tm mp bs q r z tm2 mp2 a2 s)) sl) tm mp (TCon d) (lamsE (shiftLamBs (Succ Zero) bs) (natCaseN (lamsLen Zero bs) q r z tm2 mp2 a2 s)) of
            Refl -> case actTyAtTCon (lenEntries gt) Zero (SLCons (RANom (CoRefl unitBody)) (actEAt (lenEntries gt) Zero sl (natFixN d a tm mp bs q r z tm2 mp2 a2 s)) sl) d of
                Refl ->
                    RedArrO
                        ( Is
                            ( ELam
                                tm
                                (actTyAt (lenEntries gt) Zero (SLCons (RANom (CoRefl unitBody)) (actEAt (lenEntries gt) Zero sl (natFixN d a tm mp bs q r z tm2 mp2 a2 s)) sl) mp)
                                (TCon d)
                                (actEAt (lenEntries gt) (Succ Zero) (SLCons (RANom (CoRefl unitBody)) (actEAt (lenEntries gt) Zero sl (natFixN d a tm mp bs q r z tm2 mp2 a2 s)) sl) (lamsE (shiftLamBs (Succ Zero) bs) (natCaseN (lamsLen Zero bs) q r z tm2 mp2 a2 s)))
                            )
                        )
                        ( AVBareLam
                            (Is tm)
                            (Is (actTyAt (lenEntries gt) Zero (SLCons (RANom (CoRefl unitBody)) (actEAt (lenEntries gt) Zero sl (natFixN d a tm mp bs q r z tm2 mp2 a2 s)) sl) mp))
                            (Is (TCon d))
                            (Is (actEAt (lenEntries gt) (Succ Zero) (SLCons (RANom (CoRefl unitBody)) (actEAt (lenEntries gt) Zero sl (natFixN d a tm mp bs q r z tm2 mp2 a2 s)) sl) (lamsE (shiftLamBs (Succ Zero) bs) (natCaseN (lamsLen Zero bs) q r z tm2 mp2 a2 s))))
                            (StarStep SFix StarRefl)
                        )
                        ( \wd (Is u) dApp ru -> case wd of
                            World we _ _ _ -> case worldWk wd of
                                Is wv -> case worldTarget gt wd of
                                    Is g1 -> case wkActE gt Zero (SLCons (RANom (CoRefl unitBody)) (actEAt (lenEntries gt) Zero sl (natFixN d a tm mp bs q r z tm2 mp2 a2 s)) sl) (ELam tm mp (TCon d) (lamsE (shiftLamBs (Succ Zero) bs) (natCaseN (lamsLen Zero bs) q r z tm2 mp2 a2 s))) we of
                                        Refl -> case wkRArgAtK wv Zero of
                                            Refl -> case wkActE gt Zero sl (natFixN d a tm mp bs q r z tm2 mp2 a2 s) we of
                                                Refl -> case actEAtFix (lenEntries g1) Zero (wkSL wv sl) a (ELam tm mp (TCon d) (lamsE (shiftLamBs (Succ Zero) bs) (natCaseN (lamsLen Zero bs) q r z tm2 mp2 a2 s))) of
                                                    Refl -> case actEAtLam (lenEntries g1) Zero (SLCons (RANom (CoRefl unitBody)) (actEAt (lenEntries g1) Zero (wkSL wv sl) (natFixN d a tm mp bs q r z tm2 mp2 a2 s)) (wkSL wv sl)) tm mp (TCon d) (lamsE (shiftLamBs (Succ Zero) bs) (natCaseN (lamsLen Zero bs) q r z tm2 mp2 a2 s)) of
                                                        Refl -> case actTyAtTCon (lenEntries g1) Zero (SLCons (RANom (CoRefl unitBody)) (actEAt (lenEntries g1) Zero (wkSL wv sl) (natFixN d a tm mp bs q r z tm2 mp2 a2 s)) (wkSL wv sl)) d of
                                                            Refl -> case wkActTy gt Zero sl (TArr tmA mfA mpA (TCon d) b) we of
                                                                Refl -> case actTyAtArr (lenEntries g1) Zero (wkSL wv sl) tmA mfA mpA (TCon d) b of
                                                                    Refl -> case actTyAtTCon (lenEntries g1) Zero (wkSL wv sl) d of
                                                                        Refl -> case dApp of
                                                                            TyAppR dLam _ -> case dLam of {}
                                                                            TyApp dLam du -> case dLam of
                                                                                TyLam _ _ _ _ ->
                                                                                    natIndO
                                                                                        sig
                                                                                        rt
                                                                                        g1
                                                                                        ws
                                                                                        (worldNoCoer wd)
                                                                                        d
                                                                                        m
                                                                                        lNat
                                                                                        (natCodes sig rt d lNat)
                                                                                        (skArrs sks skB)
                                                                                        ( ELam
                                                                                            tm
                                                                                            (actTyAt (lenEntries g1) Zero (SLCons (RANom (CoRefl unitBody)) (actEAt (lenEntries g1) Zero (wkSL wv sl) (natFixN d a tm mp bs q r z tm2 mp2 a2 s)) (wkSL wv sl)) mp)
                                                                                            (TCon d)
                                                                                            (actEAt (lenEntries g1) (Succ Zero) (SLCons (RANom (CoRefl unitBody)) (actEAt (lenEntries g1) Zero (wkSL wv sl) (natFixN d a tm mp bs q r z tm2 mp2 a2 s)) (wkSL wv sl)) (lamsE (shiftLamBs (Succ Zero) bs) (natCaseN (lamsLen Zero bs) q r z tm2 mp2 a2 s)))
                                                                                        )
                                                                                        ( \(Is w) tr dw rw ->
                                                                                            red0Expand
                                                                                                sig
                                                                                                rt
                                                                                                (skArrs sks skB)
                                                                                                (NCSStep Refl SBeta NCSRefl)
                                                                                                (natTelO sig rt d b (skArrs sks skB) q r z tm2 mp2 a2 s (lamsLen Zero bs) bs sks skB g1 SLNil w (actEAt (lenEntries g1) Zero (wkSL wv sl) (natFixN d a tm mp bs q r z tm2 mp2 a2 s)) (wkSL wv sl) (NLZero tr) Refl (hZ wd (Is w) dw rw))
                                                                                        )
                                                                                        ( \(Is w) (Is p) tr dw dp rw rp ih ->
                                                                                            red0Expand
                                                                                                sig
                                                                                                rt
                                                                                                (skArrs sks skB)
                                                                                                (NCSStep Refl SBeta NCSRefl)
                                                                                                ( natTelO
                                                                                                    sig
                                                                                                    rt
                                                                                                    d
                                                                                                    b
                                                                                                    (skArrs sks skB)
                                                                                                    q
                                                                                                    r
                                                                                                    z
                                                                                                    tm2
                                                                                                    mp2
                                                                                                    a2
                                                                                                    s
                                                                                                    (lamsLen Zero bs)
                                                                                                    bs
                                                                                                    sks
                                                                                                    skB
                                                                                                    g1
                                                                                                    SLNil
                                                                                                    w
                                                                                                    (actEAt (lenEntries g1) Zero (wkSL wv sl) (natFixN d a tm mp bs q r z tm2 mp2 a2 s))
                                                                                                    (wkSL wv sl)
                                                                                                    ( NLSucc
                                                                                                        (Is p)
                                                                                                        tr
                                                                                                        dp
                                                                                                        (TyApp (hasTypeWkOk sig wv gt (actEAt (lenEntries gt) Zero sl (natFixN d a tm mp bs q r z tm2 mp2 a2 s)) (worldOk wd) dF) dp)
                                                                                                        rp
                                                                                                        (red0Expand sig rt (skArrs sks skB) (NCSStep Refl (SAppL SFix) NCSRefl) ih)
                                                                                                    )
                                                                                                    Refl
                                                                                                    (hS wd (Is w) dw rw)
                                                                                                )
                                                                                        )
                                                                                        ( \(Is w) dw rw nr ->
                                                                                            red0Expand
                                                                                                sig
                                                                                                rt
                                                                                                (skArrs sks skB)
                                                                                                (NCSStep Refl SBeta NCSRefl)
                                                                                                (natTelO sig rt d b (skArrs sks skB) q r z tm2 mp2 a2 s (lamsLen Zero bs) bs sks skB g1 SLNil w (actEAt (lenEntries g1) Zero (wkSL wv sl) (natFixN d a tm mp bs q r z tm2 mp2 a2 s)) (wkSL wv sl) (NLNe nr) Refl (hZ wd (Is w) dw rw))
                                                                                        )
                                                                                        CSNone
                                                                                        u
                                                                                        du
                                                                                        ru
                        )
