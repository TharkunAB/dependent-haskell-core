{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Follow one demanded field through a lexical package opening.
module DHCore.Dep.ScopedSelector.Cursor (
    Path (..),
    fill (..),
    Cursor,
    begin,
    Advanced (..),
    Released (..),
    advance,
    finish,
    runtimeAt (..),
    nominalFrame (..),
    Nom,
    initialRuntime,
    initialNominal,
) where

import DHCore.Dep.Context (Insert (InsZ))
import DHCore.Dep.Erase (eraseE (..), eraseOpenPackBody, eraseShiftE, eraseTy (..), erasedPackWitness)
import DHCore.Dep.EraseThm.Step
import DHCore.Dep.Par (ParNom (..), ParsNom (..), parNomRefl, parNomSubst, stepParNom)
import DHCore.Dep.Preserve (preserve)
import DHCore.Dep.Preserve.Open (openVisible)
import DHCore.Dep.Preserve.Package (pushedPackageTyping)
import DHCore.Dep.Step
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import DHCore.Dep.Untyped
import DHCore.Dep.Weaken (stepWk)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (OptStep (..), Star (..), starSnoc)
import Data.Type.Equality ((:~:) (Refl))

{- Note [One active field in a lexical package]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
All occurrences start with the original package. A cursor step updates
the package at one occurrence. The runtime keeps all other occurrences
at the original expression. The nominal image also updates references
to the shared witness, including references in inactive branches.

An observed package supplies a checked witness at its target kind.
Open the entire body with the original suspended field, and retarget
only the active occurrence to the observed terminal. Retargeting keeps
the witness and result type and avoids evaluating inactive copies.
-}

-- | The unique active occurrence is in an application head, case scrutinee, or package payload.
data Path = Hole | Fun Path Expr | Match Path Ty Expr Expr | Pack Ty Ty Path

-- | Place a term at the active occurrence.
fill :: Path -> Expr -> Expr
fill Hole e = e
fill (Fun q arg) e = EApp (fill q e) arg
fill (Match q r m u) e = ECaseMatch (fill q e) r m u
fill (Pack s w q) e = EPack s w (fill q e)

-- | A trace identifies the current focus. The local derivation types the entire lexical body.
data Cursor sig f k a r orig cur q where
    Cursor ::
        HasType sig [] orig (TExists f k a) ->
        HasType sig [] cur (TExists f k a) ->
        StepsTo sig [] orig cur ->
        HasType sig [ETerm a, EType k] (fill q (EVar Zero)) (shiftTy Zero (shiftTy Zero r)) ->
        Cursor sig f k a r orig cur q

-- | Enter the field at the original package, without taking any step.
begin :: HasType sig [] p (TExists f k a) -> HasType sig [ETerm a, EType k] (fill q (EVar Zero)) (shiftTy Zero (shiftTy Zero r)) -> Cursor sig f k a r p p q
begin dp db = Cursor dp dp StarRefl db

-- | An untouched sibling always starts from the original expression.
runtimeAt :: Expr -> Path -> RTerm -> RTerm
runtimeAt _ Hole h = h
runtimeAt p (Fun q arg) h = RApp (runtimeAt p q h) (substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd (eraseTerm arg)))
runtimeAt p (Match q _ m u) h = RCase (runtimeAt p q h) (substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd (eraseTerm m)) : substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd (eraseTerm u)) : [])
runtimeAt p (Pack _ _ q) h = runtimeAt p q h

-- | Lift a real runtime step at exactly the active occurrence.
runtimeStep :: foreach (p :: Expr) (q :: Path) -> RStep x y -> RStep (runtimeAt p q x) (runtimeAt p q y)
runtimeStep _ Hole st = st
runtimeStep p (Fun q _) st = RSAppL (runtimeStep p q st)
runtimeStep p (Match q _ _ _) st = RSCaseScrut (runtimeStep p q st)
runtimeStep p (Pack _ _ q) st = runtimeStep p q st

-- | Interpret the path under suspended or observed witness and field images.
nominalFrame :: U -> U -> Path -> U -> U
nominalFrame _ _ Hole h = h
nominalFrame w f (Fun q a) h = UApp (nominalFrame w f q h) (openU w f (eraseE a))
nominalFrame w f (Match q _ m u) h = UCase (nominalFrame w f q h) (openU w f (eraseE m) : openU w f (eraseE u) : [])
nominalFrame w f (Pack _ t q) h = UPack (openU w f (eraseTy t)) (nominalFrame w f q h)

type Token p = UOpen (eraseE p) (UVar (Succ Zero))
type Field p = UOpen (eraseE p) (UVar Zero)
type Nom p c q = nominalFrame (Token c) (Field p) q (Field c)

-- | Advance only the erased witness in an inactive sibling.
sibling ::
    foreach (w :: U) (w2 :: U) (f :: U) (u :: U) ->
    ParNom sig (shiftU Zero w) (shiftU Zero w2) ->
    ParNom sig (openU w f u) (openU w2 f u)
sibling w _ f u pw =
    parNomSubst
        Zero
        f
        (parNomRefl f)
        (substU (Succ Zero) (shiftU Zero w) u)
        (parNomSubst (Succ Zero) (shiftU Zero w) pw u (parNomRefl u))

-- | Vary the shared witness and the active term in one parallel step.
parallelFrame ::
    foreach (w :: U) (w2 :: U) (f :: U) (q :: Path) ->
    ParNom sig (shiftU Zero w) (shiftU Zero w2) ->
    ParNom sig x y ->
    ParNom sig (nominalFrame w f q x) (nominalFrame w2 f q y)
parallelFrame _ _ _ Hole _ ph = ph
parallelFrame w v f (Fun q a) pw ph = PNApp (parallelFrame w v f q pw ph) (sibling w v f (eraseE a) pw)
parallelFrame w v f (Match q _ m u) pw ph = PNCase (parallelFrame w v f q pw ph) (PNCons (sibling w v f (eraseE m) pw) (PNCons (sibling w v f (eraseE u) pw) PNNil))
parallelFrame w v f (Pack _ t q) pw ph = PNPack (sibling w v f (eraseTy t) pw) (parallelFrame w v f q pw ph)

-- | Lift an authentic cursor step below the field binder.
underField :: foreach (sig :: Sig) (c :: Expr) (n :: Expr) -> Step sig [] c n -> ParNom sig (shiftU Zero (Token c)) (shiftU Zero (Token n))
underField sig c n st = case eraseShiftE Zero c of
    Refl -> case eraseShiftE Zero n of
        Refl -> PNOpen (stepParNom sig (shiftE Zero c) (stepWk @(EType KType) sig Zero [] c InsZ st)) PNVar

-- | Forward simulation for a single source step of the demanded package.
data Advanced sig f k a r p c n q where
    Advanced ::
        Cursor sig f k a r p n q ->
        OptStep RStep (runtimeAt p q (eraseTerm c)) (runtimeAt p q (eraseTerm n)) ->
        ParNom sig (Nom p c q) (Nom p n q) ->
        Advanced sig f k a r p c n q

-- | Preserve the closed cursor and local typing, and compute both erasure steps.
advance :: foreach (sig :: Sig) (p :: Expr) (c :: Expr) (n :: Expr) (q :: Path) -> WfSig sig -> Cursor sig f k a r p c q -> Step sig [] c n -> Advanced sig f k a r p c n q
advance sig p c n q ws (Cursor dp dc trace db) st =
    let proof = stepParNom sig c st
        next = Cursor dp (preserve sig ws c dc st) (starSnoc trace st) db
        nominal = parallelFrame (UOpen (eraseE c) (UVar (Succ Zero))) (UOpen (eraseE n) (UVar (Succ Zero))) (UOpen (eraseE p) (UVar Zero)) q (underField sig c n st) (PNOpen proof (parNomRefl (UVar Zero)))
     in case eraseStep sig c dc st of
            OptZero -> Advanced next OptZero nominal
            OptOne runtime -> Advanced next (OptOne (runtimeStep p q runtime)) nominal

-- | Open the inactive annotations and terms, retaining exactly one active position.
openPath :: Ty -> Expr -> Path -> Path
openPath _ _ Hole = Hole
openPath w s (Fun q a) = Fun (openPath w s q) (openPackBody w s a)
openPath w s (Match q r m u) = Match (openPath w s q) (substTy Zero (termRepl s) (substTy (Succ Zero) (shiftRepl Zero (typeRepl w)) r)) (openPackBody w s m) (openPackBody w s u)
openPath w s (Pack r t q) = Pack (substTy Zero (termRepl s) (substTy (Succ Zero) (shiftRepl Zero (typeRepl w)) r)) (substTy Zero (termRepl s) (substTy (Succ Zero) (shiftRepl Zero (typeRepl w)) t)) (openPath w s q)

-- | Opening the field variable in this path gives the authenticated original field.
openFocus :: foreach (w :: Ty) (s :: Expr) (q :: Path) -> openPackBody w s (fill q (EVar Zero)) :~: fill (openPath w s q) s
openFocus _ _ Hole = Refl
openFocus w s (Fun q _) = case openFocus w s q of Refl -> Refl
openFocus w s (Match q _ _ _) = case openFocus w s q of Refl -> Refl
openFocus w s (Pack _ _ q) = case openFocus w s q of Refl -> Refl

-- | Replace one authenticated field by a field at the same terminal. All inactive siblings keep their original derivations.
retarget ::
    foreach (q :: Path) (s :: Ty) (p :: Expr) (t :: Expr) ->
    HasType sig g (fill q (EObservedField s p t)) r ->
    HasType sig g (fill q (EObservedField s t t)) r
retarget Hole _ _ _ (TyObservedField witness _ dt _) = TyObservedField witness dt dt StarRefl
retarget (Fun q _) s p t (TyApp df da) = TyApp (retarget q s p t df) da
retarget (Fun q _) s p t (TyAppR df da) = TyAppR (retarget q s p t df) da
retarget (Match q _ _ _) s p t (TyCaseMatch df kr dm du) = TyCaseMatch (retarget q s p t df) kr dm du
retarget (Pack _ _ q) s p t (TyPack ks kw df) = TyPack ks kw (retarget q s p t df)

-- | Compute the witness kind and its exact nominal image from a checked terminal.
data Witness sig terminal k w where
    Witness :: Is w -> HasKind sig [] w k -> foreach (payload :: U) -> eraseE terminal :~: UPack (eraseTy w) payload -> Witness sig terminal k w

-- | Invert bare packages and compute the transported witness of a cast package.
authenticated ::
    foreach (sig :: Sig) (k :: Kind) (a :: Ty) (t :: Expr) ->
    WfSig sig ->
    HasType sig [] t (TExists f k a) ->
    PackedWitness sig [] t (TExists f k a) w ->
    Witness sig t k w
authenticated _ _ _ (EPack _ w x) _ (TyPack _ kw _) (BareWitness _) = Witness (Is w) kw (eraseE x) Refl
authenticated sig k a (ECastR (EPack (TExists f k1 b) w x) co) ws (TyCastR dp@TyPack{} dc kt) (CastWitness v _) =
    let marker = RCoPackPush (TAll (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll (TTm (EMatch Unmatchable)) k TMatchability) (EPack (TExists f k1 b) w x) co
     in case pushedPackageTyping sig f k1 b k a w x co ws v dp kt dc of
            (kw, _) -> case erasedPackWitness k w marker of Refl -> Witness (Is (adjustPackWitness k w marker)) kw (eraseE x) Refl

-- | An unchanged sibling erases to the closed expression at its original package.
siblingRuntime ::
    foreach (s :: Ty) (p :: Expr) (t :: Expr) (w :: Ty) (e :: Expr) ->
    HasType sig (ETerm a : EType k : g) e b -> (substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd (eraseTerm e))) :~: eraseTerm (openPackBody w (EObservedField s p t) e)
siblingRuntime s p t w e d = rStepUnique RSLet (eraseOpenPack w (EObservedField s p t) e d)

-- | Relate the closed lexical interpretation to the materialized path at any active field.
releasedRuntime ::
    foreach (s :: Ty) (p :: Expr) (t :: Expr) (w :: Ty) (q :: Path) (v :: Expr) ->
    HasType sig [ETerm a, EType k] (fill q (EVar Zero)) b ->
    runtimeAt p q (eraseTerm v) :~: eraseTerm (fill (openPath w (EObservedField s p t) q) v)
releasedRuntime _ _ _ _ Hole _ _ = Refl
releasedRuntime s p t w (Fun q arg) v (TyApp df da) = case siblingRuntime s p t w arg da of Refl -> case releasedRuntime s p t w q v df of Refl -> Refl
releasedRuntime s p t w (Fun q arg) v (TyAppR df da) = case siblingRuntime s p t w arg da of Refl -> case releasedRuntime s p t w q v df of Refl -> Refl
releasedRuntime s p t w (Match q _ m u) v (TyCaseMatch df _ dm du) = case siblingRuntime s p t w m dm of Refl -> case siblingRuntime s p t w u du of Refl -> case releasedRuntime s p t w q v df of Refl -> Refl
releasedRuntime s p t w (Pack _ _ q) v (TyPack _ _ df) = releasedRuntime s p t w q v df

-- | Open every inactive part at the observed witness in the nominal interpretation.
releasedNominal ::
    foreach (w :: Ty) (s :: Expr) (q :: Path) (v :: Expr) ->
    nominalFrame (eraseTy w) (eraseE s) q (eraseE v) :~: eraseE (fill (openPath w s q) v)
releasedNominal _ _ Hole _ = Refl
releasedNominal w s (Fun q a) v = case eraseOpenPackBody w s a of Refl -> case releasedNominal w s q v of Refl -> Refl
releasedNominal w s (Match q _ m u) v = case eraseOpenPackBody w s m of Refl -> case eraseOpenPackBody w s u of Refl -> case releasedNominal w s q v of Refl -> Refl
releasedNominal w s (Pack _ t q) v = case eraseOpenPackBody w s (ETy t) of Refl -> case releasedNominal w s q v of Refl -> Refl

-- | The target is an ordinary closed expression with the original result type.
data Released sig r p t q where
    Released ::
        foreach (out :: Expr) ->
        HasType sig [] out r ->
        runtimeAt p q (eraseTerm t) :~: eraseTerm out ->
        ParNom sig (Nom p t q) (eraseE out) ->
        Released sig r p t q

-- | Release the authenticated witness in all annotations. Leave inactive occurrences at their original package.
finish ::
    foreach (sig :: Sig) (f :: ExistsFlag) (k :: Kind) (a :: Ty) (r :: Ty) (p :: Expr) (t :: Expr) (q :: Path) ->
    WfSig sig -> Cursor sig f k a r p t q -> PackedWitness sig [] t (TExists f k a) w -> Released sig r p t q
finish sig f k a r p t q ws (Cursor dp dt trace db) witness =
    case authenticated sig k a t ws dt witness of
        Witness (Is w) kw x Refl ->
            let schema = TExists f k a
                old = EObservedField schema p t
                active = EObservedField schema t t
                outer = openVisible sig [] k a w old (fill q (EVar Zero)) r kw (TyObservedField witness dp dt trace) db
                token = UOpen (eraseE t) (UVar (Succ Zero))
             in case openFocus w old q of
                    Refl -> case releasedNominal w old q active of
                        Refl -> case substShiftU Zero (shiftU Zero x) (shiftU Zero (eraseTy w)) of
                            Refl ->
                                Released
                                    (fill (openPath w old q) active)
                                    (retarget (openPath w old q) schema p t outer)
                                    (releasedRuntime schema p t w q active db)
                                    (parallelFrame token (eraseTy w) (eraseE old) q (PNUnpack (parNomRefl (shiftU Zero (eraseTy w))) (parNomRefl (shiftU Zero x)) PNVar) (parNomRefl (eraseE active)))

-- | The field starts in the same position in the ordinary closed runtime body.
initialRuntime ::
    foreach (p :: Expr) (q :: Path) ->
    substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd (eraseTerm (fill q (EVar Zero)))) :~: runtimeAt p q (eraseTerm p)
initialRuntime _ Hole = Refl
initialRuntime p (Fun q _) = case initialRuntime p q of Refl -> Refl
initialRuntime p (Match q _ _ _) = case initialRuntime p q of Refl -> Refl
initialRuntime p (Pack _ _ q) = initialRuntime p q

-- | Entering the path preserves the projected lexical nominal image.
initialNominal :: foreach (p :: Expr) (q :: Path) -> openU (Token p) (Field p) (eraseE (fill q (EVar Zero))) :~: Nom p p q
initialNominal _ Hole = Refl
initialNominal p (Fun q _) = case initialNominal p q of Refl -> Refl
initialNominal p (Match q _ _ _) = case initialNominal p q of Refl -> Refl
initialNominal p (Pack _ _ q) = case initialNominal p q of Refl -> Refl
