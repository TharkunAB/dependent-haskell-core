{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Weakening and substitution lemmas for the typing judgment, and the
preservation theorem for 'DHCore.Eval.Step'. With 'DHCore.Eval.progress',
this gives type safety for closed expressions in a well-formed signature.

See Note [Retained types in typing lemmas].
-}
module DHCore.Preservation (
    Insert (..),
    termWeaken (..),
    applyArgsTyping (..),
    Is (..),
    allBodyOf (..),
    conArgsOf (..),
    wfDeclAt (..),
    wfConAt (..),
    tyShift (..),
    tySubst (..),
    termSubst (..),
    preserve (..),
) where

import DHCore.Arith (LE (..))
import DHCore.Check (SynthDec (..), lookupUnique, synth, typeUnique)
import DHCore.Eval (Step (..))
import DHCore.Expr (Expr (..))
import DHCore.Lemmas
import DHCore.Subst (applyArgs (..), shiftE (..), shiftEs (..), shiftTE (..), shiftTEs (..), substE (..), substEs (..), substTE (..), substTEs (..))
import DHCore.Type (Ty (..), shiftTy (..), shiftTys (..), shiftVar (..), substParamsList (..), substTy (..), substTys (..), thick (..))
import DHCore.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Retained types in typing lemmas]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The lemmas of "DHCore.Lemmas" recurse on types, so they take the types as
retained arguments. In a typing derivation, the types are erased indices.
The typing lemmas therefore take the context and the expression as retained
arguments too. When a lemma needs a type that is not in the expression (the
body @b@ of the type @TAll b@ of a type application), it runs 'synth' on the
subexpression, and 'typeUnique' relates the result to the derivation.
-}

{- | @Insert c a g g'@: @g'@ is @g@ with the type @a@ inserted at position
@c@.
-}
type Insert :: Nat -> Ty -> List Ty -> List Ty -> Type
data Insert c a g g' where
    InsZ :: Insert Zero a g (a : g)
    InsS :: Insert c a g g' -> Insert (Succ c) a (b : g) (b : g')

-- | A lookup in a context moves past an inserted type.
lookupWeaken :: Insert c a g g' -> Lookup g x r -> Lookup g' (shiftVar c x) r
lookupWeaken InsZ p = LThere p
lookupWeaken (InsS _) LHere = LHere
lookupWeaken (InsS ins) (LThere p) = LThere (lookupWeaken ins p)

{- | Term weakening: a derivation stays valid in a context with one more
term variable at position @c@, for the shifted expression.
-}
termWeaken :: Insert c a g g' -> HasType sig n g e r -> HasType sig n g' (shiftE c e) r
termWeaken ins (TyVar p) = TyVar (lookupWeaken ins p)
termWeaken ins (TyLam w d) = TyLam w (termWeaken (InsS ins) d)
termWeaken ins (TyApp f e) = TyApp (termWeaken ins f) (termWeaken ins e)
termWeaken ins (TyTLam d) = TyTLam (termWeaken (insertShift ins) d)
termWeaken ins (TyTApp w d) = TyTApp w (termWeaken ins d)
termWeaken ins (TyCon l lc wa args) = TyCon l lc wa (argsWeaken ins args)
termWeaken ins (TyCase d l wa w ok) = TyCase (termWeaken ins d) l wa w (altsWeaken ins ok)
termWeaken ins (TyLet w d b) = TyLet w (termWeaken ins d) (termWeaken (InsS ins) b)
termWeaken ins (TyFix w d) = TyFix w (termWeaken (InsS ins) d)

-- | 'termWeaken' on constructor arguments.
argsWeaken :: Insert c a g g' -> ArgsOk sig n g es ts -> ArgsOk sig n g' (shiftEs c es) ts
argsWeaken _ ArgsNil = ArgsNil
argsWeaken ins (ArgsCons d ds) = ArgsCons (termWeaken ins d) (argsWeaken ins ds)

-- | 'termWeaken' on case alternatives.
altsWeaken :: Insert c a g g' -> AltsOk sig n g alts cs ts r -> AltsOk sig n g' (shiftEs c alts) cs ts r
altsWeaken _ AltsNil = AltsNil
altsWeaken ins (AltsCons d ds) = AltsCons (termWeaken ins d) (altsWeaken ins ds)

-- | An insertion stays an insertion after a shift of all types.
insertShift :: forall k c a g g'. Insert c a g g' -> Insert c (shiftTy k a) (shiftTys k g) (shiftTys k g')
insertShift InsZ = InsZ
insertShift (InsS ins) = InsS (insertShift @k ins)

-- | Where a lookup in a context with an inserted type lands.
type InsLook :: Nat -> Ty -> List Ty -> Nat -> Ty -> Type
data InsLook c a g x r where
    AtInsert :: thick c x :~: Nothing -> InsLook c a g x a
    Elsewhere :: thick c x :~: Just y -> Lookup g y r -> InsLook c a g x r

-- | Classify a lookup in a context with an inserted type.
insertLookup :: Insert c a g g' -> Lookup g' x r -> InsLook c a g x r
insertLookup InsZ LHere = AtInsert Refl
insertLookup InsZ (LThere p) = Elsewhere Refl p
insertLookup (InsS _) LHere = Elsewhere Refl LHere
insertLookup (InsS ins) (LThere p) = case insertLookup ins p of
    AtInsert Refl -> AtInsert Refl
    Elsewhere Refl l -> Elsewhere Refl (LThere l)

-- | The type of an application of a function to arguments.
applyArgsTyping ::
    HasType sig n g f (arrows ts r) ->
    ArgsOk sig n g es ts ->
    HasType sig n g (applyArgs f es) r
applyArgsTyping d ArgsNil = d
applyArgsTyping d (ArgsCons a as) = applyArgsTyping (TyApp d a) as

-- | A retained copy of an erased value of any type.
type Is :: forall a. a -> Type
data Is x where
    Is :: foreach (y :: a) -> Is y

{- | The body of the universal type of a typed expression, as a retained
value. See Note [Retained types in typing lemmas].
-}
allBodyOf ::
    foreach (sig :: Sig) (n :: Nat) (g :: List Ty) (e :: Expr) ->
    HasType sig n g e (TAll b) ->
    Is b
allBodyOf sig n g e d = case synth sig n g e of
    Untypable ne -> case ne d of {}
    Typed te d' -> case typeUnique e d' d of
        eq -> case te of
            TAll b' -> case eq of Refl -> Is b'
            TVar _ -> case eq of {}
            TArr _ _ -> case eq of {}
            TCon _ _ -> case eq of {}

{- | The type arguments of the datatype type of a typed expression, as a
retained value.
-}
conArgsOf ::
    foreach (sig :: Sig) (n :: Nat) (g :: List Ty) (e :: Expr) ->
    HasType sig n g e (TCon d ts) ->
    Is ts
conArgsOf sig n g e d = case synth sig n g e of
    Untypable ne -> case ne d of {}
    Typed te d' -> case typeUnique e d' d of
        eq -> case te of
            TCon _ ts' -> case eq of Refl -> Is ts'
            TVar _ -> case eq of {}
            TArr _ _ -> case eq of {}
            TAll _ -> case eq of {}

-- | The well-formedness of a declaration of a well-formed signature.
wfDeclAt :: WfDecls sig ds -> Lookup ds d (MkDecl k cs) -> WfCons sig k cs
wfDeclAt WfDeclsNil l = case l of {}
wfDeclAt (WfDeclsCons wcs _) LHere = wcs
wfDeclAt (WfDeclsCons _ wds) (LThere l) = wfDeclAt wds l

-- | The well-formedness of the fields of a constructor.
wfConAt :: WfCons sig k cs -> Lookup cs i fs -> WfFields sig k fs
wfConAt WfConsNil l = case l of {}
wfConAt (WfConsCons wfs _) LHere = wfs
wfConAt (WfConsCons _ wcs) (LThere l) = wfConAt wcs l

-- | A lookup moves into a shifted context.
lookupShift :: forall c g x r. Lookup g x r -> Lookup (shiftTys c g) x (shiftTy c r)
lookupShift LHere = LHere
lookupShift (LThere p) = LThere (lookupShift @c p)

{- | Type weakening: a derivation stays valid with one more type variable at
position @c@, for the shifted context, expression and type.
-}
tyShift ::
    forall r.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (n :: Nat) (c :: Nat) (g :: List Ty) (e :: Expr) ->
    LE c n ->
    HasType sig n g e r ->
    HasType sig (Succ n) (shiftTys c g) (shiftTE c e) (shiftTy c r)
tyShift _ _ _ c _ (EVar _) _ (TyVar p) = TyVar (lookupShift @c p)
tyShift sig ws n c g (ELam a body) le (TyLam wa d) =
    TyLam (wfShift c a le wa) (tyShift sig ws n c (a : g) body le d)
tyShift sig ws n c g (EApp f e) le (TyApp df de) =
    TyApp (tyShift sig ws n c g f le df) (tyShift sig ws n c g e le de)
tyShift sig ws n c g (ETLam body) le (TyTLam d) = case shiftShiftTys (LEZero :: LE Zero c) g of
    Refl -> TyTLam (tyShift sig ws (Succ n) (Succ c) (shiftTys Zero g) body (LESucc le) d)
tyShift sig ws n c g (ETApp e t) le (TyTApp wt d) = case allBodyOf sig n g e d of
    Is b -> case shiftInstTy Zero c LEZero t b of
        Refl -> TyTApp (wfShift c t le wt) (tyShift sig ws n c g e le d)
tyShift sig ws n c g (ECon _ _ ts es) le (TyCon l lc wa args) =
    case shiftParamsFields @c ts (wfArgsLen wa) (wfConAt (wfDeclAt ws l) lc) of
        Refl -> TyCon l lc (wfShiftArgs c ts le wa) (argsShift sig ws n c g es le args)
tyShift sig ws n c g (ECase e r alts) le (TyCase de l wa wr ok) = case conArgsOf sig n g e de of
    Is ts ->
        TyCase
            (tyShift sig ws n c g e le de)
            l
            (wfShiftArgs c ts le wa)
            (wfShift c r le wr)
            (altsShift sig ws n c g alts ts r le (wfDeclAt ws l) (wfArgsLen wa) ok)
tyShift sig ws n c g (ELet a e b) le (TyLet wa de db) =
    TyLet (wfShift c a le wa) (tyShift sig ws n c g e le de) (tyShift sig ws n c (a : g) b le db)
tyShift sig ws n c g (EFix a e) le (TyFix wa de) =
    TyFix (wfShift c a le wa) (tyShift sig ws n c (a : g) e le de)

-- | 'tyShift' on constructor arguments.
argsShift ::
    forall ts.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (n :: Nat) (c :: Nat) (g :: List Ty) (es :: List Expr) ->
    LE c n ->
    ArgsOk sig n g es ts ->
    ArgsOk sig (Succ n) (shiftTys c g) (shiftTEs c es) (shiftTys c ts)
argsShift _ _ _ _ _ [] _ ArgsNil = ArgsNil
argsShift sig ws n c g (e : es) le (ArgsCons d ds) =
    ArgsCons (tyShift sig ws n c g e le d) (argsShift sig ws n c g es le ds)

-- | 'tyShift' on case alternatives.
altsShift ::
    forall cs k.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (n :: Nat) (c :: Nat) (g :: List Ty) (alts :: List Expr) (ts :: List Ty) (r :: Ty) ->
    LE c n ->
    WfCons sig k cs ->
    Len ts k ->
    AltsOk sig n g alts cs ts r ->
    AltsOk sig (Succ n) (shiftTys c g) (shiftTEs c alts) cs (shiftTys c ts) (shiftTy c r)
altsShift _ _ _ _ _ [] _ _ _ _ _ AltsNil = AltsNil
altsShift _ _ _ _ _ (_ : _) _ _ _ WfConsNil _ ok = case ok of {}
altsShift sig ws n c g (alt : alts) ts r le (WfConsCons wfs wcs) len (AltsCons d ds) =
    case arrowsShiftFields @c @r @ts wfs of
        Refl -> case shiftParamsFields @c ts len wfs of
            Refl -> AltsCons (tyShift sig ws n c g alt le d) (altsShift sig ws n c g alts ts r le wcs len ds)

-- | A lookup moves into a context after a substitution.
lookupSubst :: forall c s g x r. Lookup g x r -> Lookup (substTys c s g) x (substTy c s r)
lookupSubst LHere = LHere
lookupSubst (LThere p) = LThere (lookupSubst @c @s p)

{- | Type substitution: a derivation with one more type variable at position
@c@ gives a derivation for the substituted context, expression and type.
-}
tySubst ::
    forall r.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (n :: Nat) (c :: Nat) (s :: Ty) (g :: List Ty) (e :: Expr) ->
    LE c n ->
    WfTy sig n s ->
    HasType sig (Succ n) g e r ->
    HasType sig n (substTys c s g) (substTE c s e) (substTy c s r)
tySubst _ _ _ c s _ (EVar _) _ _ (TyVar p) = TyVar (lookupSubst @c @s p)
tySubst sig ws n c s g (ELam a body) le w (TyLam wa d) =
    TyLam (wfSubst c s a le w wa) (tySubst sig ws n c s (a : g) body le w d)
tySubst sig ws n c s g (EApp f e) le w (TyApp df de) =
    TyApp (tySubst sig ws n c s g f le w df) (tySubst sig ws n c s g e le w de)
tySubst sig ws n c s g (ETLam body) le w (TyTLam d) = case shiftSubstTys Zero c LEZero s g of
    Refl ->
        TyTLam
            (tySubst sig ws (Succ n) (Succ c) (shiftTy Zero s) (shiftTys Zero g) body (LESucc le) (wfShift Zero s LEZero w) d)
tySubst sig ws n c s g (ETApp e t) le w (TyTApp wt d) = case allBodyOf sig (Succ n) g e d of
    Is b -> case substSubstTy Zero c LEZero s t b of
        Refl -> TyTApp (wfSubst c s t le w wt) (tySubst sig ws n c s g e le w d)
tySubst sig ws n c s g (ECon _ _ ts es) le w (TyCon l lc wa args) =
    case substParamsSubstFields c s ts (wfArgsLen wa) (wfConAt (wfDeclAt ws l) lc) of
        Refl -> TyCon l lc (wfSubstArgs c s ts le w wa) (argsSubstT sig ws n c s g es le w args)
tySubst sig ws n c s g (ECase e r alts) le w (TyCase de l wa wr ok) = case conArgsOf sig (Succ n) g e de of
    Is ts ->
        TyCase
            (tySubst sig ws n c s g e le w de)
            l
            (wfSubstArgs c s ts le w wa)
            (wfSubst c s r le w wr)
            (altsSubstT sig ws n c s g alts ts r le w (wfDeclAt ws l) (wfArgsLen wa) ok)
tySubst sig ws n c s g (ELet a e b) le w (TyLet wa de db) =
    TyLet (wfSubst c s a le w wa) (tySubst sig ws n c s g e le w de) (tySubst sig ws n c s (a : g) b le w db)
tySubst sig ws n c s g (EFix a e) le w (TyFix wa de) =
    TyFix (wfSubst c s a le w wa) (tySubst sig ws n c s (a : g) e le w de)

-- | 'tySubst' on constructor arguments.
argsSubstT ::
    forall ts.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (n :: Nat) (c :: Nat) (s :: Ty) (g :: List Ty) (es :: List Expr) ->
    LE c n ->
    WfTy sig n s ->
    ArgsOk sig (Succ n) g es ts ->
    ArgsOk sig n (substTys c s g) (substTEs c s es) (substTys c s ts)
argsSubstT _ _ _ _ _ _ [] _ _ ArgsNil = ArgsNil
argsSubstT sig ws n c s g (e : es) le w (ArgsCons d ds) =
    ArgsCons (tySubst sig ws n c s g e le w d) (argsSubstT sig ws n c s g es le w ds)

-- | 'tySubst' on case alternatives.
altsSubstT ::
    forall cs k.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (n :: Nat) (c :: Nat) (s :: Ty) (g :: List Ty) (alts :: List Expr) (ts :: List Ty) (r :: Ty) ->
    LE c n ->
    WfTy sig n s ->
    WfCons sig k cs ->
    Len ts k ->
    AltsOk sig (Succ n) g alts cs ts r ->
    AltsOk sig n (substTys c s g) (substTEs c s alts) cs (substTys c s ts) (substTy c s r)
altsSubstT _ _ _ _ _ _ [] _ _ _ _ _ _ AltsNil = AltsNil
altsSubstT _ _ _ _ _ _ (_ : _) _ _ _ _ WfConsNil _ ok = case ok of {}
altsSubstT sig ws n c s g (alt : alts) ts r le w (WfConsCons wfs wcs) len (AltsCons d ds) =
    case arrowsSubstFields @c @s @r @ts wfs of
        Refl -> case substParamsSubstFields c s ts len wfs of
            Refl -> AltsCons (tySubst sig ws n c s g alt le w d) (altsSubstT sig ws n c s g alts ts r le w wcs len ds)

{- | Term substitution: a derivation with a term variable of type @a@ at
position @c@, and a derivation for @s :: a@, give a derivation for the
substituted expression.
-}
termSubst ::
    forall c a g' r.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (n :: Nat) (g :: List Ty) (s :: Expr) (t :: Expr) ->
    Insert c a g g' ->
    HasType sig n g s a ->
    HasType sig n g' t r ->
    HasType sig n g (substE c s t) r
termSubst _ _ _ _ _ (EVar _) ins ds (TyVar p) = case insertLookup ins p of
    AtInsert Refl -> ds
    Elsewhere Refl l -> TyVar l
termSubst sig ws n g s (ELam a body) ins ds (TyLam wa d) =
    TyLam wa (termSubst sig ws n (a : g) (shiftE Zero s) body (InsS ins) (termWeaken InsZ ds) d)
termSubst sig ws n g s (EApp f e) ins ds (TyApp df de) =
    TyApp (termSubst sig ws n g s f ins ds df) (termSubst sig ws n g s e ins ds de)
termSubst sig ws n g s (ETLam body) ins ds (TyTLam d) =
    TyTLam
        ( termSubst
            sig
            ws
            (Succ n)
            (shiftTys Zero g)
            (shiftTE Zero s)
            body
            (insertShift @Zero ins)
            (tyShift sig ws n Zero g s LEZero ds)
            d
        )
termSubst sig ws n g s (ETApp e _) ins ds (TyTApp wt d) = TyTApp wt (termSubst sig ws n g s e ins ds d)
termSubst sig ws n g s (ECon _ _ _ es) ins ds (TyCon l lc wa args) =
    TyCon l lc wa (argsSubstE sig ws n g s es ins ds args)
termSubst sig ws n g s (ECase e _ alts) ins ds (TyCase de l wa wr ok) =
    TyCase (termSubst sig ws n g s e ins ds de) l wa wr (altsSubstE sig ws n g s alts ins ds ok)
termSubst sig ws n g s (ELet a e b) ins ds (TyLet wa de db) =
    TyLet
        wa
        (termSubst sig ws n g s e ins ds de)
        (termSubst sig ws n (a : g) (shiftE Zero s) b (InsS ins) (termWeaken InsZ ds) db)
termSubst sig ws n g s (EFix a e) ins ds (TyFix wa de) =
    TyFix wa (termSubst sig ws n (a : g) (shiftE Zero s) e (InsS ins) (termWeaken InsZ ds) de)

-- | 'termSubst' on constructor arguments.
argsSubstE ::
    forall c a g' ts.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (n :: Nat) (g :: List Ty) (s :: Expr) (es :: List Expr) ->
    Insert c a g g' ->
    HasType sig n g s a ->
    ArgsOk sig n g' es ts ->
    ArgsOk sig n g (substEs c s es) ts
argsSubstE _ _ _ _ _ [] _ _ ArgsNil = ArgsNil
argsSubstE sig ws n g s (e : es) ins ds (ArgsCons d dds) =
    ArgsCons (termSubst sig ws n g s e ins ds d) (argsSubstE sig ws n g s es ins ds dds)

-- | 'termSubst' on case alternatives.
altsSubstE ::
    forall c a g' cs ts r.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (n :: Nat) (g :: List Ty) (s :: Expr) (alts :: List Expr) ->
    Insert c a g g' ->
    HasType sig n g s a ->
    AltsOk sig n g' alts cs ts r ->
    AltsOk sig n g (substEs c s alts) cs ts r
altsSubstE _ _ _ _ _ [] _ _ AltsNil = AltsNil
altsSubstE sig ws n g s (alt : alts) ins ds (AltsCons d dds) =
    AltsCons (termSubst sig ws n g s alt ins ds d) (altsSubstE sig ws n g s alts ins ds dds)

-- | The typing of the alternative at a known position.
altAt ::
    foreach (i :: Nat) ->
    AltsOk sig n g alts cs ts r ->
    Lookup cs i fs ->
    Lookup alts i alt ->
    HasType sig n g alt (arrows (substParamsList ts fs) r)
altAt Zero AltsNil lc _ = case lc of {}
altAt (Succ _) AltsNil lc _ = case lc of {}
altAt Zero (AltsCons d _) LHere LHere = d
altAt (Succ i) (AltsCons _ ok) (LThere lc) (LThere la) = altAt i ok lc la

-- | Extract the body derivation of a typed lambda.
invLam :: HasType sig n g (ELam a body) (TArr a' b) -> HasType sig n (a' : g) body b
invLam (TyLam _ db) = db

-- | Extract the body derivation of a typed type abstraction.
invTLam :: HasType sig n g (ETLam body) (TAll b) -> HasType sig (Succ n) (shiftTys Zero g) body b
invTLam (TyTLam db) = db

-- | Extract the constructor field derivations and apply them to a case branch.
invConCase ::
    forall sig n g d d' i ts ts' es k cs r alts alt.
    foreach (i' :: Nat) ->
    (i ~ i') =>
    HasType sig n g (ECon d' i' ts' es) (TCon d ts) ->
    Lookup sig d (MkDecl k cs) ->
    AltsOk sig n g alts cs ts r ->
    Lookup alts i' alt ->
    HasType sig n g (applyArgs alt es) r
invConCase i (TyCon l' lc _ args) l ok la = case lookupUnique l l' of
    Refl -> applyArgsTyping (altAt i ok lc la) args

-- | Preservation: a step keeps the type of a closed expression.
preserve ::
    forall a e'.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    HasType sig Zero [] e a ->
    Step e e' ->
    HasType sig Zero [] e' a
preserve sig ws (EApp f e) (TyApp df de) st = case f of
    ELam _ body -> case st of
        SBeta -> termSubst sig ws Zero [] e body InsZ de (invLam df)
        SAppL st' -> TyApp (preserve sig ws f df st') de
    EVar _ -> case st of SAppL st' -> TyApp (preserve sig ws f df st') de
    EApp _ _ -> case st of SAppL st' -> TyApp (preserve sig ws f df st') de
    ETLam _ -> case st of SAppL st' -> TyApp (preserve sig ws f df st') de
    ETApp _ _ -> case st of SAppL st' -> TyApp (preserve sig ws f df st') de
    ECon _ _ _ _ -> case st of SAppL st' -> TyApp (preserve sig ws f df st') de
    ECase _ _ _ -> case st of SAppL st' -> TyApp (preserve sig ws f df st') de
    ELet _ _ _ -> case st of SAppL st' -> TyApp (preserve sig ws f df st') de
    EFix _ _ -> case st of SAppL st' -> TyApp (preserve sig ws f df st') de
preserve sig ws (ETApp e t) (TyTApp wt d) st = case e of
    ETLam body -> case st of
        STBeta -> tySubst sig ws Zero Zero t [] body LEZero wt (invTLam d)
        STAppL st' -> TyTApp wt (preserve sig ws e d st')
    EVar _ -> case st of STAppL st' -> TyTApp wt (preserve sig ws e d st')
    ELam _ _ -> case st of STAppL st' -> TyTApp wt (preserve sig ws e d st')
    EApp _ _ -> case st of STAppL st' -> TyTApp wt (preserve sig ws e d st')
    ETApp _ _ -> case st of STAppL st' -> TyTApp wt (preserve sig ws e d st')
    ECon _ _ _ _ -> case st of STAppL st' -> TyTApp wt (preserve sig ws e d st')
    ECase _ _ _ -> case st of STAppL st' -> TyTApp wt (preserve sig ws e d st')
    ELet _ _ _ -> case st of STAppL st' -> TyTApp wt (preserve sig ws e d st')
    EFix _ _ -> case st of STAppL st' -> TyTApp wt (preserve sig ws e d st')
preserve sig ws (ECase e _ _) (TyCase de l wa wr ok) st = case e of
    ECon _ i _ _ -> case st of
        SCase la -> invConCase i de l ok la
        SCaseScrut st' -> TyCase (preserve sig ws e de st') l wa wr ok
    EVar _ -> case st of SCaseScrut st' -> TyCase (preserve sig ws e de st') l wa wr ok
    ELam _ _ -> case st of SCaseScrut st' -> TyCase (preserve sig ws e de st') l wa wr ok
    EApp _ _ -> case st of SCaseScrut st' -> TyCase (preserve sig ws e de st') l wa wr ok
    ETLam _ -> case st of SCaseScrut st' -> TyCase (preserve sig ws e de st') l wa wr ok
    ETApp _ _ -> case st of SCaseScrut st' -> TyCase (preserve sig ws e de st') l wa wr ok
    ECase _ _ _ -> case st of SCaseScrut st' -> TyCase (preserve sig ws e de st') l wa wr ok
    ELet _ _ _ -> case st of SCaseScrut st' -> TyCase (preserve sig ws e de st') l wa wr ok
    EFix _ _ -> case st of SCaseScrut st' -> TyCase (preserve sig ws e de st') l wa wr ok
preserve sig ws (ELet _ e b) (TyLet _ de db) SLet = termSubst sig ws Zero [] e b InsZ de db
preserve sig ws (EFix a e) (TyFix wa de) SFix =
    termSubst sig ws Zero [] (EFix a e) e InsZ (TyFix wa de) de
preserve _ _ (EVar _) _ st = case st of {}
preserve _ _ (ELam _ _) _ st = case st of {}
preserve _ _ (ETLam _) _ st = case st of {}
preserve _ _ (ECon _ _ _ _) _ st = case st of {}
