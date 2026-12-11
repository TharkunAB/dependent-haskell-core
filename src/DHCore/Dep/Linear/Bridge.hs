{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Bridge between kernel multiplicities in "DHCore.Dep.Syntax" ('TMultiplicity',
'TMultOne', 'TMultMany', 'TMultMul', 'SubMultCo', 'Sig') and the graded usage
calculus of "DHCore.Dep.Linear.Mult" and "DHCore.Dep.Linear.Usage".

See Note [Bridging kernel multiplicities to UsageOk].
-}
module DHCore.Dep.Linear.Bridge (
    -- * Exact syntactic bridge between kernel Ty and Mult
    tyToMult (..),
    multToTy (..),
    tyToMultMultToTy,
    multToTyShift,
    subLevel (..),
    tyToMultAt (..),

    -- * SubMultCo endpoint projections
    subMultCoLhs (..),
    subMultCoRhs (..),

    -- * Kernel type and signature erasure to LTy and LinSig
    eraseMultTy (..),
    eraseLinearSlots (..),
    eraseLinearCon (..),
    eraseLinearDecl (..),
    eraseLinearSig (..),
    checkSubLTy,

    -- * Syntax-directed kernel usage checker
    CheckedAltsR (..),
    CheckedLitAlts (..),
    CheckedClosedLinear (..),
    synthLinearExpr,
    checkLinearExpr,
    checkLinearClosed,
) where

import DHCore.Dep.Linear.Mult
import DHCore.Dep.Linear.Usage
import DHCore.Dep.Sig (Con (..), Decl (..), Found (..), Is (..), Sig, Slot (..), lookupAt, slotOrder (..))
import DHCore.Dep.Syntax (
    ConSpine (..),
    Expr (..),
    RArg (..),
    SlotTag (..),
    SubMultCo (..),
    TermMode (..),
    Ty (..),
    shiftTy (..),
    substParams (..),
    tConSpine (..),
 )
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Bridging kernel multiplicities to UsageOk]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In Phase 1, multiplicities live in kernel 'Ty' at kind @KTy TMultiplicity@
('TMultOne', 'TMultMany', 'TMultMul', and 'TVar' for multiplicity variables),
while one-way weakening lives in 'SubMultCo' / 'ESubMult'.

This module connects the kernel syntax directly to "DHCore.Dep.Linear.Usage":

  1. 'tyToMult' and 'multToTy' form an exact section-retraction pair
     ('tyToMultMultToTy') on syntactic multiplicities.
  2. 'tyToMultAt' converts de Bruijn indices to de Bruijn levels using the
     current binder depth so that a multiplicity variable bound once by
     'TAll' / 'ETLam' maps to the same 'MVar' under any number of intervening
     lambda, let, case, or coercion binders.
  3. 'eraseMultTy' erases kernel 'Ty' to 'LTy' while unfolding transparent
     newtypes ('MkNewDecl') up to a finite fuel bound, so linear newtypes such
     as @newtype LTrans f s1 s2 a = MkLTrans (f s1 %1 -> (a, f s2))@ map to
     their underlying linear function skeletons across 'ECastR'.
  4. 'checkLinearExpr' and 'checkLinearClosed' read the kernel multiplicity
     annotations directly from 'ELam', 'ELamR', 'ELet', 'ECase', 'ECaseR',
     'EUnpack', 'EUnpackPack', and 'ESubMult' and construct a verified
     'UsageOk' derivation.
-}

-- ---------------------------------------------------------------------------
-- 1. Syntactic bridge between Ty and Mult
-- ---------------------------------------------------------------------------

-- | Combine two optional multiplicities with 'MMul'.
liftMultMul :: Maybe Mult -> Maybe Mult -> Maybe Mult
liftMultMul (Just mp) (Just mq) = Just (MMul mp mq)
liftMultMul (Just _) Nothing = Nothing
liftMultMul Nothing _ = Nothing

-- | Parse a kernel multiplicity type into a syntactic 'Mult'.
tyToMult :: Ty -> Maybe Mult
tyToMult TMultOne = Just MOne
tyToMult TMultMany = Just MMany
tyToMult (TVar x) = Just (MVar x)
tyToMult (TMultMul p q) = liftMultMul (tyToMult p) (tyToMult q)
tyToMult TMatchability = Nothing
tyToMult TMultiplicity = Nothing
tyToMult (TArr _ _ _ _ _) = Nothing
tyToMult (TAll _ _ _ _) = Nothing
tyToMult (TExists _ _ _) = Nothing
tyToMult (TPi _ _ _ _ _) = Nothing
tyToMult (TCoArr _ _ _) = Nothing
tyToMult (TCoArrR _ _ _) = Nothing
tyToMult (TCon _) = Nothing
tyToMult (TFam _ _) = Nothing
tyToMult (THidden _) = Nothing
tyToMult (TPrim _) = Nothing
tyToMult (TSolo _) = Nothing
tyToMult (TApp _ _) = Nothing
tyToMult (TCast _ _) = Nothing
tyToMult (TCApp _ _) = Nothing
tyToMult (TPro _ _ _ _) = Nothing
tyToMult (TTm _) = Nothing
tyToMult TSize = Nothing
tyToMult TExtSize = Nothing
tyToMult TSize0 = Nothing
tyToMult (TSizeUp _) = Nothing
tyToMult (TSizeMax _ _) = Nothing
tyToMult (TSizeFin _) = Nothing
tyToMult TSizeInfty = Nothing
tyToMult (TSizeLt _ _ _) = Nothing
tyToMult (TSizeLe _ _ _) = Nothing
tyToMult (TSizeSub _ _) = Nothing
tyToMult (TDelayed _ _ _) = Nothing
tyToMult (TSizeArr _ _) = Nothing

-- | Embed a syntactic 'Mult' back into a kernel 'Ty'.
multToTy :: Mult -> Ty
multToTy MOne = TMultOne
multToTy MMany = TMultMany
multToTy (MVar x) = TVar x
multToTy (MMul p q) = TMultMul (multToTy p) (multToTy q)

-- | Round-trip law: 'tyToMult' inverts 'multToTy' on every 'Mult'.
tyToMultMultToTy :: foreach (m :: Mult) -> tyToMult (multToTy m) :~: Just m
tyToMultMultToTy MOne = Refl
tyToMultMultToTy MMany = Refl
tyToMultMultToTy (MVar _) = Refl
tyToMultMultToTy (MMul p q) = case tyToMultMultToTy p of
    Refl -> case tyToMultMultToTy q of Refl -> Refl

-- | Shifting commutes with 'multToTy'.
multToTyShift :: foreach (c :: Nat) (m :: Mult) -> shiftTy c (multToTy m) :~: multToTy (shiftMult c m)
multToTyShift _ MOne = Refl
multToTyShift _ MMany = Refl
multToTyShift _ (MVar _) = Refl
multToTyShift c (MMul p q) = case multToTyShift c p of
    Refl -> case multToTyShift c q of Refl -> Refl

-- | Convert de Bruijn index @x@ at binder depth @depth@ to a de Bruijn level.
subLevel :: Nat -> Nat -> Nat
subLevel (Succ d) Zero = d
subLevel (Succ d) (Succ x) = subLevel d x
subLevel Zero x = x

-- | Parse a kernel multiplicity type at binder depth @depth@ using de Bruijn levels.
tyToMultAt :: Nat -> Ty -> Maybe Mult
tyToMultAt _ TMultOne = Just MOne
tyToMultAt _ TMultMany = Just MMany
tyToMultAt depth (TVar x) = Just (MVar (subLevel depth x))
tyToMultAt depth (TMultMul p q) = case tyToMultAt depth p of
    Just mp -> case tyToMultAt depth q of
        Just mq -> Just (MMul mp mq)
        Nothing -> Nothing
    Nothing -> Nothing
tyToMultAt _ _ = Nothing

-- ---------------------------------------------------------------------------
-- 2. SubMultCo endpoints
-- ---------------------------------------------------------------------------

-- | Syntactic left endpoint of a 'SubMultCo'.
subMultCoLhs :: SubMultCo -> Ty
subMultCoLhs (SMCoRefl t) = t
subMultCoLhs (SMCoOne tm mf _ a b) = TArr tm mf TMultOne a b
subMultCoLhs (SMCoArr tm mf mp sc1 sc2) = TArr tm mf mp (subMultCoRhs sc1) (subMultCoLhs sc2)
subMultCoLhs (SMCoAll tm mf k sc) = TAll tm mf k (subMultCoLhs sc)
subMultCoLhs (SMCoPi tm vis mp a sc) = TPi tm vis mp a (subMultCoLhs sc)
subMultCoLhs (SMCoTrans sc1 _) = subMultCoLhs sc1

-- | Syntactic right endpoint of a 'SubMultCo'.
subMultCoRhs :: SubMultCo -> Ty
subMultCoRhs (SMCoRefl t) = t
subMultCoRhs (SMCoOne tm mf w a b) = TArr tm mf w a b
subMultCoRhs (SMCoArr tm mf mp sc1 sc2) = TArr tm mf mp (subMultCoLhs sc1) (subMultCoRhs sc2)
subMultCoRhs (SMCoAll tm mf k sc) = TAll tm mf k (subMultCoRhs sc)
subMultCoRhs (SMCoPi tm vis mp a sc) = TPi tm vis mp a (subMultCoRhs sc)
subMultCoRhs (SMCoTrans _ sc2) = subMultCoRhs sc2

-- ---------------------------------------------------------------------------
-- 3. Kernel type and signature erasure to LTy and LinSig
-- ---------------------------------------------------------------------------

-- | Length of a list as a Peano 'Nat'.
lenList :: List a -> Nat
lenList [] = Zero
lenList (_ : xs) = Succ (lenList xs)

{- | Erase a kernel 'Ty' at binder depth @depth@ to an 'LTy', unfolding newtypes
('MkNewDecl') up to @fuel@ steps.
-}
eraseMultTy :: Nat -> Sig -> Nat -> Ty -> Maybe LTy
eraseMultTy fuel sig depth t = case t of
    TMatchability -> Just LMatch
    TMultiplicity -> Just LMult
    TMultOne -> Just LBase
    TMultMany -> Just LBase
    TMultMul _ _ -> Just LBase
    TPrim _ -> Just LBase
    TSolo _ -> Nothing
    TVar _ -> Just LBase
    TFam _ _ -> Just LBase
    THidden _ -> Just LBase
    TCast _ _ -> Just LBase
    TCApp _ _ -> Just LBase
    TPro _ _ _ _ -> Just LBase
    TTm _ -> Just LBase
    TSize -> Just LBase
    TExtSize -> Just LBase
    TSize0 -> Just LBase
    TSizeUp _ -> Just LBase
    TSizeMax _ _ -> Just LBase
    TSizeFin _ -> Just LBase
    TSizeInfty -> Just LBase
    TSizeLt _ _ _ -> Just LBase
    TSizeLe _ _ _ -> Just LBase
    TSizeSub _ _ -> Just LBase
    TDelayed _ _ _ -> Just LBase
    TSizeArr _ _ -> Just LBase
    TArr _ _ mp a b -> case tyToMultAt depth mp of
        Just m -> case eraseMultTy fuel sig depth a of
            Just la -> case eraseMultTy fuel sig depth b of
                Just lb -> Just (LArr m la lb)
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    TPi _ _ mp a b -> case tyToMultAt depth mp of
        Just m -> case eraseMultTy fuel sig depth a of
            Just la -> case eraseMultTy fuel sig (Succ depth) b of
                Just lb -> Just (LArr m la lb)
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    TAll _ _ _ b -> case eraseMultTy fuel sig (Succ depth) b of
        Just lb -> Just (LAll lb)
        Nothing -> Nothing
    TExists _ _ b -> case eraseMultTy fuel sig (Succ depth) b of
        Just lb -> Just (LExists lb)
        Nothing -> Nothing
    TCoArr _ _ b -> case eraseMultTy fuel sig (Succ depth) b of
        Just lb -> Just (LCoArr lb)
        Nothing -> Nothing
    TCoArrR _ _ b -> case eraseMultTy fuel sig (Succ depth) b of
        Just lb -> Just (LCoArr lb)
        Nothing -> Nothing
    TCon d -> eraseConSpine fuel sig depth d []
    TApp _ _ -> case tConSpine t of
        IsConSpine d args -> eraseConSpine fuel sig depth d args
        NoConSpine -> Just LBase
        IsCastSpine -> Just LBase

-- | Erase a type-constructor application spine, unfolding newtypes with @fuel@.
eraseConSpine :: Nat -> Sig -> Nat -> Nat -> List Ty -> Maybe LTy
eraseConSpine fuel sig depth d args = case lookupAt sig d of
    Just (Found (MkDecl _ _) _) -> Just (LCon d)
    Just (Found (MkCoDecl _ _) _) -> Just (LCon d)
    Just (Found (MkNewDecl _ rep) _) -> case fuel of
        Zero -> Nothing
        Succ fuel' -> eraseMultTy fuel' sig depth (substParams args rep)
    Just (Found (MkFamilyDecl _ _ _) _) -> Just LBase
    Nothing -> Nothing

-- | Erase the runtime fields of a constructor telescope to 'LinField's.
eraseLinearSlots :: Nat -> Sig -> Nat -> List Slot -> Maybe (List LinField)
eraseLinearSlots _ _ _ [] = Just []
eraseLinearSlots fuel sig depth (sl : slots) = case sl of
    SEx _ -> eraseLinearSlots fuel sig (Succ depth) slots
    SEq _ -> eraseLinearSlots fuel sig (Succ depth) slots
    SEqR _ -> eraseLinearSlots fuel sig depth slots
    SSizeOrd _ _ _ _ -> eraseLinearSlots fuel sig depth slots
    SPrimField _ -> case eraseLinearSlots fuel sig depth slots of
        Just rest -> Just (MkLinField MMany LBase : rest)
        Nothing -> Nothing
    SField mp fTy -> case tyToMultAt depth mp of
        Just m -> case eraseMultTy fuel sig depth fTy of
            Just lf -> case eraseLinearSlots fuel sig (Succ depth) slots of
                Just rest -> Just (MkLinField m lf : rest)
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing

-- | Erase one constructor declaration into a 'LinCon'.
eraseLinearCon :: Nat -> Sig -> Nat -> Con -> Maybe LinCon
eraseLinearCon fuel sig depth (MkCon slots) = case eraseLinearSlots fuel sig depth slots of
    Just fs -> Just (MkLinCon (slotOrder slots) fs)
    Nothing -> Nothing

-- | Erase all constructors of an algebraic datatype.
eraseLinearCons :: Nat -> Sig -> Nat -> List Con -> Maybe LinDecl
eraseLinearCons _ _ _ [] = Just []
eraseLinearCons fuel sig depth (c : cs) = case eraseLinearCon fuel sig depth c of
    Just lc -> case eraseLinearCons fuel sig depth cs of
        Just lcs -> Just (lc : lcs)
        Nothing -> Nothing
    Nothing -> Nothing

-- | Erase one kernel 'Decl' into a 'LinDecl' (newtypes and families have empty constructor lists).
eraseLinearDecl :: Nat -> Sig -> Decl -> Maybe LinDecl
eraseLinearDecl fuel sig (MkDecl ks cs) = eraseLinearCons fuel sig (lenList ks) cs
eraseLinearDecl fuel sig (MkCoDecl ks cs) = eraseLinearCons fuel sig (lenList ks) cs
eraseLinearDecl _ _ (MkNewDecl _ _) = Just []
eraseLinearDecl _ _ (MkFamilyDecl _ _ _) = Just []

-- | Erase a list of declarations against the full signature @sig@.
eraseLinearDecls :: Nat -> Sig -> List Decl -> Maybe LinSig
eraseLinearDecls _ _ [] = Just []
eraseLinearDecls fuel sig (d : ds) = case eraseLinearDecl fuel sig d of
    Just ld -> case eraseLinearDecls fuel sig ds of
        Just lds -> Just (ld : lds)
        Nothing -> Nothing
    Nothing -> Nothing

-- | Erase a full kernel 'Sig' into a 'LinSig'.
eraseLinearSig :: Nat -> Sig -> Maybe LinSig
eraseLinearSig fuel sig = eraseLinearDecls fuel sig sig

-- ---------------------------------------------------------------------------
-- 4. Decidable SubLTy checker driven by SubMultCo
-- ---------------------------------------------------------------------------

-- | Verify that a kernel 'SubMultCo' witnesses @SubLTy sc a b@.
checkSubLTy ::
    Nat ->
    Sig ->
    Nat ->
    foreach (sc :: SubMultCo) (a :: LTy) (b :: LTy) ->
    Maybe (SubLTy sc a b)
checkSubLTy _ _ _ (SMCoRefl _) a b = case eqLTy a b of
    Just Refl -> Just SLTCRefl
    Nothing -> Nothing
checkSubLTy _ _ depth (SMCoOne _ _ wTy _ _) a b = case a of
    LArr MOne a1 b1 -> case b of
        LArr w a2 b2 -> case tyToMultAt depth wTy of
            Just w' -> case eqMult w w' of
                Just Refl -> case eqLTy a1 a2 of
                    Just Refl -> case eqLTy b1 b2 of
                        Just Refl -> Just (SLTCOne SMOne)
                        Nothing -> Nothing
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        _ -> Nothing
    _ -> Nothing
checkSubLTy fuel sig depth (SMCoArr _ _ mpTy sc1 sc2) a b = case a of
    LArr m1 a1 b1 -> case b of
        LArr m2 a2 b2 -> case tyToMultAt depth mpTy of
            Just m' -> case eqMult m1 m2 of
                Just Refl -> case eqMult m1 m' of
                    Just Refl -> case checkSubLTy fuel sig depth sc1 a2 a1 of
                        Just s1 -> case checkSubLTy fuel sig depth sc2 b1 b2 of
                            Just s2 -> Just (SLTCArr s1 s2)
                            Nothing -> Nothing
                        Nothing -> Nothing
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        _ -> Nothing
    _ -> Nothing
checkSubLTy fuel sig depth (SMCoAll _ _ _ sc) a b = case a of
    LAll b1 -> case b of
        LAll b2 -> case checkSubLTy fuel sig (Succ depth) sc b1 b2 of
            Just s -> Just (SLTCAll s)
            Nothing -> Nothing
        _ -> Nothing
    _ -> Nothing
checkSubLTy fuel sig depth (SMCoPi _ _ mpTy _ sc) a b = case a of
    LArr m1 a1 b1 -> case b of
        LArr m2 a2 b2 -> case tyToMultAt depth mpTy of
            Just m' -> case eqMult m1 m2 of
                Just Refl -> case eqMult m1 m' of
                    Just Refl -> case eqLTy a1 a2 of
                        Just Refl -> case checkSubLTy fuel sig (Succ depth) sc b1 b2 of
                            Just s -> Just (SLTCPi s)
                            Nothing -> Nothing
                        Nothing -> Nothing
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        _ -> Nothing
    _ -> Nothing
checkSubLTy fuel sig depth (SMCoTrans sc1 sc2) a b = case eraseMultTy fuel sig depth (subMultCoRhs sc1) of
    Just mid -> case checkSubLTy fuel sig depth sc1 a mid of
        Just s1 -> case checkSubLTy fuel sig depth sc2 mid b of
            Just s2 -> Just (SLTCTrans (Is mid) s1 s2)
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing

-- ---------------------------------------------------------------------------
-- 5. Full syntax-directed kernel usage checker
-- ---------------------------------------------------------------------------

-- | Verified output of checking retained case alternatives.
data CheckedAltsR (lsig :: LinSig) (env :: LEnv) (q :: Mult) (cs :: List LinCon) (alts :: List Expr) (r :: LTy) where
    CheckedAltsR ::
        foreach (delta :: UsageCtx) ->
        AltsRUsageOk lsig env q cs alts r delta ->
        CheckedAltsR lsig env q cs alts r

-- | Verified output of checking literal case branches.
data CheckedLitAlts (lsig :: LinSig) (env :: LEnv) (q :: Mult) (arms :: List Expr) (r :: LTy) where
    CheckedLitAlts ::
        foreach (delta :: UsageCtx) ->
        LitAltsUsageOk lsig env q arms r delta ->
        CheckedLitAlts lsig env q arms r

-- | Verified output of 'checkLinearClosed' for a closed kernel expression.
data CheckedClosedLinear (e :: Expr) where
    CheckedClosedLinear ::
        foreach (lsig :: LinSig) (a :: LTy) ->
        UsageOk lsig [] e a [] ->
        CheckedClosedLinear e

-- | Check constructor fields using the full kernel checker.
checkLinearFields ::
    Nat ->
    Sig ->
    Nat ->
    foreach (lsig :: LinSig) (env :: LEnv) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (fs :: List LinField) (es :: List Expr) ->
    Maybe (CheckedFields lsig env ord xs kos fs es)
checkLinearFields fuel sig depth lsig env ord xs kos fs es = case ord of
    [] -> case xs of
        [] -> case kos of
            [] -> case fs of
                [] -> case es of
                    [] -> Just (CheckedFields (zeroCtx env) (FUsNil (Is env)))
                    _ -> Nothing
                _ -> Nothing
            _ -> Nothing
        _ -> Nothing
    TagTy : ord' -> case xs of
        _ : xs' -> case checkLinearFields fuel sig depth lsig env ord' xs' kos fs es of
            Just (CheckedFields d dr) -> Just (CheckedFields d (FUsTy dr))
            Nothing -> Nothing
        [] -> Nothing
    TagTyK : ord' -> case xs of
        _ : xs' -> case checkLinearFields fuel sig depth lsig env ord' xs' kos fs es of
            Just (CheckedFields d dr) -> Just (CheckedFields d (FUsTyK dr))
            Nothing -> Nothing
        [] -> Nothing
    TagTyArr : ord' -> case xs of
        _ : xs' -> case checkLinearFields fuel sig depth lsig env ord' xs' kos fs es of
            Just (CheckedFields d dr) -> Just (CheckedFields d (FUsTyArr dr))
            Nothing -> Nothing
        [] -> Nothing
    TagCo : ord' -> case kos of
        _ : kos' -> case checkLinearFields fuel sig depth lsig env ord' xs kos' fs es of
            Just (CheckedFields d dr) -> Just (CheckedFields d (FUsCo dr))
            Nothing -> Nothing
        [] -> Nothing
    TagTm : ord' -> case fs of
        MkLinField m a : fs' -> case es of
            e : es' -> case checkLinearExpr fuel sig depth lsig env e a of
                Just (CheckedUsage de d) -> case checkLinearFields fuel sig depth lsig env ord' xs kos fs' es' of
                    Just (CheckedFields dr drs) -> Just (CheckedFields (addCtx (scaleCtx m de) dr) (FUsTm (Is m) d drs))
                    Nothing -> Nothing
                Nothing -> Nothing
            [] -> Nothing
        [] -> Nothing
    TagPrim : ord' -> case fs of
        MkLinField m a : fs' -> case a of
            LBase -> case es of
                e : es' -> case checkLinearExpr fuel sig depth lsig env e LBase of
                    Just (CheckedUsage de d) -> case checkLinearFields fuel sig depth lsig env ord' xs kos fs' es' of
                        Just (CheckedFields dr drs) -> Just (CheckedFields (addCtx (scaleCtx m de) dr) (FUsPrim (Is m) d drs))
                        Nothing -> Nothing
                    Nothing -> Nothing
                [] -> Nothing
            _ -> Nothing
        [] -> Nothing

-- | Check ordinary case alternatives at multiplicity @q@.
checkLinearAlts ::
    Nat ->
    Sig ->
    Nat ->
    foreach (lsig :: LinSig) (env :: LEnv) (q :: Mult) (cs :: List LinCon) (alts :: List Expr) (r :: LTy) ->
    Maybe (CheckedAlts lsig env q cs alts r)
checkLinearAlts fuel sig depth lsig env q cs alts r = case cs of
    [] -> case alts of
        [] -> Just (CheckedAlts (zeroCtx env) (AUsEmpty (zeroCtxBF env) (zeroCtxLen env)))
        _ -> Nothing
    c1 : csRest -> case c1 of
        MkLinCon ord fs -> case csRest of
            [] -> case alts of
                alt : altsRest -> case altsRest of
                    [] -> case checkLinearExpr fuel sig depth lsig env alt (altLTy q ord fs r) of
                        Just (CheckedUsage d da) -> Just (CheckedAlts d (AUsOne da))
                        Nothing -> Nothing
                    _ -> Nothing
                [] -> Nothing
            c2 : cs2 -> case alts of
                alt : altsRest -> case altsRest of
                    a2 : alts2 -> case checkLinearExpr fuel sig depth lsig env alt (altLTy q ord fs r) of
                        Just (CheckedUsage d1 da1) -> case checkLinearAlts fuel sig depth lsig env q (c2 : cs2) (a2 : alts2) r of
                            Just (CheckedAlts d2 dar) -> Just (CheckedAlts (supCtx d1 d2) (AUsCons da1 dar))
                            Nothing -> Nothing
                        Nothing -> Nothing
                    [] -> Nothing
                [] -> Nothing

-- | Check retained case alternatives at multiplicity @q@.
checkLinearAltsR ::
    Nat ->
    Sig ->
    Nat ->
    foreach (lsig :: LinSig) (env :: LEnv) (q :: Mult) (cs :: List LinCon) (alts :: List Expr) (r :: LTy) ->
    Maybe (CheckedAltsR lsig env q cs alts r)
checkLinearAltsR fuel sig depth lsig env q cs alts r = case cs of
    [] -> case alts of
        [] -> Just (CheckedAltsR (zeroCtx env) (ARUsEmpty (zeroCtxBF env) (zeroCtxLen env)))
        _ -> Nothing
    c1 : csRest -> case c1 of
        MkLinCon ord fs -> case csRest of
            [] -> case alts of
                alt : altsRest -> case altsRest of
                    [] -> case checkLinearExpr fuel sig depth lsig env alt (altRLTy q ord fs r) of
                        Just (CheckedUsage d da) -> Just (CheckedAltsR d (ARUsOne da))
                        Nothing -> Nothing
                    _ -> Nothing
                [] -> Nothing
            c2 : cs2 -> case alts of
                alt : altsRest -> case altsRest of
                    a2 : alts2 -> case checkLinearExpr fuel sig depth lsig env alt (altRLTy q ord fs r) of
                        Just (CheckedUsage d1 da1) -> case checkLinearAltsR fuel sig depth lsig env q (c2 : cs2) (a2 : alts2) r of
                            Just (CheckedAltsR d2 dar) -> Just (CheckedAltsR (supCtx d1 d2) (ARUsCons da1 dar))
                            Nothing -> Nothing
                        Nothing -> Nothing
                    [] -> Nothing
                [] -> Nothing

-- | Check literal case branches at multiplicity @q@.
checkLinearLitAlts ::
    Nat ->
    Sig ->
    Nat ->
    foreach (lsig :: LinSig) (env :: LEnv) (q :: Mult) (arms :: List Expr) (def :: Expr) (r :: LTy) ->
    Maybe (CheckedLitAlts lsig env q (appendDef arms def) r)
checkLinearLitAlts fuel sig depth lsig env q arms def r = case arms of
    [] -> case checkLinearExpr fuel sig (Succ depth) lsig (LETerm LBase : env) def r of
        Just (CheckedUsage (d0 : dd) d) -> case checkSubUsage d0 (UMult q) of
            Just sub -> Just (CheckedLitAlts dd (LUsNil d sub))
            Nothing -> Nothing
        _ -> Nothing
    arm : rest -> case checkLinearExpr fuel sig (Succ depth) lsig (LETerm LBase : env) arm r of
        Just (CheckedUsage (d0 : da) d) -> case checkSubUsage d0 (UMult q) of
            Just sub -> case rest of
                [] -> case checkLinearLitAlts fuel sig depth lsig env q [] def r of
                    Just (CheckedLitAlts dr dRest) -> Just (CheckedLitAlts (supCtx da dr) (LUsCons d sub dRest))
                    Nothing -> Nothing
                a2 : rest2 -> case checkLinearLitAlts fuel sig depth lsig env q (a2 : rest2) def r of
                    Just (CheckedLitAlts dr dRest) -> Just (CheckedLitAlts (supCtx da dr) (LUsCons d sub dRest))
                    Nothing -> Nothing
            Nothing -> Nothing
        _ -> Nothing

-- | Bidirectional synthesis for kernel expressions using 'Sig' and syntax multiplicities.
synthLinearExpr ::
    Nat ->
    Sig ->
    Nat ->
    foreach (lsig :: LinSig) (env :: LEnv) (e :: Expr) ->
    Maybe (SynthUsage lsig env e)
synthLinearExpr fuel sig depth lsig env e = case e of
    EVar x -> case lookupAt env x of
        Just (Found (LETerm a) l) -> Just (SynthUsage a (singleCtx env x) (UVar (Is env) (Is x) l))
        _ -> Nothing
    EMatch _ -> Just (SynthUsage LMatch (zeroCtx env) (UMatch (Is env)))
    EMultOne -> Just (SynthUsage LMult (zeroCtx env) (UMultOne (Is env)))
    EMultMany -> Just (SynthUsage LMult (zeroCtx env) (UMultMany (Is env)))
    EMultMul p q -> case checkLinearExpr fuel sig depth lsig env p LMult of
        Just (CheckedUsage dp dP) -> case checkLinearExpr fuel sig depth lsig env q LMult of
            Just (CheckedUsage dq dQ) -> Just (SynthUsage LMult (addCtx dp dq) (UMultMul dP dQ))
            Nothing -> Nothing
        Nothing -> Nothing
    ELit _ -> Just (SynthUsage LBase (zeroCtx env) (ULit (Is env)))
    EApp f arg -> case synthLinearExpr fuel sig depth lsig env f of
        Just (SynthUsage (LArr pm a r) df dF) -> case checkLinearExpr fuel sig depth lsig env arg a of
            Just (CheckedUsage da dA) -> Just (SynthUsage r (addCtx df (scaleCtx pm da)) (UApp (Is pm) dF dA))
            Nothing -> Nothing
        _ -> Nothing
    ETApp e0 _ -> case synthLinearExpr fuel sig depth lsig env e0 of
        Just (SynthUsage (LAll r) d dE) -> Just (SynthUsage r d (UTApp dE))
        _ -> Nothing
    ECoApp e0 _ -> case synthLinearExpr fuel sig depth lsig env e0 of
        Just (SynthUsage (LCoArr r) d dE) -> Just (SynthUsage r d (UCoApp dE))
        _ -> Nothing
    ECoAppR e0 _ -> case synthLinearExpr fuel sig depth lsig env e0 of
        Just (SynthUsage (LCoArr r) d dE) -> Just (SynthUsage r d (UCoAppR dE))
        _ -> Nothing
    ECast e0 _ -> case synthLinearExpr fuel sig depth lsig env e0 of
        Just (SynthUsage a d dE) -> Just (SynthUsage a d (UCast dE))
        Nothing -> Nothing
    ECastR e0 _ -> case synthLinearExpr fuel sig depth lsig env e0 of
        Just (SynthUsage a d dE) -> Just (SynthUsage a d (UCastR dE))
        Nothing -> Nothing
    ESubMult e0 sc -> case synthLinearExpr fuel sig depth lsig env e0 of
        Just (SynthUsage a d dE) -> case eraseMultTy fuel sig depth (subMultCoRhs sc) of
            Just b -> case checkSubLTy fuel sig depth sc a b of
                Just sub -> Just (SynthUsage b d (USubMult sub dE))
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    ECon d i _ ord xs kos es -> case lookupAt lsig d of
        Just (Found cs ld) -> case lookupAt cs i of
            Just (Found (MkLinCon ord' fs) li) -> case eqSlotTags ord' ord of
                Just Refl -> case checkLinearFields fuel sig depth lsig env ord xs kos fs es of
                    Just (CheckedFields delta dfs) -> Just (SynthUsage (LCon d) delta (UCon ld li dfs))
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    ECase qm scrut rTy alts -> case (tyToMultAt depth qm, eraseMultTy fuel sig depth rTy) of
        (Just q, Just r) -> case synthLinearExpr fuel sig depth lsig env scrut of
            Just (SynthUsage (LCon d) ds dS) -> case lookupAt lsig d of
                Just (Found cs ld) -> case checkLinearAlts fuel sig depth lsig env q cs alts r of
                    Just (CheckedAlts da dA) -> Just (SynthUsage r (addCtx (scaleCtx q ds) da) (UCase (Is q) ld dS dA))
                    Nothing -> Nothing
                Nothing -> Nothing
            _ -> Nothing
        _ -> Nothing
    ECaseR qm _ scrut _ rTy alts -> case (tyToMultAt depth qm, eraseMultTy fuel sig depth rTy) of
        (Just q, Just r) -> case synthLinearExpr fuel sig depth lsig env scrut of
            Just (SynthUsage (LCon d) ds dS) -> case lookupAt lsig d of
                Just (Found cs ld) -> case checkLinearAltsR fuel sig depth lsig env q cs alts r of
                    Just (CheckedAltsR da dA) -> Just (SynthUsage r (addCtx (scaleCtx q ds) da) (UCaseR (Is q) ld dS dA))
                    Nothing -> Nothing
                Nothing -> Nothing
            _ -> Nothing
        _ -> Nothing
    ELet mp aTy rhs body -> case (tyToMultAt depth mp, eraseMultTy fuel sig depth aTy) of
        (Just pm, Just la) -> case checkLinearExpr fuel sig depth lsig env rhs la of
            Just (CheckedUsage de dE) -> case synthLinearExpr fuel sig (Succ depth) lsig (LETerm la : env) body of
                Just (SynthUsage r (d0 : db) dB) -> case (checkSubUsage d0 (UMult pm), checkLetTermVarOk pm body) of
                    (Just sub, Just ltv) -> Just (SynthUsage r (addCtx db (scaleCtx pm de)) (ULet (Is pm) (Is body) dE dB sub ltv))
                    _ -> Nothing
                _ -> Nothing
            Nothing -> Nothing
        _ -> Nothing
    EFix aTy body -> case eraseMultTy fuel sig depth aTy of
        Just la -> case checkLinearExpr fuel sig (Succ depth) lsig (LETerm la : env) body la of
            Just (CheckedUsage (_ : de) dE) -> Just (SynthUsage la (scaleCtx MMany de) (UFix dE))
            _ -> Nothing
        Nothing -> Nothing
    EPack schema _ payload -> case eraseMultTy fuel sig depth schema of
        Just (LExists inner) -> case checkLinearExpr fuel sig depth lsig env payload inner of
            Just (CheckedUsage d dp) -> Just (SynthUsage (LExists inner) d (UPack dp))
            Nothing -> Nothing
        _ -> Nothing
    EPrivateField _ _ cur -> case synthLinearExpr fuel sig depth lsig env cur of
        Just (SynthUsage (LExists a) d dc) -> Just (SynthUsage a d (UPrivateField dc))
        _ -> Nothing
    EObservedField _ cur _ -> case synthLinearExpr fuel sig depth lsig env cur of
        Just (SynthUsage (LExists a) d dc) -> Just (SynthUsage a d (UObservedField dc))
        _ -> Nothing
    _ -> Nothing

-- | Syntax-directed kernel usage checker driven by kernel 'Sig' and syntax multiplicities.
checkLinearExpr ::
    Nat ->
    Sig ->
    Nat ->
    foreach (lsig :: LinSig) (env :: LEnv) (e :: Expr) (a :: LTy) ->
    Maybe (CheckedUsage lsig env e a)
checkLinearExpr fuel sig depth lsig env e a = case e of
    EVar x -> case lookupAt env x of
        Just (Found (LETerm a') l) -> case eqLTy a' a of
            Just Refl -> Just (CheckedUsage (singleCtx env x) (UVar (Is env) (Is x) l))
            Nothing -> Nothing
        _ -> Nothing
    EMatch _ -> case a of
        LMatch -> Just (CheckedUsage (zeroCtx env) (UMatch (Is env)))
        _ -> Nothing
    EMultOne -> case a of
        LMult -> Just (CheckedUsage (zeroCtx env) (UMultOne (Is env)))
        _ -> Nothing
    EMultMany -> case a of
        LMult -> Just (CheckedUsage (zeroCtx env) (UMultMany (Is env)))
        _ -> Nothing
    EMultMul p q -> case a of
        LMult -> case checkLinearExpr fuel sig depth lsig env p LMult of
            Just (CheckedUsage dp dP) -> case checkLinearExpr fuel sig depth lsig env q LMult of
                Just (CheckedUsage dq dQ) -> Just (CheckedUsage (addCtx dp dq) (UMultMul dP dQ))
                Nothing -> Nothing
            Nothing -> Nothing
        _ -> Nothing
    ELit _ -> case a of
        LBase -> Just (CheckedUsage (zeroCtx env) (ULit (Is env)))
        _ -> Nothing
    ELam _ mp _ b -> case a of
        LArr pm dom r -> case tyToMultAt depth mp of
            Just mp' -> case eqMult pm mp' of
                Just Refl -> case checkLinearExpr fuel sig (Succ depth) lsig (LETerm dom : env) b r of
                    Just (CheckedUsage (d0 : db) d) -> case checkSubUsage d0 (UMult pm) of
                        Just sub -> Just (CheckedUsage db (ULam d sub))
                        Nothing -> Nothing
                    _ -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        _ -> Nothing
    ELamR _ _ mp _ b -> case a of
        LArr pm dom r -> case tyToMultAt depth mp of
            Just mp' -> case eqMult pm mp' of
                Just Refl -> case checkLinearExpr fuel sig (Succ depth) lsig (LETerm dom : env) b r of
                    Just (CheckedUsage (d0 : db) d) -> case checkSubUsage d0 (UMult pm) of
                        Just sub -> Just (CheckedUsage db (ULamR d sub))
                        Nothing -> Nothing
                    _ -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        _ -> Nothing
    EApp f arg -> case synthLinearExpr fuel sig depth lsig env f of
        Just (SynthUsage (LArr pm dom r') df dF) -> case eqLTy r' a of
            Just Refl -> case checkLinearExpr fuel sig depth lsig env arg dom of
                Just (CheckedUsage da dA) -> Just (CheckedUsage (addCtx df (scaleCtx pm da)) (UApp (Is pm) dF dA))
                Nothing -> Nothing
            Nothing -> Nothing
        _ -> Nothing
    ETLam _ _ b -> case a of
        LAll r -> case checkLinearExpr fuel sig (Succ depth) lsig (LEIrrel : env) b r of
            Just (CheckedUsage (d0 : db) d) -> case checkSubUsage d0 UZero of
                Just sub -> Just (CheckedUsage db (UTLam d sub))
                Nothing -> Nothing
            _ -> Nothing
        _ -> Nothing
    ETApp e0 _ -> case synthLinearExpr fuel sig depth lsig env e0 of
        Just (SynthUsage (LAll r') d dE) -> case eqLTy r' a of
            Just Refl -> Just (CheckedUsage d (UTApp dE))
            Nothing -> Nothing
        _ -> Nothing
    ECoLam _ _ b -> case a of
        LCoArr r -> case checkLinearExpr fuel sig (Succ depth) lsig (LEIrrel : env) b r of
            Just (CheckedUsage (d0 : db) d) -> case checkSubUsage d0 UZero of
                Just sub -> Just (CheckedUsage db (UCoLam d sub))
                Nothing -> Nothing
            _ -> Nothing
        _ -> Nothing
    ECoLamR _ _ b -> case a of
        LCoArr r -> case checkLinearExpr fuel sig (Succ depth) lsig (LEIrrel : env) b r of
            Just (CheckedUsage (d0 : db) d) -> case checkSubUsage d0 UZero of
                Just sub -> Just (CheckedUsage db (UCoLamR d sub))
                Nothing -> Nothing
            _ -> Nothing
        _ -> Nothing
    ECoApp e0 _ -> case synthLinearExpr fuel sig depth lsig env e0 of
        Just (SynthUsage (LCoArr r') d dE) -> case eqLTy r' a of
            Just Refl -> Just (CheckedUsage d (UCoApp dE))
            Nothing -> Nothing
        _ -> Nothing
    ECoAppR e0 _ -> case synthLinearExpr fuel sig depth lsig env e0 of
        Just (SynthUsage (LCoArr r') d dE) -> case eqLTy r' a of
            Just Refl -> Just (CheckedUsage d (UCoAppR dE))
            Nothing -> Nothing
        _ -> Nothing
    ECast e0 _ -> case checkLinearExpr fuel sig depth lsig env e0 a of
        Just (CheckedUsage d de) -> Just (CheckedUsage d (UCast de))
        Nothing -> Nothing
    ECastR e0 _ -> case checkLinearExpr fuel sig depth lsig env e0 a of
        Just (CheckedUsage d de) -> Just (CheckedUsage d (UCastR de))
        Nothing -> Nothing
    ESubMult e0 sc -> case eraseMultTy fuel sig depth (subMultCoLhs sc) of
        Just a0 -> case checkSubLTy fuel sig depth sc a0 a of
            Just sub -> case checkLinearExpr fuel sig depth lsig env e0 a0 of
                Just (CheckedUsage d de) -> Just (CheckedUsage d (USubMult sub de))
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    ECon d i _ ord xs kos es -> case a of
        LCon d' -> case eqNat d d' of
            Just Refl -> case lookupAt lsig d of
                Just (Found cs ld) -> case lookupAt cs i of
                    Just (Found (MkLinCon ord' fs) li) -> case eqSlotTags ord' ord of
                        Just Refl -> case checkLinearFields fuel sig depth lsig env ord xs kos fs es of
                            Just (CheckedFields delta dfs) -> Just (CheckedUsage delta (UCon ld li dfs))
                            Nothing -> Nothing
                        Nothing -> Nothing
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        _ -> Nothing
    ECase qm scrut _ alts -> case tyToMultAt depth qm of
        Just q -> case synthLinearExpr fuel sig depth lsig env scrut of
            Just (SynthUsage (LCon d) ds dS) -> case lookupAt lsig d of
                Just (Found cs ld) -> case checkLinearAlts fuel sig depth lsig env q cs alts a of
                    Just (CheckedAlts da dA) -> Just (CheckedUsage (addCtx (scaleCtx q ds) da) (UCase (Is q) ld dS dA))
                    Nothing -> Nothing
                Nothing -> Nothing
            _ -> Nothing
        Nothing -> Nothing
    ECaseR qm _ scrut _ _ alts -> case tyToMultAt depth qm of
        Just q -> case synthLinearExpr fuel sig depth lsig env scrut of
            Just (SynthUsage (LCon d) ds dS) -> case lookupAt lsig d of
                Just (Found cs ld) -> case checkLinearAltsR fuel sig depth lsig env q cs alts a of
                    Just (CheckedAltsR da dA) -> Just (CheckedUsage (addCtx (scaleCtx q ds) da) (UCaseR (Is q) ld dS dA))
                    Nothing -> Nothing
                Nothing -> Nothing
            _ -> Nothing
        Nothing -> Nothing
    ECaseMatch scrut _ m u -> case checkLinearExpr fuel sig depth lsig env scrut LMatch of
        Just (CheckedUsage ds dS) -> case checkLinearExpr fuel sig depth lsig env m a of
            Just (CheckedUsage dm dM) -> case checkLinearExpr fuel sig depth lsig env u a of
                Just (CheckedUsage du dU) -> Just (CheckedUsage (addCtx (scaleCtx MOne ds) (supCtx dm du)) (UCaseMatch (Is MOne) dS dM dU))
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    EIntAdd _ _ _ -> Nothing
    ESolo _ -> Nothing
    ECaseSolo _ _ -> Nothing
    ECaseLit scrut _ _ arms def -> case checkLinearExpr fuel sig depth lsig env scrut LBase of
        Just (CheckedUsage ds dS) -> case checkLinearLitAlts fuel sig depth lsig env MOne arms def a of
            Just (CheckedLitAlts da dA) -> Just (CheckedUsage (addCtx (scaleCtx MOne ds) da) (UCaseLit (Is MOne) (Is arms) (Is def) dS dA))
            Nothing -> case checkLinearLitAlts fuel sig depth lsig env MMany arms def a of
                Just (CheckedLitAlts da dA) -> Just (CheckedUsage (addCtx (scaleCtx MMany ds) da) (UCaseLit (Is MMany) (Is arms) (Is def) dS dA))
                Nothing -> Nothing
        Nothing -> Nothing
    ELet mp aTy rhs body -> case (tyToMultAt depth mp, eraseMultTy fuel sig depth aTy) of
        (Just pm, Just la) -> case checkLinearExpr fuel sig depth lsig env rhs la of
            Just (CheckedUsage de dE) -> case checkLinearExpr fuel sig (Succ depth) lsig (LETerm la : env) body a of
                Just (CheckedUsage (d0 : db) dB) -> case (checkSubUsage d0 (UMult pm), checkLetTermVarOk pm body) of
                    (Just sub, Just ltv) -> Just (CheckedUsage (addCtx db (scaleCtx pm de)) (ULet (Is pm) (Is body) dE dB sub ltv))
                    _ -> Nothing
                _ -> Nothing
            Nothing -> Nothing
        _ -> Nothing
    EFix _ e0 -> case checkLinearExpr fuel sig (Succ depth) lsig (LETerm a : env) e0 a of
        Just (CheckedUsage (_ : de) d) -> Just (CheckedUsage (scaleCtx MMany de) (UFix d))
        _ -> Nothing
    EPack _ _ payload -> case a of
        LExists inner -> case checkLinearExpr fuel sig depth lsig env payload inner of
            Just (CheckedUsage d dp) -> Just (CheckedUsage d (UPack dp))
            Nothing -> Nothing
        _ -> Nothing
    EUnpack qm _ p _ body -> case tyToMultAt depth qm of
        Just q -> case synthLinearExpr fuel sig depth lsig env p of
            Just (SynthUsage (LExists inner) dp dP) -> case checkLinearExpr fuel sig (Succ (Succ depth)) lsig (LETerm inner : LEIrrel : env) body a of
                Just (CheckedUsage (d0 : d1 : db) dB) -> case (checkSubUsage d0 (UMult q), checkSubUsage d1 UZero) of
                    (Just sub0, Just sub1) -> Just (CheckedUsage (addCtx db (scaleCtx q dp)) (UUnpack (Is q) dP dB sub0 sub1))
                    _ -> Nothing
                _ -> Nothing
            _ -> Nothing
        Nothing -> Nothing
    EUnpackPack qm _ _ payload body -> case tyToMultAt depth qm of
        Just q -> case synthLinearExpr fuel sig depth lsig env payload of
            Just (SynthUsage inner dp dP) -> case checkLinearExpr fuel sig (Succ (Succ depth)) lsig (LETerm inner : LEIrrel : env) body a of
                Just (CheckedUsage (d0 : d1 : db) dB) -> case (checkSubUsage d0 (UMult q), checkSubUsage d1 UZero) of
                    (Just sub0, Just sub1) -> Just (CheckedUsage (addCtx db (scaleCtx q dp)) (UUnpackPack (Is q) dP dB sub0 sub1))
                    _ -> Nothing
                _ -> Nothing
            _ -> Nothing
        Nothing -> Nothing
    EPrivateField _ _ cur -> case checkLinearExpr fuel sig depth lsig env cur (LExists a) of
        Just (CheckedUsage d dc) -> Just (CheckedUsage d (UPrivateField dc))
        Nothing -> Nothing
    EObservedField _ cur _ -> case checkLinearExpr fuel sig depth lsig env cur (LExists a) of
        Just (CheckedUsage d dc) -> Just (CheckedUsage d (UObservedField dc))
        Nothing -> Nothing
    EAbsurd _ _ -> Just (CheckedUsage (zeroCtx env) (UAbsurd (zeroCtxBF env) (zeroCtxLen env)))
    _ -> Nothing

-- | Check a closed kernel expression @e@ of kernel type @t@ against kernel signature @sig@.
checkLinearClosed ::
    Nat ->
    Sig ->
    foreach (e :: Expr) ->
    Ty ->
    Maybe (CheckedClosedLinear e)
checkLinearClosed fuel sig e t = case eraseLinearSig fuel sig of
    Just lsig -> case eraseMultTy fuel sig Zero t of
        Just lt -> case checkLinearExpr fuel sig Zero lsig [] e lt of
            Just (CheckedUsage [] d) -> Just (CheckedClosedLinear lsig lt d)
            _ -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
