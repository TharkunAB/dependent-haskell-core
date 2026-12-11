{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Two-sided multi-step parallel substitution lemmas (Appendix C, Lemma C.52)
for nominal ('ParNomStar') and representational ('ParRepStar') parallel
reduction, plus the corresponding two-sided joinability lemmas.
-}
module DHCore.Dep.AppendixC.ParExt (
    starNomSubst (..),
    starNomSubstL (..),
    starNomSubst2 (..),
    joinNomSubst2 (..),
    parRepSubstFixed (..),
    starRepSubst (..),
    starRepSubstL (..),
    starRepSubst2 (..),
    joinRepSubst2 (..),
) where

import DHCore.Dep.Context (Is (..), Is2 (..), lookupVal)
import DHCore.Dep.Erase (eraseTy (..), revAppendUs (..), revUs (..))
import DHCore.Dep.Par (
    ExprHead (..),
    JoinNom,
    JoinRep,
    ParNom (..),
    ParNomStar,
    ParRep (..),
    ParRepStar,
    ParRole (..),
    ParRoleArgs (..),
    ParsNom (..),
    ParsRep (..),
    joinNomSubst2 (..),
    parNomRefl,
    parNomSubst,
    parNomTarget,
    parNomToRep,
    parRepRefl,
    parRepTarget,
    sameLenU (..),
    uConSpineConApp,
    uConSpineSound,
    uConSpineVal,
 )
import DHCore.Dep.Typing (Decl (..), Role (..), RoleTable, Sig, rolesOf (..))
import DHCore.Dep.Untyped (
    U (..),
    UConSpine (..),
    applyTyU (..),
    shiftU (..),
    substApplyTyU,
    substSubstParamsU,
    substU (..),
    substUs (..),
    uConSpine (..),
 )
import DHCore.Type (thick (..))
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Join (..), Star (..), starTrans)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Multi-step nominal parallel reduction under a fixed substitution.
starNomSubst ::
    foreach (c :: Nat) (s :: U) (a :: U) ->
    ParNomStar sig a b ->
    ParNomStar sig (substU c s a) (substU c s b)
starNomSubst _ _ _ StarRefl = StarRefl
starNomSubst c s a (StarStep p rest) = case parNomTarget a p of
    Is a1 -> StarStep (parNomSubst c s (parNomRefl s) a p) (starNomSubst c s a1 rest)

-- | Multi-step nominal parallel reduction of the substituted term in a fixed body.
starNomSubstL ::
    foreach (c :: Nat) (s :: U) (a :: U) ->
    ParNomStar sig s s' ->
    ParNomStar sig (substU c s a) (substU c s' a)
starNomSubstL _ _ _ StarRefl = StarRefl
starNomSubstL c s a (StarStep p rest) = case parNomTarget s p of
    Is s1 -> StarStep (parNomSubst c s p a (parNomRefl a)) (starNomSubstL c s1 a rest)

{- | Lemma C.52 (nominal): two-sided multi-step substitution for 'ParNomStar'.
If @s ~>* s'@ and @a ~>* b@, then @substU c s a ~>* substU c s' b@.
-}
starNomSubst2 ::
    foreach (c :: Nat) (s :: U) (a :: U) (b :: U) ->
    ParNomStar sig s s' ->
    ParNomStar sig a b ->
    ParNomStar sig (substU c s a) (substU c s' b)
starNomSubst2 c s a b ps pa =
    starTrans (starNomSubst c s a pa) (starNomSubstL c s b ps)

-- | Substitution commutes with 'revAppendUs'.
substRevAppendUs ::
    foreach (c :: Nat) (s :: U) (as :: List U) (acc :: List U) ->
    substUs c s (revAppendUs as acc) :~: revAppendUs (substUs c s as) (substUs c s acc)
substRevAppendUs _ _ [] _ = Refl
substRevAppendUs c s (a : as) acc = substRevAppendUs c s as (a : acc)

-- | Substitution commutes with 'revUs'.
substRevUs ::
    foreach (c :: Nat) (s :: U) (as :: List U) ->
    substUs c s (revUs as) :~: revUs (substUs c s as)
substRevUs c s as = substRevAppendUs c s as []

-- | Substitution preserves 'sameLenU'.
sameLenUSubst ::
    foreach (c :: Nat) (s :: U) (rs :: List Role) (as :: List U) ->
    sameLenU rs (substUs c s as) :~: sameLenU rs as
sameLenUSubst _ _ [] [] = Refl
sameLenUSubst _ _ [] (_ : _) = Refl
sameLenUSubst _ _ (_ : _) [] = Refl
sameLenUSubst c s (_ : rs) (_ : as) = sameLenUSubst c s rs as

-- | Substitution preserves expression heads.
exprHeadSubst :: forall (c :: Nat) (s :: U) u. ExprHead u -> ExprHead (substU c s u)
exprHeadSubst EHLam = EHLam
exprHeadSubst EHApp = EHApp
exprHeadSubst EHPack = EHPack
exprHeadSubst EHOpen = EHOpen
exprHeadSubst EHCon = EHCon
exprHeadSubst EHCase = EHCase
exprHeadSubst EHIntAdd = EHIntAdd
exprHeadSubst EHCaseLit = EHCaseLit
exprHeadSubst EHCaseR = EHCaseR
exprHeadSubst EHFamily = EHFamily
exprHeadSubst EHFix = EHFix

-- | Substitution preserves 'uConSpine'.
substUConSpine ::
    foreach (c :: Nat) (s :: U) (u :: U) ->
    uConSpine u :~: IsUConSpine d as ->
    uConSpine (substU c s u) :~: IsUConSpine d (substUs c s as)
substUConSpine c s u eq = case uConSpineVal u eq of
    Is2 d as -> case uConSpineSound u eq of
        Refl -> case substApplyTyU c s (UNode Zero d []) as of
            Refl -> uConSpineConApp d (substUs c s as)

-- | Recover the retained target list of a 'ParRoleArgs' step.
parRoleArgsTarget ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (as :: List U) ->
    ParRoleArgs sig rt rs as bs ->
    Is bs
parRoleArgsTarget _ _ _ [] PRANil = Is []
parRoleArgsTarget sig rt (r : rs) (a : as) (PRACons p rest) = case parRoleTarget sig rt r a p of
    Is b -> case parRoleArgsTarget sig rt rs as rest of
        Is bs -> Is (b : bs)
parRoleArgsTarget _ _ [] (_ : _) p = case p of {}

-- | Recover the retained target of a 'ParRole' step.
parRoleTarget ::
    foreach (sig :: Sig) (rt :: RoleTable) (r :: Role) (a :: U) ->
    ParRole sig rt r a b ->
    Is b
parRoleTarget _ _ RNom a (PRoleNom p) = parNomTarget a p
parRoleTarget sig rt RRep a (PRoleRep p) = parRepTarget sig rt a p
parRoleTarget _ _ RPhant _ (PRolePhant ib) = ib

-- | Fixed-replacement nominal parallel substitution on lists.
parNomSubstsFixed ::
    foreach (c :: Nat) (s :: U) (as :: List U) ->
    ParsNom sig as bs ->
    ParsNom sig (substUs c s as) (substUs c s bs)
parNomSubstsFixed _ _ [] PNNil = PNNil
parNomSubstsFixed c s (a : as) (PNCons p ps) =
    PNCons (parNomSubst c s (parNomRefl s) a p) (parNomSubstsFixed c s as ps)

-- | Fixed-replacement representational parallel substitution on one role argument.
parRoleSubstFixed ::
    foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (s :: U) (r :: Role) (a :: U) ->
    ParRole sig rt r a b ->
    ParRole sig rt r (substU c s a) (substU c s b)
parRoleSubstFixed _ _ c s RNom a (PRoleNom p) = PRoleNom (parNomSubst c s (parNomRefl s) a p)
parRoleSubstFixed sig rt c s RRep a (PRoleRep p) = PRoleRep (parRepSubstFixed sig rt c s a p)
parRoleSubstFixed _ _ c s RPhant _ (PRolePhant (Is b)) = PRolePhant (Is (substU c s b))

-- | Fixed-replacement representational parallel substitution on role argument lists.
parRoleArgsSubstFixed ::
    foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (s :: U) (rs :: List Role) (as :: List U) ->
    ParRoleArgs sig rt rs as bs ->
    ParRoleArgs sig rt rs (substUs c s as) (substUs c s bs)
parRoleArgsSubstFixed _ _ _ _ _ [] PRANil = PRANil
parRoleArgsSubstFixed sig rt c s (r : rs) (a : as) (PRACons p rest) =
    PRACons (parRoleSubstFixed sig rt c s r a p) (parRoleArgsSubstFixed sig rt c s rs as rest)
parRoleArgsSubstFixed _ _ _ _ [] (_ : _) p = case p of {}

-- | Fixed-replacement representational parallel substitution on lists.
parsRepSubstFixed ::
    foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (s :: U) (as :: List U) ->
    ParsRep sig rt as bs ->
    ParsRep sig rt (substUs c s as) (substUs c s bs)
parsRepSubstFixed _ _ _ _ [] PRNil = PRNil
parsRepSubstFixed sig rt c s (a : as) (PRCons p rest) =
    PRCons (parRepSubstFixed sig rt c s a p) (parsRepSubstFixed sig rt c s as rest)

-- | Single-step representational parallel substitution with a fixed replacement.
parRepSubstFixed ::
    foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (s :: U) (a :: U) ->
    ParRep sig rt a b ->
    ParRep sig rt (substU c s a) (substU c s b)
parRepSubstFixed sig rt c s a p = case p of
    PRVisibility target -> PRVisibility target
    PRLit -> case a of
        ULit _ -> PRLit
    PRVar -> case a of
        UVar x -> case thick c x of
            Nothing -> parRepRefl sig rt s
            Just _ -> PRVar
    PRCon eqU pras -> case uConSpineVal a eqU of
        Is2 d as -> case parRoleArgsTarget sig rt (rolesOf rt d) as pras of
            Is bs -> case substApplyTyU c s (UNode Zero d []) bs of
                Refl -> PRCon (substUConSpine c s a eqU) (parRoleArgsSubstFixed sig rt c s (rolesOf rt d) as pras)
    PRNew eqU ld sl pras -> case uConSpineVal a eqU of
        Is2 d as -> case lookupVal sig ld of
            Is decl -> case decl of
                MkNewDecl _ rep -> case parRoleArgsTarget sig rt (rolesOf rt d) as pras of
                    Is bs -> case substSubstParamsU c s (revUs bs) (eraseTy rep) of
                        Refl -> case substRevUs c s bs of
                            Refl -> case sameLenUSubst c s (rolesOf rt d) as of
                                Refl -> PRNew (substUConSpine c s a eqU) ld sl (parRoleArgsSubstFixed sig rt c s (rolesOf rt d) as pras)
    PRApp pf pa -> case a of
        UTyApp f x -> PRApp (parRepSubstFixed sig rt c s f pf) (parNomSubst c s (parNomRefl s) x pa)
    PRNodeZeroBad ps' -> case a of
        UNode Zero _ (x : xs) -> PRNodeZeroBad (parNomSubstsFixed c s (x : xs) ps')
    PRNodeSucc ps' -> case a of
        UNode (Succ _) _ as -> PRNodeSucc (parsRepSubstFixed sig rt c s as ps')
    PRBind pb -> case a of
        UBind b -> PRBind (parRepSubstFixed sig rt (Succ c) (shiftU Zero s) b pb)
    PRNom pn -> case a of
        UNom u -> PRNom (parNomSubst c s (parNomRefl s) u pn)
    PRHead eh pn -> PRHead (exprHeadSubst @c @s eh) (parNomSubst c s (parNomRefl s) a pn)

-- | Multi-step representational parallel reduction under a fixed substitution.
starRepSubst ::
    foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (s :: U) (a :: U) ->
    ParRepStar sig rt a b ->
    ParRepStar sig rt (substU c s a) (substU c s b)
starRepSubst _ _ _ _ _ StarRefl = StarRefl
starRepSubst sig rt c s a (StarStep p rest) = case parRepTarget sig rt a p of
    Is a1 -> StarStep (parRepSubstFixed sig rt c s a p) (starRepSubst sig rt c s a1 rest)

{- | Multi-step nominal reduction of the substituted term lifts to
representational reduction in an arbitrary body via 'parNomToRep'.
-}
starRepSubstL ::
    foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (s :: U) (a :: U) ->
    ParNomStar sig s s' ->
    ParRepStar sig rt (substU c s a) (substU c s' a)
starRepSubstL _ _ _ _ _ StarRefl = StarRefl
starRepSubstL sig rt c s a (StarStep p rest) = case parNomTarget s p of
    Is s1 ->
        StarStep
            (parNomToRep sig rt (substU c s a) (parNomSubst c s p a (parNomRefl a)))
            (starRepSubstL sig rt c s1 a rest)

{- | Lemma C.52 (representational): two-sided multi-step substitution for
'ParRepStar'. If @s ~>*_N s'@ and @a ~>*_R b@, then
@substU c s a ~>*_R substU c s' b@. The replacement steps nominally because
variable occurrences can lie inside nominal ('UNom' or 'RNom') positions.
-}
starRepSubst2 ::
    foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (s :: U) (a :: U) (b :: U) ->
    ParNomStar sig s s' ->
    ParRepStar sig rt a b ->
    ParRepStar sig rt (substU c s a) (substU c s' b)
starRepSubst2 sig rt c s a b ps pa =
    starTrans (starRepSubst sig rt c s a pa) (starRepSubstL sig rt c s b ps)

-- | Recover the retained target of a 'ParRepStar' reduction sequence.
starTargetRep :: foreach (sig :: Sig) (rt :: RoleTable) (a :: U) -> ParRepStar sig rt a b -> Is b
starTargetRep _ _ a StarRefl = Is a
starTargetRep sig rt a (StarStep p rest) = case parRepTarget sig rt a p of
    Is a1 -> starTargetRep sig rt a1 rest

-- | Two-sided substitution preserves representational joinability 'JoinRep'.
joinRepSubst2 ::
    foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (s :: U) (s' :: U) (a :: U) (b :: U) ->
    JoinNom sig s s' ->
    JoinRep sig rt a b ->
    JoinRep sig rt (substU c s a) (substU c s' b)
joinRepSubst2 sig rt c s s' a b (MkJoin ps1 ps2) (MkJoin pa1 pa2) =
    case starTargetRep sig rt a pa1 of
        Is a0 -> case starTargetRep sig rt b pa2 of
            Is _ -> MkJoin (starRepSubst2 sig rt c s a a0 ps1 pa1) (starRepSubst2 sig rt c s' b a0 ps2 pa2)
