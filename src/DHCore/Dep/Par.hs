{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Two-polarity parallel rewrite relations on erased terms (Eisenberg's
thesis, section 5.10.2) and their confluence:

  * 'ParNom' is nominal parallel reduction: expression steps (beta, match,
    unroll) and congruence on every constructor, with no newtype unfolding
    and no phantom dropping. Every outer type former and constructor keeps
    its head under 'ParNom'.
  * 'ParRep' is representational parallel reduction: it unfolds newtypes
    ('PRNew'), treats type constructor arguments according to their
    inferred roles ('ParRole': nominal, representational, or phantom),
    lifts 'ParNom' on expression heads ('PRHead'), and enforces 'ParNom'
    inside the 'UNom' barrier ('PRNom').

See Note [Two-polarity parallel reduction].
-}
module DHCore.Dep.Par (
    -- * Nominal parallel reduction
    ParNom (..),
    ParsNom (..),
    parNomTarget (..),
    parNomTargets (..),
    parNomRefl (..),
    parNomRefls (..),
    ParNomStar,
    All2 (..),
    StarArgsNom,
    JoinNom,
    JoinArgsNom,
    starNomTarget (..),
    confluenceNom (..),
    joinNomRefl (..),
    joinNomSym (..),
    joinNomTrans (..),
    joinNomStep (..),
    joinNomNode (..),
    joinNomCon (..),
    joinNomBind (..),
    joinNomNom (..),
    joinNomShift (..),
    joinArgsNomShift (..),
    joinNomSubst (..),
    joinNomSubstParamsU (..),
    joinNomApply (..),
    joinNomNth (..),
    joinArgsNomRefl (..),
    joinArgsNomRevAppend (..),
    joinArgsNomRev (..),
    NodeJoinNom (..),
    nodeJoinNom (..),
    ConJoinNom (..),
    conJoinNom (..),
    bindJoinNom (..),
    nomJoinNom (..),
    nodeNotConNom (..),
    stepParNom (..),

    -- * Representational parallel reduction
    uPhant (..),
    sameLenU (..),
    ExprHead (..),
    ParRole (..),
    ParRoleArgs (..),
    ParRep (..),
    ParsRep (..),
    parRepTarget (..),
    parRepRefl (..),
    parRoleRefl (..),
    parRoleArgsRefl (..),
    parNomToRep (..),
    ParRepStar,
    StarArgsRep,
    StarRole (..),
    StarRoleArgs (..),
    JoinRep,
    JoinArgsRep,
    JoinRole (..),
    JoinRoleArgs (..),
    confluenceRep (..),
    joinRepRefl (..),
    joinRepSym (..),
    joinRepTrans (..),
    joinRepStep (..),
    joinNomToRep (..),
    joinRepNodeSucc (..),
    joinRepCon (..),
    joinRepBind (..),
    joinRepNom (..),
    joinRepShift (..),
    joinRepSubst (..),
    joinRoleArgsShift (..),
    joinRoleArgsRevAppend (..),
    joinRoleArgsRev (..),
    joinRoleGe (..),
    joinRoleRefl (..),
    NodeJoinRepSucc (..),
    nodeJoinRepSucc (..),
    NodeJoinRepData (..),
    nodeJoinRepData (..),
    nodeJoinRepDataSucc (..),
    bindJoinRep (..),
    nomJoinFromRep (..),
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Context (RolesNewAt (..), rolesNewAt)
import DHCore.Dep.Ends (lookupNthMay, nthMay (..), pushEsOrd (..), pushEsOrdR (..), pushKosOrd (..), pushKosOrdR (..), pushXsOrd (..), pushXsOrdR (..))
import DHCore.Dep.Erase
import DHCore.Dep.Roles (rolesOfLookup)
import DHCore.Dep.Sig (Decl (..), Is (..), Lookup (..), Role (..), RoleTable, Sig, lookupUnique, lookupVal, revAppendRoles (..), revRoles (..), rolesOf (..))
import DHCore.Dep.Step (Step (..))
import DHCore.Dep.Syntax (Co (..), Expr (..), Kind (..), RCo (..), SlotTag (..), Ty (..), unreflect (..))
import DHCore.Dep.Typing (RoleArgs (..), RoleGe (..), RoleKind (..), RoleTy (..), RoleTys (..), RolesSig)
import DHCore.Dep.Untyped
import DHCore.Type (thick (..))
import Data.Kind (Type)
import Data.List.Dependent.All (All2 (..), all2Refl)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..), joinTransR, starSingle, starTrans, triangleToConfluentR)
import qualified Data.Relation.Rewriting.Dependent as Rew
import Data.Type.Equality.Dependent (Inspect (..), (:~:) (Refl))
import GHC.List (List)

{- Note [Two-polarity parallel reduction]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Nominal coercions ('CoHas') relate types of any kind (including 'KType')
without unfolding newtypes or erasing phantom arguments, while
representational coercions ('RCoHas') unfold newtypes and relate phantom
arguments arbitrarily. Furthermore, 'CCoArrL', 'CCoArrR', and 'CFieldR'
extract nominal coercions from representational coercions on 'TCoArr' and
algebraic datatypes.

Two parallel rewrite relations on the same erased syntax 'U' handle both
polarities cleanly:

  1. 'ParNom' reduces only expression redexes (beta, match, unroll) and
     propagates structurally through every constructor, including 'UNode'
     at tag 0 and 'UNom'. It satisfies Takahashi's triangle property
     ('triangleNom') with complete development 'devNom', giving fuel-free
     confluence ('confluenceNom'). Every 'UNode' (even tag 0, including
     newtypes) and every 'UCon' keeps its head under 'ParNom'.

  2. 'ParRep sig rt' reduces at representational polarity relative to a
     signature @sig@ and a sound role table @rt@ ('RolesSig sig rt'):
     * tag-0 'UNode' either stays a constructor with role-checked argument
       steps ('PRCon', using 'ParRole': 'ParNom' at 'RNom', 'ParRep' at
       'RRep', arbitrary target at 'RPhant') or unfolds a newtype
       declaration ('PRNew');
     * non-zero tag 'UNode' and 'UBind' step their subterms with 'ParRep';
     * 'UNom' is a barrier that steps its payload strictly with 'ParNom'
       ('PRNom'), so 'nomJoinFromRep' extracts 'JoinNom' out of
       @JoinRep (UNom a) (UNom b)@;
     * expression heads ('ULam', 'UApp', 'UCon', 'UCase', 'UCaseR', 'UFix')
       step strictly with 'ParNom' ('PRHead'), so expression beta-reduction
       never substitutes a 'ParRep' step under 'UNom'.

The complete development 'devRep' unfolds one layer of every newtype in
parallel and sends every phantom argument to 'uPhant'. Its triangle proof
('triangleRep') uses 'RolesSig sig rt': when 'PRNew' unfolds a newtype
@MkNewDecl ks rep@, 'rolesNewAt' gives @RoleTy rt rs rep RRep@, which
guarantees that no 'RPhant' parameter occurs at a non-phantom position and
no 'RRep'/'RPhant' parameter occurs inside 'UNom' (the sides of 'TCoArr'),
so 'parRoleSubstParams' lifts 'ParRoleArgs' through 'substParamsU' cleanly.
-}

--------------------------------------------------------------------------------
-- Part 1: Nominal parallel reduction (ParNom)
--------------------------------------------------------------------------------

-- | Nominal parallel reduction. See Note [Two-polarity parallel reduction].
type ParNom :: U -> U -> Type
data ParNom a b where
    PNVar :: ParNom (UVar x) (UVar x)
    PNLam :: ParNom b b' -> ParNom (ULam b) (ULam b')
    PNApp :: ParNom f f' -> ParNom a a' -> ParNom (UApp f a) (UApp f' a')
    PNCon :: ParsNom as as' -> ParNom (UCon d i as) (UCon d i as')
    PNNode :: ParsNom as as' -> ParNom (UNode t d as) (UNode t d as')
    PNBind :: ParNom b b' -> ParNom (UBind b) (UBind b')
    PNNom :: ParNom u u' -> ParNom (UNom u) (UNom u')
    PNCase :: ParNom s s' -> ParsNom alts alts' -> ParNom (UCase s alts) (UCase s' alts')
    PNCaseR :: ParNom s s' -> ParsNom alts alts' -> ParNom (UCaseR s alts) (UCaseR s' alts')
    PNFix :: ParNom b b' -> ParNom (UFix b) (UFix b')
    PNBeta :: ParNom b b' -> ParNom a a' -> ParNom (UApp (ULam b) a) (substU Zero a' b')
    PNMatch :: ParsNom as as' -> ParsNom alts alts' -> ParNom (UCase (UCon d i as) alts) (applyU (nthU alts' i) as')
    PNMatchR ::
        ParsNom as as' ->
        ParsNom alts alts' ->
        ParNom (UCaseR (UCon d i as) alts) (UApp (applyU (nthU alts' i) as') (UNode Zero Zero []))
    PNUnroll :: ParNom b b' -> ParNom (UFix b) (substU Zero (UFix b') b')

-- | 'ParNom' on each term of a list.
type ParsNom :: List U -> List U -> Type
data ParsNom as bs where
    PNNil :: ParsNom [] []
    PNCons :: ParNom a b -> ParsNom as bs -> ParsNom (a : as) (b : bs)

-- | The target of a nominal parallel reduction.
parNomTarget :: foreach (a :: U) -> ParNom a b -> Is b
parNomTarget a p = case p of
    PNVar -> case a of
        UVar x -> Is (UVar x)
    PNLam pb -> case a of
        ULam b -> case parNomTarget b pb of
            Is b' -> Is (ULam b')
    PNApp pf pa -> case a of
        UApp f x -> case parNomTarget f pf of
            Is f' -> case parNomTarget x pa of
                Is x' -> Is (UApp f' x')
    PNCon ps -> case a of
        UCon d i as -> case parNomTargets as ps of
            Is bs -> Is (UCon d i bs)
    PNNode ps -> case a of
        UNode t d as -> case parNomTargets as ps of
            Is bs -> Is (UNode t d bs)
    PNBind pb -> case a of
        UBind b -> case parNomTarget b pb of
            Is b' -> Is (UBind b')
    PNNom pu -> case a of
        UNom u -> case parNomTarget u pu of
            Is u' -> Is (UNom u')
    PNCase ps palts -> case a of
        UCase s alts -> case parNomTarget s ps of
            Is s' -> case parNomTargets alts palts of
                Is alts' -> Is (UCase s' alts')
    PNCaseR ps palts -> case a of
        UCaseR s alts -> case parNomTarget s ps of
            Is s' -> case parNomTargets alts palts of
                Is alts' -> Is (UCaseR s' alts')
    PNFix pb -> case a of
        UFix b -> case parNomTarget b pb of
            Is b' -> Is (UFix b')
    PNBeta pb pa -> case a of
        UApp (ULam b) x -> case parNomTarget b pb of
            Is b' -> case parNomTarget x pa of
                Is x' -> Is (substU Zero x' b')
    PNMatch pas palts -> case a of
        UCase (UCon _ i as) alts -> case parNomTargets as pas of
            Is as' -> case parNomTargets alts palts of
                Is alts' -> Is (applyU (nthU alts' i) as')
    PNMatchR pas palts -> case a of
        UCaseR (UCon _ i as) alts -> case parNomTargets as pas of
            Is as' -> case parNomTargets alts palts of
                Is alts' -> Is (UApp (applyU (nthU alts' i) as') (UNode Zero Zero []))
    PNUnroll pb -> case a of
        UFix b -> case parNomTarget b pb of
            Is b' -> Is (substU Zero (UFix b') b')

-- | 'parNomTarget' on a list.
parNomTargets :: foreach (as :: List U) -> ParsNom as bs -> Is bs
parNomTargets [] PNNil = Is []
parNomTargets (a : as) (PNCons p ps) = case parNomTarget a p of
    Is b -> case parNomTargets as ps of
        Is bs -> Is (b : bs)

-- | Every term reduces to itself under 'ParNom'.
parNomRefl :: foreach (a :: U) -> ParNom a a
parNomRefl (UVar _) = PNVar
parNomRefl (ULam b) = PNLam (parNomRefl b)
parNomRefl (UApp f a) = PNApp (parNomRefl f) (parNomRefl a)
parNomRefl (UCon _ _ as) = PNCon (parNomRefls as)
parNomRefl (UNode _ _ as) = PNNode (parNomRefls as)
parNomRefl (UBind b) = PNBind (parNomRefl b)
parNomRefl (UNom u) = PNNom (parNomRefl u)
parNomRefl (UCase s alts) = PNCase (parNomRefl s) (parNomRefls alts)
parNomRefl (UCaseR s alts) = PNCaseR (parNomRefl s) (parNomRefls alts)
parNomRefl (UFix b) = PNFix (parNomRefl b)

-- | 'parNomRefl' on a list.
parNomRefls :: foreach (as :: List U) -> ParsNom as as
parNomRefls [] = PNNil
parNomRefls (a : as) = PNCons (parNomRefl a) (parNomRefls as)

-- | Nominal reductions of a function and its arguments.
parNomApply :: ParNom f f' -> ParsNom as as' -> ParNom (applyU f as) (applyU f' as')
parNomApply pf PNNil = pf
parNomApply pf (PNCons p ps) = parNomApply (PNApp pf p) ps

-- | Nominal reduction at a position of a list.
parNomNth :: ParsNom alts alts' -> foreach (i :: Nat) -> ParNom (nthU alts i) (nthU alts' i)
parNomNth PNNil _ = PNNode PNNil
parNomNth (PNCons p _) Zero = p
parNomNth (PNCons _ ps) (Succ i) = parNomNth ps i

-- | Shifting preserves 'ParNom'.
parNomShift :: foreach (c :: Nat) (a :: U) -> ParNom a b -> ParNom (shiftU c a) (shiftU c b)
parNomShift c a p = case p of
    PNVar -> case a of
        UVar _ -> PNVar
    PNLam pb -> case a of
        ULam b -> PNLam (parNomShift (Succ c) b pb)
    PNApp pf pa -> case a of
        UApp f x -> PNApp (parNomShift c f pf) (parNomShift c x pa)
    PNCon ps -> case a of
        UCon _ _ as -> PNCon (parNomShifts c as ps)
    PNNode ps -> case a of
        UNode _ _ as -> PNNode (parNomShifts c as ps)
    PNBind pb -> case a of
        UBind b -> PNBind (parNomShift (Succ c) b pb)
    PNNom pu -> case a of
        UNom u -> PNNom (parNomShift c u pu)
    PNCase ps palts -> case a of
        UCase s alts -> PNCase (parNomShift c s ps) (parNomShifts c alts palts)
    PNCaseR ps palts -> case a of
        UCaseR s alts -> PNCaseR (parNomShift c s ps) (parNomShifts c alts palts)
    PNFix pb -> case a of
        UFix b -> PNFix (parNomShift (Succ c) b pb)
    PNBeta pb pa -> case a of
        UApp (ULam b) x -> case parNomTarget b pb of
            Is b' -> case parNomTarget x pa of
                Is x' -> case shiftInstU Zero c LEZero x' b' of
                    Refl -> PNBeta (parNomShift (Succ c) b pb) (parNomShift c x pa)
    PNMatch pas palts -> case a of
        UCase (UCon _ i as) alts -> case parNomTargets as pas of
            Is as' -> case parNomTargets alts palts of
                Is alts' -> case shiftApplyU c (nthU alts' i) as' of
                    Refl -> case shiftNthU c alts' i of
                        Refl -> PNMatch (parNomShifts c as pas) (parNomShifts c alts palts)
    PNMatchR pas palts -> case a of
        UCaseR (UCon _ i as) alts -> case parNomTargets as pas of
            Is as' -> case parNomTargets alts palts of
                Is alts' -> case shiftApplyU c (nthU alts' i) as' of
                    Refl -> case shiftNthU c alts' i of
                        Refl -> PNMatchR (parNomShifts c as pas) (parNomShifts c alts palts)
    PNUnroll pb -> case a of
        UFix b -> case parNomTarget b pb of
            Is b' -> case shiftInstU Zero c LEZero (UFix b') b' of
                Refl -> PNUnroll (parNomShift (Succ c) b pb)

-- | 'parNomShift' on a list.
parNomShifts :: foreach (c :: Nat) (as :: List U) -> ParsNom as bs -> ParsNom (shiftUs c as) (shiftUs c bs)
parNomShifts _ [] PNNil = PNNil
parNomShifts c (a : as) (PNCons p ps) = PNCons (parNomShift c a p) (parNomShifts c as ps)

-- | Parallel substitution for 'ParNom'.
parNomSubst :: foreach (c :: Nat) (s :: U) -> ParNom s s' -> foreach (a :: U) -> ParNom a a' -> ParNom (substU c s a) (substU c s' a')
parNomSubst c s ps a p = case p of
    PNVar -> case a of
        UVar x -> parNomVar s ps (thick c x)
    PNLam pb -> case a of
        ULam b -> PNLam (parNomSubst (Succ c) (shiftU Zero s) (parNomShift Zero s ps) b pb)
    PNApp pf pa -> case a of
        UApp f x -> PNApp (parNomSubst c s ps f pf) (parNomSubst c s ps x pa)
    PNCon pas -> case a of
        UCon _ _ as -> PNCon (parNomSubsts c s ps as pas)
    PNNode pas -> case a of
        UNode _ _ as -> PNNode (parNomSubsts c s ps as pas)
    PNBind pb -> case a of
        UBind b -> PNBind (parNomSubst (Succ c) (shiftU Zero s) (parNomShift Zero s ps) b pb)
    PNNom pu -> case a of
        UNom u -> PNNom (parNomSubst c s ps u pu)
    PNCase p0 palts -> case a of
        UCase s0 alts -> PNCase (parNomSubst c s ps s0 p0) (parNomSubsts c s ps alts palts)
    PNCaseR p0 palts -> case a of
        UCaseR s0 alts -> PNCaseR (parNomSubst c s ps s0 p0) (parNomSubsts c s ps alts palts)
    PNFix pb -> case a of
        UFix b -> PNFix (parNomSubst (Succ c) (shiftU Zero s) (parNomShift Zero s ps) b pb)
    PNBeta pb pa -> case a of
        UApp (ULam b) x -> case parNomTarget s ps of
            Is s' -> case parNomTarget b pb of
                Is b' -> case parNomTarget x pa of
                    Is x' -> case substSubstU Zero c LEZero s' x' b' of
                        Refl -> PNBeta (parNomSubst (Succ c) (shiftU Zero s) (parNomShift Zero s ps) b pb) (parNomSubst c s ps x pa)
    PNMatch pas palts -> case a of
        UCase (UCon _ i as) alts -> case parNomTarget s ps of
            Is s' -> case parNomTargets as pas of
                Is as' -> case parNomTargets alts palts of
                    Is alts' -> case substApplyU c s' (nthU alts' i) as' of
                        Refl -> case substNthU c s' alts' i of
                            Refl -> PNMatch (parNomSubsts c s ps as pas) (parNomSubsts c s ps alts palts)
    PNMatchR pas palts -> case a of
        UCaseR (UCon _ i as) alts -> case parNomTarget s ps of
            Is s' -> case parNomTargets as pas of
                Is as' -> case parNomTargets alts palts of
                    Is alts' -> case substApplyU c s' (nthU alts' i) as' of
                        Refl -> case substNthU c s' alts' i of
                            Refl -> PNMatchR (parNomSubsts c s ps as pas) (parNomSubsts c s ps alts palts)
    PNUnroll pb -> case a of
        UFix b -> case parNomTarget s ps of
            Is s' -> case parNomTarget b pb of
                Is b' -> case substSubstU Zero c LEZero s' (UFix b') b' of
                    Refl -> PNUnroll (parNomSubst (Succ c) (shiftU Zero s) (parNomShift Zero s ps) b pb)

-- | The variable case of 'parNomSubst'.
parNomVar :: foreach (s :: U) -> ParNom s s' -> foreach (m :: Maybe Nat) -> ParNom (substVarU s m) (substVarU s' m)
parNomVar _ ps Nothing = ps
parNomVar _ _ (Just _) = PNVar

-- | 'parNomSubst' on a list.
parNomSubsts :: foreach (c :: Nat) (s :: U) -> ParNom s s' -> foreach (as :: List U) -> ParsNom as as' -> ParsNom (substUs c s as) (substUs c s' as')
parNomSubsts _ _ _ [] PNNil = PNNil
parNomSubsts c s ps (a : as) (PNCons p pas) = PNCons (parNomSubst c s ps a p) (parNomSubsts c s ps as pas)

-- | Nominal parallel reductions of parameter arguments lift through 'substParamsU'.
parNomSubstParamsU ::
    foreach (as :: List U) ->
    ParsNom as bs ->
    foreach (u :: U) ->
    ParNom (substParamsU as u) (substParamsU bs u)
parNomSubstParamsU _ pas (UVar x) = parNomNth pas x
parNomSubstParamsU as pas (ULam b) = PNLam (parNomSubstParamsU (UVar Zero : shiftUs Zero as) (PNCons PNVar (parNomShifts Zero as pas)) b)
parNomSubstParamsU as pas (UApp f a) = PNApp (parNomSubstParamsU as pas f) (parNomSubstParamsU as pas a)
parNomSubstParamsU as pas (UCon _ _ us) = PNCon (parNomSubstParamsUs as pas us)
parNomSubstParamsU as pas (UNode _ _ us) = PNNode (parNomSubstParamsUs as pas us)
parNomSubstParamsU as pas (UBind b) = PNBind (parNomSubstParamsU (UVar Zero : shiftUs Zero as) (PNCons PNVar (parNomShifts Zero as pas)) b)
parNomSubstParamsU as pas (UNom u) = PNNom (parNomSubstParamsU as pas u)
parNomSubstParamsU as pas (UCase s alts) = PNCase (parNomSubstParamsU as pas s) (parNomSubstParamsUs as pas alts)
parNomSubstParamsU as pas (UCaseR s alts) = PNCaseR (parNomSubstParamsU as pas s) (parNomSubstParamsUs as pas alts)
parNomSubstParamsU as pas (UFix b) = PNFix (parNomSubstParamsU (UVar Zero : shiftUs Zero as) (PNCons PNVar (parNomShifts Zero as pas)) b)

-- | 'parNomSubstParamsU' on a list.
parNomSubstParamsUs ::
    foreach (as :: List U) ->
    ParsNom as bs ->
    foreach (us :: List U) ->
    ParsNom (substParamsUs as us) (substParamsUs bs us)
parNomSubstParamsUs _ _ [] = PNNil
parNomSubstParamsUs as pas (u : us) = PNCons (parNomSubstParamsU as pas u) (parNomSubstParamsUs as pas us)

-- | Complete development for 'ParNom'.
devNom :: U -> U
devNom (UVar x) = UVar x
devNom (ULam b) = ULam (devNom b)
devNom (UApp f a) = devNomApp f (devNom a)
devNom (UCon d i as) = UCon d i (devsNom as)
devNom (UNode t d as) = UNode t d (devsNom as)
devNom (UBind b) = UBind (devNom b)
devNom (UNom u) = UNom (devNom u)
devNom (UCase s alts) = devNomCase s (devsNom alts)
devNom (UCaseR s alts) = devNomCaseR s (devsNom alts)
devNom (UFix b) = substU Zero (UFix (devNom b)) (devNom b)

-- | 'devNom' of an application.
devNomApp :: U -> U -> U
devNomApp (ULam b) a' = substU Zero a' (devNom b)
devNomApp (UVar x) a' = UApp (UVar x) a'
devNomApp (UApp f g) a' = UApp (devNom (UApp f g)) a'
devNomApp (UCon d i as) a' = UApp (UCon d i (devsNom as)) a'
devNomApp (UNode t d as) a' = UApp (UNode t d (devsNom as)) a'
devNomApp (UBind b) a' = UApp (UBind (devNom b)) a'
devNomApp (UNom u) a' = UApp (UNom (devNom u)) a'
devNomApp (UCase s alts) a' = UApp (devNom (UCase s alts)) a'
devNomApp (UCaseR s alts) a' = UApp (devNom (UCaseR s alts)) a'
devNomApp (UFix b) a' = UApp (devNom (UFix b)) a'

-- | 'devNom' of a match.
devNomCase :: U -> List U -> U
devNomCase (UCon _ i as) alts' = applyU (nthU alts' i) (devsNom as)
devNomCase (UVar x) alts' = UCase (UVar x) alts'
devNomCase (ULam b) alts' = UCase (ULam (devNom b)) alts'
devNomCase (UApp f a) alts' = UCase (devNom (UApp f a)) alts'
devNomCase (UNode t d as) alts' = UCase (UNode t d (devsNom as)) alts'
devNomCase (UBind b) alts' = UCase (UBind (devNom b)) alts'
devNomCase (UNom u) alts' = UCase (UNom (devNom u)) alts'
devNomCase (UCase s alts) alts' = UCase (devNom (UCase s alts)) alts'
devNomCase (UCaseR s alts) alts' = UCase (devNom (UCaseR s alts)) alts'
devNomCase (UFix b) alts' = UCase (devNom (UFix b)) alts'

-- | 'devNom' of a retained match.
devNomCaseR :: U -> List U -> U
devNomCaseR (UCon _ i as) alts' = UApp (applyU (nthU alts' i) (devsNom as)) (UNode Zero Zero [])
devNomCaseR (UVar x) alts' = UCaseR (UVar x) alts'
devNomCaseR (ULam b) alts' = UCaseR (ULam (devNom b)) alts'
devNomCaseR (UApp f a) alts' = UCaseR (devNom (UApp f a)) alts'
devNomCaseR (UNode t d as) alts' = UCaseR (UNode t d (devsNom as)) alts'
devNomCaseR (UBind b) alts' = UCaseR (UBind (devNom b)) alts'
devNomCaseR (UNom u) alts' = UCaseR (UNom (devNom u)) alts'
devNomCaseR (UCase s alts) alts' = UCaseR (devNom (UCase s alts)) alts'
devNomCaseR (UCaseR s alts) alts' = UCaseR (devNom (UCaseR s alts)) alts'
devNomCaseR (UFix b) alts' = UCaseR (devNom (UFix b)) alts'

-- | 'devNom' on a list.
devsNom :: List U -> List U
devsNom [] = []
devsNom (a : as) = devNom a : devsNom as

-- | Triangle property for 'ParNom'.
triangleNom :: foreach (a :: U) -> ParNom a b -> ParNom b (devNom a)
triangleNom (UVar _) PNVar = PNVar
triangleNom (ULam b) (PNLam p) = PNLam (triangleNom b p)
triangleNom (UApp f a) p = triangleNomApp f a p
triangleNom (UCon _ _ as) (PNCon ps) = PNCon (trianglesNom as ps)
triangleNom (UNode _ _ as) (PNNode ps) = PNNode (trianglesNom as ps)
triangleNom (UBind b) (PNBind p) = PNBind (triangleNom b p)
triangleNom (UNom u) (PNNom p) = PNNom (triangleNom u p)
triangleNom (UCase s alts) p = triangleNomCase s alts p
triangleNom (UCaseR s alts) p = triangleNomCaseR s alts p
triangleNom (UFix b) (PNFix p) = PNUnroll (triangleNom b p)
triangleNom (UFix b) (PNUnroll p) = case parNomTarget b p of
    Is b' -> parNomSubst Zero (UFix b') (PNFix (triangleNom b p)) b' (triangleNom b p)

-- | 'triangleNom' for an application (one equation per head; see repros/DepMatchApp.hs).
triangleNomApp :: foreach (f :: U) (a :: U) -> ParNom (UApp f a) b -> ParNom b (devNomApp f (devNom a))
triangleNomApp (ULam b) a (PNApp pf pa) = case pf of
    PNLam pb -> PNBeta (triangleNom b pb) (triangleNom a pa)
triangleNomApp (ULam b) a (PNBeta pb pa) = case parNomTarget a pa of
    Is a' -> case parNomTarget b pb of
        Is b' -> parNomSubst Zero a' (triangleNom a pa) b' (triangleNom b pb)
triangleNomApp (UVar x) a (PNApp pf pa) = PNApp (triangleNom (UVar x) pf) (triangleNom a pa)
triangleNomApp (UApp g h) a (PNApp pf pa) = PNApp (triangleNom (UApp g h) pf) (triangleNom a pa)
triangleNomApp (UCon d i as) a (PNApp pf pa) = PNApp (triangleNom (UCon d i as) pf) (triangleNom a pa)
triangleNomApp (UNode t d as) a (PNApp pf pa) = PNApp (triangleNom (UNode t d as) pf) (triangleNom a pa)
triangleNomApp (UBind b) a (PNApp pf pa) = PNApp (triangleNom (UBind b) pf) (triangleNom a pa)
triangleNomApp (UNom u) a (PNApp pf pa) = PNApp (triangleNom (UNom u) pf) (triangleNom a pa)
triangleNomApp (UCase s alts) a (PNApp pf pa) = PNApp (triangleNom (UCase s alts) pf) (triangleNom a pa)
triangleNomApp (UCaseR s alts) a (PNApp pf pa) = PNApp (triangleNom (UCaseR s alts) pf) (triangleNom a pa)
triangleNomApp (UFix b) a (PNApp pf pa) = PNApp (triangleNom (UFix b) pf) (triangleNom a pa)

-- | 'triangleNom' for a match.
triangleNomCase :: foreach (s :: U) (alts :: List U) -> ParNom (UCase s alts) b -> ParNom b (devNomCase s (devsNom alts))
triangleNomCase (UCon _ i as) alts (PNCase ps palts) = case ps of
    PNCon pas -> PNMatch (trianglesNom as pas) (trianglesNom alts palts)
triangleNomCase (UCon _ i as) alts (PNMatch pas palts) = parNomApply (parNomNth (trianglesNom alts palts) i) (trianglesNom as pas)
triangleNomCase (UVar x) alts (PNCase ps palts) = PNCase (triangleNom (UVar x) ps) (trianglesNom alts palts)
triangleNomCase (ULam b) alts (PNCase ps palts) = PNCase (triangleNom (ULam b) ps) (trianglesNom alts palts)
triangleNomCase (UApp f a) alts (PNCase ps palts) = PNCase (triangleNom (UApp f a) ps) (trianglesNom alts palts)
triangleNomCase (UNode t d as) alts (PNCase ps palts) = PNCase (triangleNom (UNode t d as) ps) (trianglesNom alts palts)
triangleNomCase (UBind b) alts (PNCase ps palts) = PNCase (triangleNom (UBind b) ps) (trianglesNom alts palts)
triangleNomCase (UNom u) alts (PNCase ps palts) = PNCase (triangleNom (UNom u) ps) (trianglesNom alts palts)
triangleNomCase (UCase s0 alts0) alts (PNCase ps palts) = PNCase (triangleNom (UCase s0 alts0) ps) (trianglesNom alts palts)
triangleNomCase (UCaseR s0 alts0) alts (PNCase ps palts) = PNCase (triangleNom (UCaseR s0 alts0) ps) (trianglesNom alts palts)
triangleNomCase (UFix b) alts (PNCase ps palts) = PNCase (triangleNom (UFix b) ps) (trianglesNom alts palts)

-- | 'triangleNom' for a retained match.
triangleNomCaseR :: foreach (s :: U) (alts :: List U) -> ParNom (UCaseR s alts) b -> ParNom b (devNomCaseR s (devsNom alts))
triangleNomCaseR (UCon _ i as) alts (PNCaseR ps palts) = case ps of
    PNCon pas -> PNMatchR (trianglesNom as pas) (trianglesNom alts palts)
triangleNomCaseR (UCon _ i as) alts (PNMatchR pas palts) = PNApp (parNomApply (parNomNth (trianglesNom alts palts) i) (trianglesNom as pas)) (PNNode PNNil)
triangleNomCaseR (UVar x) alts (PNCaseR ps palts) = PNCaseR (triangleNom (UVar x) ps) (trianglesNom alts palts)
triangleNomCaseR (ULam b) alts (PNCaseR ps palts) = PNCaseR (triangleNom (ULam b) ps) (trianglesNom alts palts)
triangleNomCaseR (UApp f a) alts (PNCaseR ps palts) = PNCaseR (triangleNom (UApp f a) ps) (trianglesNom alts palts)
triangleNomCaseR (UNode t d as) alts (PNCaseR ps palts) = PNCaseR (triangleNom (UNode t d as) ps) (trianglesNom alts palts)
triangleNomCaseR (UBind b) alts (PNCaseR ps palts) = PNCaseR (triangleNom (UBind b) ps) (trianglesNom alts palts)
triangleNomCaseR (UNom u) alts (PNCaseR ps palts) = PNCaseR (triangleNom (UNom u) ps) (trianglesNom alts palts)
triangleNomCaseR (UCase s0 alts0) alts (PNCaseR ps palts) = PNCaseR (triangleNom (UCase s0 alts0) ps) (trianglesNom alts palts)
triangleNomCaseR (UCaseR s0 alts0) alts (PNCaseR ps palts) = PNCaseR (triangleNom (UCaseR s0 alts0) ps) (trianglesNom alts palts)
triangleNomCaseR (UFix b) alts (PNCaseR ps palts) = PNCaseR (triangleNom (UFix b) ps) (trianglesNom alts palts)

-- | 'triangleNom' on a list.
trianglesNom :: foreach (as :: List U) -> ParsNom as bs -> ParsNom bs (devsNom as)
trianglesNom [] PNNil = PNNil
trianglesNom (a : as) (PNCons p ps) = PNCons (triangleNom a p) (trianglesNom as ps)

-- | Many nominal parallel reduction steps.
type ParNomStar = Star ParNom

-- | Many nominal steps of each term of a list.
type StarArgsNom = All2 ParNomStar

-- | Two terms with a common reduct under 'ParNom'.
type JoinNom = Rew.Join ParNom

-- | Two lists with a common reduct under 'ParNom', term by term.
type JoinArgsNom = All2 JoinNom

-- | The target of many nominal steps.
starNomTarget :: foreach (a :: U) -> ParNomStar a b -> Is b
starNomTarget a StarRefl = Is a
starNomTarget a (StarStep p rest) = case parNomTarget a p of
    Is b -> starNomTarget b rest

-- | Target recovery in 'Inspect' form for 'triangleToConfluentR'.
parNomTargetInspect :: foreach (a :: U) -> ParNom a b -> Inspect b
parNomTargetInspect a p = case parNomTarget a p of
    Is b -> Reveal b Refl

-- | Confluence of 'ParNom'.
confluenceNom :: foreach (a :: U) -> ParNomStar a b -> ParNomStar a c -> JoinNom b c
confluenceNom = triangleToConfluentR @devNom parNomTargetInspect triangleNom

-- | Every term joins itself under 'ParNom'.
joinNomRefl :: JoinNom a a
joinNomRefl = Rew.joinRefl

-- | Nominal joinability is symmetric.
joinNomSym :: JoinNom a b -> JoinNom b a
joinNomSym = Rew.joinSym

-- | Nominal joinability is transitive.
joinNomTrans :: foreach (b :: U) -> JoinNom a b -> JoinNom b c -> JoinNom a c
joinNomTrans = joinTransR confluenceNom

-- | A nominal step gives nominal joinability.
joinNomStep :: ParNom a b -> JoinNom a b
joinNomStep p = Rew.MkJoin (starSingle p) StarRefl

-- | Many nominal parallel steps on a list of terms.
type ParsNomStar = Star ParsNom

-- | Steps of the head of a list under 'ParNom'.
parsNomStarHead :: foreach (as :: List U) -> ParNomStar a b -> ParsNomStar (a : as) (b : as)
parsNomStarHead _ StarRefl = StarRefl
parsNomStarHead as (StarStep p rest) = StarStep (PNCons p (parNomRefls as)) (parsNomStarHead as rest)

-- | Steps of the tail of a list under 'ParNom'.
parsNomStarTail :: foreach (b :: U) -> ParsNomStar as bs -> ParsNomStar (b : as) (b : bs)
parsNomStarTail _ StarRefl = StarRefl
parsNomStarTail b (StarStep ps rest) = StarStep (PNCons (parNomRefl b) ps) (parsNomStarTail b rest)

-- | Combine element-wise nominal reductions into a list reduction.
starArgsNomToPars :: foreach (as :: List U) -> StarArgsNom as bs -> ParsNomStar as bs
starArgsNomToPars [] ANil2 = StarRefl
starArgsNomToPars (a : as) (ACons2 s ss) = case starNomTarget a s of
    Is b -> starTrans (parsNomStarHead as s) (parsNomStarTail b (starArgsNomToPars as ss))

-- | Lift a list reduction to a former under 'ParNom'.
parsNomStarNode :: forall t d as bs. ParsNomStar as bs -> ParNomStar (UNode t d as) (UNode t d bs)
parsNomStarNode StarRefl = StarRefl
parsNomStarNode (StarStep ps rest) = StarStep (PNNode ps) (parsNomStarNode rest)

-- | Lift a list reduction to a constructor under 'ParNom'.
parsNomStarCon :: forall d i as bs. ParsNomStar as bs -> ParNomStar (UCon d i as) (UCon d i bs)
parsNomStarCon StarRefl = StarRefl
parsNomStarCon (StarStep ps rest) = StarStep (PNCon ps) (parsNomStarCon rest)

-- | Split 'JoinArgsNom' into two 'StarArgsNom' reaching common targets.
data SplitJoinNom (as :: List U) (bs :: List U) where
    SplitJoinNom :: StarArgsNom as us -> StarArgsNom bs us -> SplitJoinNom as bs

-- | See 'SplitJoinNom'.
splitJoinNom :: foreach (as :: List U) (bs :: List U) -> JoinArgsNom as bs -> SplitJoinNom as bs
splitJoinNom [] [] ANil2 = SplitJoinNom ANil2 ANil2
splitJoinNom (_ : as) (_ : bs) (ACons2 (Rew.MkJoin x y) ja) = case splitJoinNom as bs ja of
    SplitJoinNom sa sb -> SplitJoinNom (ACons2 x sa) (ACons2 y sb)
splitJoinNom [] (_ : _) ja = case ja of {}
splitJoinNom (_ : _) [] ja = case ja of {}

-- | Joinable arguments give a joinable former under 'ParNom'.
joinNomNode :: foreach (t :: Nat) (d :: Nat) (as :: List U) (bs :: List U) -> JoinArgsNom as bs -> JoinNom (UNode t d as) (UNode t d bs)
joinNomNode _ _ as bs ja = case splitJoinNom as bs ja of
    SplitJoinNom sa sb -> Rew.MkJoin (parsNomStarNode (starArgsNomToPars as sa)) (parsNomStarNode (starArgsNomToPars bs sb))

-- | Joinable arguments give a joinable constructor under 'ParNom'.
joinNomCon :: foreach (d :: Nat) (i :: Nat) (as :: List U) (bs :: List U) -> JoinArgsNom as bs -> JoinNom (UCon d i as) (UCon d i bs)
joinNomCon _ _ as bs ja = case splitJoinNom as bs ja of
    SplitJoinNom sa sb -> Rew.MkJoin (parsNomStarCon (starArgsNomToPars as sa)) (parsNomStarCon (starArgsNomToPars bs sb))

-- | Joinable bodies give a joinable binder under 'ParNom'.
joinNomBind :: JoinNom a b -> JoinNom (UBind a) (UBind b)
joinNomBind = Rew.joinImage @UBind PNBind

-- | Joinable payloads give a joinable 'UNom' under 'ParNom'.
joinNomNom :: JoinNom a b -> JoinNom (UNom a) (UNom b)
joinNomNom = Rew.joinImage @UNom PNNom

-- | Many nominal steps under a shift.
starNomShift :: foreach (c :: Nat) (a :: U) -> ParNomStar a b -> ParNomStar (shiftU c a) (shiftU c b)
starNomShift _ _ StarRefl = StarRefl
starNomShift c a (StarStep p rest) = case parNomTarget a p of
    Is a1 -> StarStep (parNomShift c a p) (starNomShift c a1 rest)

-- | Shifting preserves 'JoinNom'.
joinNomShift :: foreach (c :: Nat) (a :: U) (b :: U) -> JoinNom a b -> JoinNom (shiftU c a) (shiftU c b)
joinNomShift c a b (Rew.MkJoin x y) = Rew.MkJoin (starNomShift c a x) (starNomShift c b y)

-- | 'joinNomShift' on lists.
joinArgsNomShift :: foreach (c :: Nat) (as :: List U) (bs :: List U) -> JoinArgsNom as bs -> JoinArgsNom (shiftUs c as) (shiftUs c bs)
joinArgsNomShift _ [] [] ANil2 = ANil2
joinArgsNomShift c (a : as) (b : bs) (ACons2 j ja) = ACons2 (joinNomShift c a b j) (joinArgsNomShift c as bs ja)
joinArgsNomShift _ [] (_ : _) ja = case ja of {}
joinArgsNomShift _ (_ : _) [] ja = case ja of {}

-- | Many nominal steps under a substitution.
starNomSubst :: foreach (c :: Nat) (s :: U) (a :: U) -> ParNomStar a b -> ParNomStar (substU c s a) (substU c s b)
starNomSubst _ _ _ StarRefl = StarRefl
starNomSubst c s a (StarStep p rest) = case parNomTarget a p of
    Is a1 -> StarStep (parNomSubst c s (parNomRefl s) a p) (starNomSubst c s a1 rest)

-- | Substitution preserves 'JoinNom'.
joinNomSubst :: foreach (c :: Nat) (s :: U) (a :: U) (b :: U) -> JoinNom a b -> JoinNom (substU c s a) (substU c s b)
joinNomSubst c s a b (Rew.MkJoin x y) = Rew.MkJoin (starNomSubst c s a x) (starNomSubst c s b y)

-- | Lift a list reduction through 'substParamsU'.
parsNomStarSubstParams :: foreach (as :: List U) (u :: U) -> ParsNomStar as bs -> ParNomStar (substParamsU as u) (substParamsU bs u)
parsNomStarSubstParams _ _ StarRefl = StarRefl
parsNomStarSubstParams as u (StarStep pas rest) = case parNomTargets as pas of
    Is as1 -> StarStep (parNomSubstParamsU as pas u) (parsNomStarSubstParams as1 u rest)

-- | Joinable parameter lists lift through 'substParamsU' under 'ParNom'.
joinNomSubstParamsU ::
    foreach (as :: List U) (bs :: List U) (u :: U) ->
    JoinArgsNom as bs ->
    JoinNom (substParamsU as u) (substParamsU bs u)
joinNomSubstParamsU as bs u ja = case splitJoinNom as bs ja of
    SplitJoinNom sa sb ->
        Rew.MkJoin
            (parsNomStarSubstParams as u (starArgsNomToPars as sa))
            (parsNomStarSubstParams bs u (starArgsNomToPars bs sb))

-- | Every list joins itself under 'ParNom'.
joinArgsNomRefl :: foreach (as :: List U) -> JoinArgsNom as as
joinArgsNomRefl = all2Refl (\_ -> Rew.joinRefl)

-- | Reverse-append two 'JoinArgsNom' lists.
joinArgsNomRevAppend :: JoinArgsNom as1 bs1 -> JoinArgsNom as2 bs2 -> JoinArgsNom (revAppendUs as1 as2) (revAppendUs bs1 bs2)
joinArgsNomRevAppend ANil2 jb = jb
joinArgsNomRevAppend (ACons2 j ja) jb = joinArgsNomRevAppend ja (ACons2 j jb)

-- | Reverse a 'JoinArgsNom' list.
joinArgsNomRev :: JoinArgsNom as bs -> JoinArgsNom (revUs as) (revUs bs)
joinArgsNomRev ja = joinArgsNomRevAppend ja ANil2

-- | Nominal joinability at a position of a list.
joinNomNth :: JoinArgsNom as bs -> foreach (k :: Nat) -> JoinNom (nthU as k) (nthU bs k)
joinNomNth ANil2 _ = joinNomRefl
joinNomNth (ACons2 j _) Zero = j
joinNomNth (ACons2 _ ja) (Succ k) = joinNomNth ja k

-- | Joinable arguments of an application give a joinable application under 'ParNom'.
joinNomApply :: foreach (f :: U) (as :: List U) (bs :: List U) -> JoinArgsNom as bs -> JoinNom (applyU f as) (applyU f bs)
joinNomApply _ [] [] ANil2 = joinNomRefl
joinNomApply f (a : as) (_ : bs) (ACons2 (Rew.MkJoin x y) ja) = case starNomTarget a x of
    Is u -> case joinNomApply (UApp f u) as bs ja of
        Rew.MkJoin s1 s2 ->
            Rew.MkJoin
                (starTrans (applyNomLeft as (appNomRight f x)) s1)
                (starTrans (applyNomLeft bs (appNomRight f y)) s2)
joinNomApply _ [] (_ : _) ja = case ja of {}
joinNomApply _ (_ : _) [] ja = case ja of {}

-- | Nominal steps of the argument of an application.
appNomRight :: foreach (f :: U) -> ParNomStar a b -> ParNomStar (UApp f a) (UApp f b)
appNomRight _ StarRefl = StarRefl
appNomRight f (StarStep p rest) = StarStep (PNApp (parNomRefl f) p) (appNomRight f rest)

-- | Nominal steps of the function of a single application.
appNomLeft :: foreach (a :: U) -> ParNomStar f g -> ParNomStar (UApp f a) (UApp g a)
appNomLeft _ StarRefl = StarRefl
appNomLeft a (StarStep p rest) = StarStep (PNApp p (parNomRefl a)) (appNomLeft a rest)

-- | Nominal steps of the function of an iterated application.
applyNomLeft :: foreach (as :: List U) -> ParNomStar f g -> ParNomStar (applyU f as) (applyU g as)
applyNomLeft [] s = s
applyNomLeft (a : as) s = applyNomLeft as (appNomLeft a s)

-- | No nominal steps of each term.
starArgsNomRefl :: foreach (as :: List U) -> StarArgsNom as as
starArgsNomRefl = all2Refl (\_ -> StarRefl)

-- | One nominal step of each term, then more steps.
starArgsNomCons :: ParsNom as bs -> StarArgsNom bs cs -> StarArgsNom as cs
starArgsNomCons PNNil ANil2 = ANil2
starArgsNomCons (PNCons p ps) (ACons2 s ss) = ACons2 (StarStep p s) (starArgsNomCons ps ss)

-- | Meet two 'StarArgsNom' with the same target list.
meetArgsNom :: StarArgsNom as us -> StarArgsNom bs us -> JoinArgsNom as bs
meetArgsNom ANil2 ANil2 = ANil2
meetArgsNom (ACons2 x sa) (ACons2 y sb) = ACons2 (Rew.MkJoin x y) (meetArgsNom sa sb)

-- | Steps from any former keep its tag and datum under 'ParNom'.
data FromNodeNom (t :: Nat) (d :: Nat) (as :: List U) (u :: U) where
    FromNodeNom :: StarArgsNom as bs -> FromNodeNom t d as (UNode t d bs)

-- | See 'FromNodeNom'.
fromNodeNom :: foreach (as :: List U) -> ParNomStar (UNode t d as) u -> FromNodeNom t d as u
fromNodeNom as StarRefl = FromNodeNom (starArgsNomRefl as)
fromNodeNom as (StarStep (PNNode ps) rest) = case parNomTargets as ps of
    Is bs -> case fromNodeNom bs rest of
        FromNodeNom ss -> FromNodeNom (starArgsNomCons ps ss)

-- | Result of 'nodeJoinNom'.
data NodeJoinNom (t1 :: Nat) (d1 :: Nat) (as :: List U) (b :: U) where
    NodeJoinNom :: JoinArgsNom as bs -> NodeJoinNom t d as (UNode t d bs)

-- | Two 'ParNom'-joinable formers (any tag, including tag 0) have the same tag and datum.
nodeJoinNom :: foreach (as :: List U) (bs :: List U) -> JoinNom (UNode t1 d1 as) (UNode t2 d2 bs) -> NodeJoinNom t1 d1 as (UNode t2 d2 bs)
nodeJoinNom as bs (Rew.MkJoin x y) = case fromNodeNom as x of
    FromNodeNom sa -> case fromNodeNom bs y of
        FromNodeNom sb -> NodeJoinNom (meetArgsNom sa sb)

-- | Steps from a constructor keep its head under 'ParNom'.
data FromConNom (d :: Nat) (i :: Nat) (as :: List U) (u :: U) where
    FromConNom :: StarArgsNom as bs -> FromConNom d i as (UCon d i bs)

-- | See 'FromConNom'.
fromConNom :: foreach (as :: List U) -> ParNomStar (UCon d i as) u -> FromConNom d i as u
fromConNom as StarRefl = FromConNom (starArgsNomRefl as)
fromConNom as (StarStep (PNCon ps) rest) = case parNomTargets as ps of
    Is bs -> case fromConNom bs rest of
        FromConNom ss -> FromConNom (starArgsNomCons ps ss)

-- | Result of 'conJoinNom'.
data ConJoinNom (d1 :: Nat) (i1 :: Nat) (as :: List U) (b :: U) where
    ConJoinNom :: JoinArgsNom as bs -> ConJoinNom d i as (UCon d i bs)

-- | Two 'ParNom'-joinable constructors are the same constructor with joinable arguments.
conJoinNom :: foreach (as :: List U) (bs :: List U) -> JoinNom (UCon d1 i1 as) (UCon d2 i2 bs) -> ConJoinNom d1 i1 as (UCon d2 i2 bs)
conJoinNom as bs (Rew.MkJoin x y) = case fromConNom as x of
    FromConNom sa -> case fromConNom bs y of
        FromConNom sb -> ConJoinNom (meetArgsNom sa sb)

-- | A former cannot join a constructor under 'ParNom'.
nodeNotConNom :: foreach (as :: List U) (bs :: List U) -> JoinNom (UNode t d as) (UCon d' i bs) -> r
nodeNotConNom as bs (Rew.MkJoin x y) = case fromNodeNom as x of
    FromNodeNom _ -> case fromConNom bs y of {}

-- | Steps from a binder keep the binder under 'ParNom'.
data FromBindNom (a :: U) (u :: U) where
    FromBindNom :: ParNomStar a b -> FromBindNom a (UBind b)

-- | See 'FromBindNom'.
fromBindNom :: ParNomStar (UBind a) u -> FromBindNom a u
fromBindNom StarRefl = FromBindNom StarRefl
fromBindNom (StarStep (PNBind p) rest) = case fromBindNom rest of
    FromBindNom s -> FromBindNom (StarStep p s)

-- | Two 'ParNom'-joinable binders have joinable bodies.
bindJoinNom :: JoinNom (UBind a) (UBind b) -> JoinNom a b
bindJoinNom (Rew.MkJoin x y) = case fromBindNom x of
    FromBindNom sa -> case fromBindNom y of
        FromBindNom sb -> Rew.MkJoin sa sb

-- | Steps from 'UNom' keep 'UNom' under 'ParNom'.
data FromNomNom (a :: U) (u :: U) where
    FromNomNom :: ParNomStar a b -> FromNomNom a (UNom b)

-- | See 'FromNomNom'.
fromNomNom :: ParNomStar (UNom a) u -> FromNomNom a u
fromNomNom StarRefl = FromNomNom StarRefl
fromNomNom (StarStep (PNNom p) rest) = case fromNomNom rest of
    FromNomNom s -> FromNomNom (StarStep p s)

-- | Two 'ParNom'-joinable 'UNom' terms have joinable payloads.
nomJoinNom :: JoinNom (UNom a) (UNom b) -> JoinNom a b
nomJoinNom (Rew.MkJoin x y) = case fromNomNom x of
    FromNomNom sa -> case fromNomNom y of
        FromNomNom sb -> Rew.MkJoin sa sb

-- | Pushed arguments of a constructor are 'ParNom' steps of its arguments.
parsNomConArgsPush ::
    foreach (ord :: List SlotTag) (j :: Nat) (co :: Co) (xsAll :: List Ty) (kosAll :: List Co) (esAll :: List Expr) (xs :: List Ty) (k :: Nat) (kos :: List Co) (es :: List Expr) ->
    ParsNom
        (conArgsUOrd ord xs kos es)
        ( conArgsUOrd
            ord
            (pushXsOrd ord j co xs k xsAll kosAll esAll)
            (pushKosOrd ord j co xsAll k kos es kosAll esAll)
            (pushEsOrd ord j co xsAll k kos es kosAll esAll)
        )
parsNomConArgsPush [] _ _ _ _ _ _ _ _ _ = PNNil
parsNomConArgsPush (TagTy : ord) j co xsAll kosAll esAll (x : xs) k kos es =
    PNCons (parNomRefl (eraseTy x)) (parsNomConArgsPush ord j co xsAll kosAll esAll xs k kos es)
parsNomConArgsPush (TagTy : ord) j co xsAll kosAll esAll [] k kos es = case pushXsOrdNil ord j co k xsAll kosAll esAll of
    Refl -> PNNil
parsNomConArgsPush (TagTyK : ord) j co xsAll kosAll esAll (x : xs) k kos es = case eraseUnreflect x of
    Refl -> PNCons (parNomRefl (eraseTy x)) (parsNomConArgsPush ord j co xsAll kosAll esAll xs (Succ k) kos es)
parsNomConArgsPush (TagTyK : ord) j co xsAll kosAll esAll [] k kos es = case pushXsOrdNil ord j co (Succ k) xsAll kosAll esAll of
    Refl -> PNNil
parsNomConArgsPush (TagCo : ord) j co xsAll kosAll esAll xs k (_ : kos) es =
    PNCons (parNomRefl (UNode Zero Zero [])) (parsNomConArgsPush ord j co xsAll kosAll esAll xs (Succ (Succ k)) kos es)
parsNomConArgsPush (TagCo : ord) j co xsAll kosAll esAll xs k [] es = case pushKosOrdNil ord j co xsAll (Succ (Succ k)) es kosAll esAll of
    Refl -> PNNil
parsNomConArgsPush (TagTm : ord) j co xsAll kosAll esAll xs k kos (e : es) =
    PNCons (parNomRefl (eraseE e)) (parsNomConArgsPush ord j co xsAll kosAll esAll xs (Succ k) kos es)
parsNomConArgsPush (TagTm : ord) j co xsAll kosAll esAll xs k kos [] = case pushEsOrdNil ord j co xsAll (Succ k) kos kosAll esAll of
    Refl -> PNNil
parsNomConArgsPush (TagRet : ord) j co xsAll kosAll esAll xs k kos (e : es) =
    PNCons (parNomRefl (eraseE e)) (parsNomConArgsPush ord j co xsAll kosAll esAll xs (Succ k) kos es)
parsNomConArgsPush (TagRet : ord) j co xsAll kosAll esAll xs k kos [] = case pushEsOrdNil ord j co xsAll (Succ k) kos kosAll esAll of
    Refl -> PNNil

-- | Representationally pushed arguments of a constructor are 'ParNom' steps of its arguments.
parsNomConArgsPushR ::
    foreach (ord :: List SlotTag) (j :: Nat) (rco :: RCo) (xsAll :: List Ty) (kosAll :: List Co) (esAll :: List Expr) (xs :: List Ty) (k :: Nat) (kos :: List Co) (es :: List Expr) ->
    ParsNom
        (conArgsUOrd ord xs kos es)
        ( conArgsUOrd
            ord
            (pushXsOrdR ord j rco xs k xsAll kosAll esAll)
            (pushKosOrdR ord j rco xsAll k kos es kosAll esAll)
            (pushEsOrdR ord j rco xsAll k kos es kosAll esAll)
        )
parsNomConArgsPushR [] _ _ _ _ _ _ _ _ _ = PNNil
parsNomConArgsPushR (TagTy : ord) j rco xsAll kosAll esAll (x : xs) k kos es =
    PNCons (parNomRefl (eraseTy x)) (parsNomConArgsPushR ord j rco xsAll kosAll esAll xs k kos es)
parsNomConArgsPushR (TagTy : ord) j rco xsAll kosAll esAll [] k kos es = case pushXsOrdRNil ord j rco k xsAll kosAll esAll of
    Refl -> PNNil
parsNomConArgsPushR (TagTyK : ord) j rco xsAll kosAll esAll (x : xs) k kos es = case eraseUnreflect x of
    Refl -> PNCons (parNomRefl (eraseTy x)) (parsNomConArgsPushR ord j rco xsAll kosAll esAll xs (Succ k) kos es)
parsNomConArgsPushR (TagTyK : ord) j rco xsAll kosAll esAll [] k kos es = case pushXsOrdRNil ord j rco (Succ k) xsAll kosAll esAll of
    Refl -> PNNil
parsNomConArgsPushR (TagCo : ord) j rco xsAll kosAll esAll xs k (_ : kos) es =
    PNCons (parNomRefl (UNode Zero Zero [])) (parsNomConArgsPushR ord j rco xsAll kosAll esAll xs (Succ (Succ k)) kos es)
parsNomConArgsPushR (TagCo : ord) j rco xsAll kosAll esAll xs k [] es = case pushKosOrdRNil ord j rco xsAll (Succ (Succ k)) es kosAll esAll of
    Refl -> PNNil
parsNomConArgsPushR (TagTm : ord) j rco xsAll kosAll esAll xs k kos (e : es) =
    PNCons (parNomRefl (eraseE e)) (parsNomConArgsPushR ord j rco xsAll kosAll esAll xs (Succ k) kos es)
parsNomConArgsPushR (TagTm : ord) j rco xsAll kosAll esAll xs k kos [] = case pushEsOrdRNil ord j rco xsAll (Succ k) kos kosAll esAll of
    Refl -> PNNil
parsNomConArgsPushR (TagRet : ord) j rco xsAll kosAll esAll xs k kos (e : es) =
    PNCons (parNomRefl (eraseE e)) (parsNomConArgsPushR ord j rco xsAll kosAll esAll xs (Succ k) kos es)
parsNomConArgsPushR (TagRet : ord) j rco xsAll kosAll esAll xs k kos [] = case pushEsOrdRNil ord j rco xsAll (Succ k) kos kosAll esAll of
    Refl -> PNNil

-- | Every evaluation step is one 'ParNom' step of the erasure.
stepParNom :: forall e'. foreach (sig :: Sig) (e :: Expr) -> Step sig e e' -> ParNom (eraseE e) (eraseE e')
stepParNom sig e st = case st of
    SBeta -> case e of
        EApp (ELam _ b) a -> case eraseSubstE Zero (CoRefl (TCon Zero [])) a b of
            Refl -> PNBeta (parNomRefl (eraseE b)) (parNomRefl (eraseE a))
    SBetaR -> case e of
        EApp (ELamR _ b) a -> case eraseSubstE Zero (CoRefl (TCon Zero [])) a b of
            Refl -> PNBeta (parNomRefl (eraseE b)) (parNomRefl (eraseE a))
    STBeta -> case e of
        ETApp (ETLam _ b) t -> case eraseSubstE Zero (CoRefl (TCon Zero [])) (unreflect t) b of
            Refl -> case eraseUnreflect t of
                Refl -> PNBeta (parNomRefl (eraseE b)) (parNomRefl (eraseTy t))
    SCoBeta -> case e of
        ECoApp (ECoLam _ _ b) co -> case eraseSubstE Zero co (ETy (TCon Zero [])) b of
            Refl -> PNBeta (parNomRefl (eraseE b)) (PNNode PNNil)
    SAppL st' -> case e of
        EApp f a -> PNApp (stepParNom sig f st') (parNomRefl (eraseE a))
    STAppL st' -> case e of
        ETApp e0 t -> PNApp (stepParNom sig e0 st') (parNomRefl (eraseTy t))
    SCoAppL st' -> case e of
        ECoApp f _ -> PNApp (stepParNom sig f st') (PNNode PNNil)
    SCastCong st' -> case e of
        ECast e0 _ -> stepParNom sig e0 st'
    SCastLam _ -> case e of
        ECast e0 _ -> parNomRefl (eraseE e0)
    SPush _ -> case e of
        ECast (ECon _ j _ ord xs kos es) co -> PNCon (parsNomConArgsPush ord j co xs kos es xs Zero kos es)
    SCastNomR _ -> case e of
        ECast e0 _ -> parNomRefl (eraseE e0)
    SCastRCong st' -> case e of
        ECastR e0 _ -> stepParNom sig e0 st'
    SCastRTrans _ -> case e of
        ECastR e0 _ -> parNomRefl (eraseE e0)
    SPushRCon _ -> case e of
        ECastR (ECon _ j _ ord xs kos es) rco -> PNCon (parsNomConArgsPushR ord j rco xs kos es xs Zero kos es)
    SPushRApp -> parNomRefl (eraseE e)
    SPushRAppR -> parNomRefl (eraseE e)
    SPushRTApp -> parNomRefl (eraseE e)
    SPushRTAppK -> case e of
        ETApp _ t -> case eraseUnreflect t of
            Refl -> parNomRefl (eraseE e)
    SPushRCoApp -> parNomRefl (eraseE e)
    SCaseScrut st' -> case e of
        ECase e0 _ alts -> PNCase (stepParNom sig e0 st') (parNomRefls (eraseEs alts))
    SCase l -> case e of
        ECase (ECon _ _ _ ord xs kos es) _ alts -> case lookupVal alts l of
            Is alt -> case eraseApplyOrd ord alt xs kos es of
                Refl -> case eraseLookup alts l of
                    Refl -> PNMatch (parNomRefls (conArgsUOrd ord xs kos es)) (parNomRefls (eraseEs alts))
    SCaseRScrut st' -> case e of
        ECaseR _ e0 _ _ alts -> PNCaseR (stepParNom sig e0 st') (parNomRefls (eraseEs alts))
    SCaseR l -> case e of
        ECaseR _ (ECon _ _ _ ord [] [] es) _ _ alts -> case lookupVal alts l of
            Is alt -> case eraseApplyOrd ord alt [] [] es of
                Refl -> case eraseLookup alts l of
                    Refl -> PNMatchR (parNomRefls (conArgsUOrd ord [] [] es)) (parNomRefls (eraseEs alts))
    SLet -> case e of
        ELet _ a b -> case eraseSubstE Zero (CoRefl (TCon Zero [])) a b of
            Refl -> PNBeta (parNomRefl (eraseE b)) (parNomRefl (eraseE a))
    SFix -> case e of
        EFix t e0 -> case eraseSubstE Zero (CoRefl (TCon Zero [])) (EFix t e0) e0 of
            Refl -> PNUnroll (parNomRefl (eraseE e0))

--------------------------------------------------------------------------------
-- Part 2: Representational parallel reduction (ParRep)
--------------------------------------------------------------------------------

-- | Canonical phantom target in 'devRole' (node tag 6, disjoint from type formers).
uPhant :: U
uPhant = UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) Zero []

-- | True when a role list and an erased-argument list have the same length.
sameLenU :: List Role -> List U -> Bool
sameLenU [] [] = True
sameLenU (_ : rs) (_ : as) = sameLenU rs as
sameLenU [] (_ : _) = False
sameLenU (_ : _) [] = False

-- | Shifting commutes with 'revAppendUs'.
shiftRevAppendUs ::
    foreach (c :: Nat) (as :: List U) (acc :: List U) ->
    shiftUs c (revAppendUs as acc) :~: revAppendUs (shiftUs c as) (shiftUs c acc)
shiftRevAppendUs _ [] _ = Refl
shiftRevAppendUs c (a : as) acc = shiftRevAppendUs c as (a : acc)

-- | Shifting commutes with 'revUs'.
shiftRevUs :: foreach (c :: Nat) (as :: List U) -> shiftUs c (revUs as) :~: revUs (shiftUs c as)
shiftRevUs c as = shiftRevAppendUs c as []

-- | Substitution commutes with 'revAppendUs'.
substRevAppendUs ::
    foreach (c :: Nat) (s :: U) (as :: List U) (acc :: List U) ->
    substUs c s (revAppendUs as acc) :~: revAppendUs (substUs c s as) (substUs c s acc)
substRevAppendUs _ _ [] _ = Refl
substRevAppendUs c s (a : as) acc = substRevAppendUs c s as (a : acc)

-- | Substitution commutes with 'revUs'.
substRevUs :: foreach (c :: Nat) (s :: U) (as :: List U) -> substUs c s (revUs as) :~: revUs (substUs c s as)
substRevUs c s as = substRevAppendUs c s as []

-- | Shifting preserves 'sameLenU'.
sameLenUShift :: foreach (c :: Nat) (rs :: List Role) (as :: List U) -> sameLenU rs (shiftUs c as) :~: sameLenU rs as
sameLenUShift _ [] [] = Refl
sameLenUShift _ [] (_ : _) = Refl
sameLenUShift _ (_ : _) [] = Refl
sameLenUShift c (_ : rs) (_ : as) = sameLenUShift c rs as

-- | Substitution preserves 'sameLenU'.
sameLenUSubst :: foreach (c :: Nat) (s :: U) (rs :: List Role) (as :: List U) -> sameLenU rs (substUs c s as) :~: sameLenU rs as
sameLenUSubst _ _ [] [] = Refl
sameLenUSubst _ _ [] (_ : _) = Refl
sameLenUSubst _ _ (_ : _) [] = Refl
sameLenUSubst c s (_ : rs) (_ : as) = sameLenUSubst c s rs as

-- | 'ParsNom' preserves 'sameLenU'.
sameLenUParsNom :: foreach (rs :: List Role) -> ParsNom as bs -> sameLenU rs as :~: sameLenU rs bs
sameLenUParsNom [] PNNil = Refl
sameLenUParsNom (_ : _) PNNil = Refl
sameLenUParsNom [] (PNCons _ _) = Refl
sameLenUParsNom (_ : rs) (PNCons _ ps) = sameLenUParsNom rs ps

-- | 'StarArgsNom' preserves 'sameLenU'.
sameLenUStarArgsNom :: foreach (rs :: List Role) -> StarArgsNom as bs -> sameLenU rs as :~: sameLenU rs bs
sameLenUStarArgsNom [] ANil2 = Refl
sameLenUStarArgsNom (_ : _) ANil2 = Refl
sameLenUStarArgsNom [] (ACons2 _ _) = Refl
sameLenUStarArgsNom (_ : rs) (ACons2 _ ss) = sameLenUStarArgsNom rs ss

-- | Witness that an erased term is an expression head (not a variable, node, binder, or 'UNom').
type ExprHead :: U -> Type
data ExprHead u where
    EHLam :: ExprHead (ULam b)
    EHApp :: ExprHead (UApp f a)
    EHCon :: ExprHead (UCon d i as)
    EHCase :: ExprHead (UCase s alts)
    EHCaseR :: ExprHead (UCaseR s alts)
    EHFix :: ExprHead (UFix b)

-- | Shifting preserves 'ExprHead'.
exprHeadShift :: forall (c :: Nat) u. ExprHead u -> ExprHead (shiftU c u)
exprHeadShift EHLam = EHLam
exprHeadShift EHApp = EHApp
exprHeadShift EHCon = EHCon
exprHeadShift EHCase = EHCase
exprHeadShift EHCaseR = EHCaseR
exprHeadShift EHFix = EHFix

-- | Substitution preserves 'ExprHead'.
exprHeadSubst :: forall (c :: Nat) (s :: U) u. ExprHead u -> ExprHead (substU c s u)
exprHeadSubst EHLam = EHLam
exprHeadSubst EHApp = EHApp
exprHeadSubst EHCon = EHCon
exprHeadSubst EHCase = EHCase
exprHeadSubst EHCaseR = EHCaseR
exprHeadSubst EHFix = EHFix

-- | Role-indexed parallel step for one argument of a type constructor.
type ParRole :: Sig -> RoleTable -> Role -> U -> U -> Type
data ParRole sig rt r a b where
    PRoleNom :: ParNom a b -> ParRole sig rt RNom a b
    PRoleRep :: ParRep sig rt a b -> ParRole sig rt RRep a b
    PRolePhant :: Is b -> ParRole sig rt RPhant a b

-- | Role-indexed parallel steps on the arguments of a tag-0 'UNode' of matching arity.
type ParRoleArgs :: Sig -> RoleTable -> List Role -> List U -> List U -> Type
data ParRoleArgs sig rt rs as bs where
    PRANil :: ParRoleArgs sig rt [] [] []
    PRACons :: ParRole sig rt r a b -> ParRoleArgs sig rt rs as bs -> ParRoleArgs sig rt (r : rs) (a : as) (b : bs)

-- | 'ParRoleArgs' implies 'sameLenU' on its source arguments.
parRoleArgsSameLen :: ParRoleArgs sig rt rs as bs -> sameLenU rs as :~: True
parRoleArgsSameLen PRANil = Refl
parRoleArgsSameLen (PRACons _ rest) = parRoleArgsSameLen rest

-- | 'ParRoleArgs' implies 'sameLenU' on its target arguments.
parRoleArgsSameLenR :: ParRoleArgs sig rt rs as bs -> sameLenU rs bs :~: True
parRoleArgsSameLenR PRANil = Refl
parRoleArgsSameLenR (PRACons _ rest) = parRoleArgsSameLenR rest

-- | Reverse-append two 'ParRoleArgs' lists.
parRoleArgsRevAppend ::
    ParRoleArgs sig rt rs1 as1 bs1 ->
    ParRoleArgs sig rt rs2 as2 bs2 ->
    ParRoleArgs sig rt (revAppendRoles rs1 rs2) (revAppendUs as1 as2) (revAppendUs bs1 bs2)
parRoleArgsRevAppend PRANil acc = acc
parRoleArgsRevAppend (PRACons p rest) acc = parRoleArgsRevAppend rest (PRACons p acc)

-- | Reverse a 'ParRoleArgs' list.
parRoleArgsRev ::
    ParRoleArgs sig rt rs as bs ->
    ParRoleArgs sig rt (revRoles rs) (revUs as) (revUs bs)
parRoleArgsRev p = parRoleArgsRevAppend p PRANil

-- | Representational parallel reduction. See Note [Two-polarity parallel reduction].
type ParRep :: Sig -> RoleTable -> U -> U -> Type
data ParRep sig rt a b where
    PRVar :: ParRep sig rt (UVar x) (UVar x)
    PRCon :: ParRoleArgs sig rt (rolesOf rt d) as bs -> ParRep sig rt (UNode Zero d as) (UNode Zero d bs)
    PRConBad :: sameLenU (rolesOf rt d) as :~: False -> ParsNom as bs -> ParRep sig rt (UNode Zero d as) (UNode Zero d bs)
    PRNew ::
        Lookup sig d (MkNewDecl ks rep) ->
        ParRoleArgs sig rt (rolesOf rt d) as bs ->
        ParRep sig rt (UNode Zero d as) (substParamsU (revUs bs) (eraseTy rep))
    PRNodeSucc :: ParsRep sig rt as bs -> ParRep sig rt (UNode (Succ t) d as) (UNode (Succ t) d bs)
    PRBind :: ParRep sig rt b b' -> ParRep sig rt (UBind b) (UBind b')
    PRNom :: ParNom a b -> ParRep sig rt (UNom a) (UNom b)
    PRHead :: ExprHead a -> ParNom a b -> ParRep sig rt a b

-- | 'ParRep' on each term of a list.
type ParsRep :: Sig -> RoleTable -> List U -> List U -> Type
data ParsRep sig rt as bs where
    PRNil :: ParsRep sig rt [] []
    PRCons :: ParRep sig rt a b -> ParsRep sig rt as bs -> ParsRep sig rt (a : as) (b : bs)

-- | Target of a role-indexed step.
parRoleTarget :: foreach (sig :: Sig) (rt :: RoleTable) (r :: Role) (a :: U) -> ParRole sig rt r a b -> Is b
parRoleTarget _ _ RNom a (PRoleNom p) = parNomTarget a p
parRoleTarget sig rt RRep a (PRoleRep p) = parRepTarget sig rt a p
parRoleTarget _ _ RPhant _ (PRolePhant ib) = ib

-- | Targets of role-indexed argument steps.
parRoleArgsTarget :: foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (as :: List U) -> ParRoleArgs sig rt rs as bs -> Is bs
parRoleArgsTarget _ _ [] [] PRANil = Is []
parRoleArgsTarget sig rt (r : rs) (a : as) (PRACons p rest) = case parRoleTarget sig rt r a p of
    Is b -> case parRoleArgsTarget sig rt rs as rest of
        Is bs -> Is (b : bs)

-- | Target of a representational parallel reduction.
parRepTarget :: foreach (sig :: Sig) (rt :: RoleTable) (a :: U) -> ParRep sig rt a b -> Is b
parRepTarget sig rt a p = case p of
    PRVar -> case a of
        UVar x -> Is (UVar x)
    PRCon pras -> case a of
        UNode Zero d as -> case parRoleArgsTarget sig rt (rolesOf rt d) as pras of
            Is bs -> Is (UNode Zero d bs)
    PRConBad _ ps -> case a of
        UNode Zero d as -> case parNomTargets as ps of
            Is bs -> Is (UNode Zero d bs)
    PRNew ld pras -> case a of
        UNode Zero d as -> case lookupVal sig ld of
            Is decl -> case decl of
                MkNewDecl _ rep -> case parRoleArgsTarget sig rt (rolesOf rt d) as pras of
                    Is bs -> Is (substParamsU (revUs bs) (eraseTy rep))
    PRNodeSucc ps -> case a of
        UNode (Succ t) d as -> case parsRepTarget sig rt as ps of
            Is bs -> Is (UNode (Succ t) d bs)
    PRBind pb -> case a of
        UBind b -> case parRepTarget sig rt b pb of
            Is b' -> Is (UBind b')
    PRNom pn -> case a of
        UNom u -> case parNomTarget u pn of
            Is u' -> Is (UNom u')
    PRHead _ pn -> parNomTarget a pn

-- | 'parRepTarget' on a list.
parsRepTarget :: foreach (sig :: Sig) (rt :: RoleTable) (as :: List U) -> ParsRep sig rt as bs -> Is bs
parsRepTarget _ _ [] PRNil = Is []
parsRepTarget sig rt (a : as) (PRCons p ps) = case parRepTarget sig rt a p of
    Is b -> case parsRepTarget sig rt as ps of
        Is bs -> Is (b : bs)

-- | Reflexivity of 'ParRole'.
parRoleRefl :: foreach (sig :: Sig) (rt :: RoleTable) (r :: Role) (a :: U) -> ParRole sig rt r a a
parRoleRefl _ _ RNom a = PRoleNom (parNomRefl a)
parRoleRefl sig rt RRep a = PRoleRep (parRepRefl sig rt a)
parRoleRefl _ _ RPhant a = PRolePhant (Is a)

-- | Reflexivity of 'ParRoleArgs' at matching arity.
parRoleArgsRefl ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (as :: List U) ->
    sameLenU rs as :~: True ->
    ParRoleArgs sig rt rs as as
parRoleArgsRefl _ _ [] [] Refl = PRANil
parRoleArgsRefl sig rt (r : rs) (a : as) eq = PRACons (parRoleRefl sig rt r a) (parRoleArgsRefl sig rt rs as eq)
parRoleArgsRefl _ _ [] (_ : _) eq = case eq of {}
parRoleArgsRefl _ _ (_ : _) [] eq = case eq of {}

-- | Dispatch 'parRepRefl' on a tag-0 'UNode' by 'sameLenU'.
parRepReflCon ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (as :: List U) (b :: Bool) ->
    sameLenU (rolesOf rt d) as :~: b ->
    ParRep sig rt (UNode Zero d as) (UNode Zero d as)
parRepReflCon sig rt d as True eq = PRCon (parRoleArgsRefl sig rt (rolesOf rt d) as eq)
parRepReflCon _ _ _ as False eq = PRConBad eq (parNomRefls as)

-- | Reflexivity of 'ParRep'.
parRepRefl :: foreach (sig :: Sig) (rt :: RoleTable) (a :: U) -> ParRep sig rt a a
parRepRefl _ _ (UVar _) = PRVar
parRepRefl sig rt (UNode Zero d as) = parRepReflCon sig rt d as (sameLenU (rolesOf rt d) as) Refl
parRepRefl sig rt (UNode (Succ _) _ as) = PRNodeSucc (parsRepRefl sig rt as)
parRepRefl sig rt (UBind b) = PRBind (parRepRefl sig rt b)
parRepRefl _ _ (UNom u) = PRNom (parNomRefl u)
parRepRefl _ _ (ULam b) = PRHead EHLam (parNomRefl (ULam b))
parRepRefl _ _ (UApp f a) = PRHead EHApp (parNomRefl (UApp f a))
parRepRefl _ _ (UCon d i as) = PRHead EHCon (parNomRefl (UCon d i as))
parRepRefl _ _ (UCase s alts) = PRHead EHCase (parNomRefl (UCase s alts))
parRepRefl _ _ (UCaseR s alts) = PRHead EHCaseR (parNomRefl (UCaseR s alts))
parRepRefl _ _ (UFix b) = PRHead EHFix (parNomRefl (UFix b))

-- | 'parRepRefl' on a list.
parsRepRefl :: foreach (sig :: Sig) (rt :: RoleTable) (as :: List U) -> ParsRep sig rt as as
parsRepRefl _ _ [] = PRNil
parsRepRefl sig rt (a : as) = PRCons (parRepRefl sig rt a) (parsRepRefl sig rt as)

-- | Dispatch 'parNomToRep' on a tag-0 'UNode' by 'sameLenU'.
parNomToRepCon ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (as :: List U) (b :: Bool) ->
    sameLenU (rolesOf rt d) as :~: b ->
    ParsNom as bs ->
    ParRep sig rt (UNode Zero d as) (UNode Zero d bs)
parNomToRepCon sig rt d as True eq ps = PRCon (parsNomToRoleArgs sig rt (rolesOf rt d) as eq ps)
parNomToRepCon _ _ _ _ False eq ps = PRConBad eq ps

-- | Lift a 'ParNom' step to 'ParRep'.
parNomToRep :: foreach (sig :: Sig) (rt :: RoleTable) (a :: U) -> ParNom a b -> ParRep sig rt a b
parNomToRep sig rt a p = case p of
    PNVar -> PRVar
    PNLam pb -> PRHead EHLam (PNLam pb)
    PNApp pf pa -> PRHead EHApp (PNApp pf pa)
    PNCon ps -> PRHead EHCon (PNCon ps)
    PNNode ps -> case a of
        UNode Zero d as -> parNomToRepCon sig rt d as (sameLenU (rolesOf rt d) as) Refl ps
        UNode (Succ _) _ as -> PRNodeSucc (parsNomToRep sig rt as ps)
    PNBind pb -> case a of
        UBind b -> PRBind (parNomToRep sig rt b pb)
    PNNom pu -> PRNom pu
    PNCase ps palts -> PRHead EHCase (PNCase ps palts)
    PNCaseR ps palts -> PRHead EHCaseR (PNCaseR ps palts)
    PNFix pb -> PRHead EHFix (PNFix pb)
    PNBeta pb pa -> PRHead EHApp (PNBeta pb pa)
    PNMatch pas palts -> PRHead EHCase (PNMatch pas palts)
    PNMatchR pas palts -> PRHead EHCaseR (PNMatchR pas palts)
    PNUnroll pb -> PRHead EHFix (PNUnroll pb)

-- | Lift 'ParsNom' to 'ParsRep'.
parsNomToRep :: foreach (sig :: Sig) (rt :: RoleTable) (as :: List U) -> ParsNom as bs -> ParsRep sig rt as bs
parsNomToRep _ _ [] PNNil = PRNil
parsNomToRep sig rt (a : as) (PNCons p ps) = PRCons (parNomToRep sig rt a p) (parsNomToRep sig rt as ps)

-- | Lift 'ParsNom' to 'ParRoleArgs' at matching arity.
parsNomToRoleArgs ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (as :: List U) ->
    sameLenU rs as :~: True ->
    ParsNom as bs ->
    ParRoleArgs sig rt rs as bs
parsNomToRoleArgs _ _ [] [] Refl PNNil = PRANil
parsNomToRoleArgs sig rt (RNom : rs) (_ : as) eq (PNCons p ps) = PRACons (PRoleNom p) (parsNomToRoleArgs sig rt rs as eq ps)
parsNomToRoleArgs sig rt (RRep : rs) (a : as) eq (PNCons p ps) = PRACons (PRoleRep (parNomToRep sig rt a p)) (parsNomToRoleArgs sig rt rs as eq ps)
parsNomToRoleArgs sig rt (RPhant : rs) (a : as) eq (PNCons p ps) = PRACons (PRolePhant (parNomTarget a p)) (parsNomToRoleArgs sig rt rs as eq ps)
parsNomToRoleArgs _ _ [] (_ : _) eq _ = case eq of {}
parsNomToRoleArgs _ _ (_ : _) [] eq _ = case eq of {}

-- | Shifting preserves 'ParRole'.
parRoleShift :: foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (r :: Role) (a :: U) -> ParRole sig rt r a b -> ParRole sig rt r (shiftU c a) (shiftU c b)
parRoleShift _ _ c RNom a (PRoleNom p) = PRoleNom (parNomShift c a p)
parRoleShift sig rt c RRep a (PRoleRep p) = PRoleRep (parRepShift sig rt c a p)
parRoleShift _ _ c RPhant _ (PRolePhant (Is b)) = PRolePhant (Is (shiftU c b))

-- | Shifting preserves 'ParRoleArgs'.
parRoleArgsShift :: foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (rs :: List Role) (as :: List U) -> ParRoleArgs sig rt rs as bs -> ParRoleArgs sig rt rs (shiftUs c as) (shiftUs c bs)
parRoleArgsShift _ _ _ [] [] PRANil = PRANil
parRoleArgsShift sig rt c (r : rs) (a : as) (PRACons p rest) = PRACons (parRoleShift sig rt c r a p) (parRoleArgsShift sig rt c rs as rest)

-- | Shifting preserves 'ParRep'.
parRepShift :: foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (a :: U) -> ParRep sig rt a b -> ParRep sig rt (shiftU c a) (shiftU c b)
parRepShift sig rt c a p = case p of
    PRVar -> case a of
        UVar _ -> PRVar
    PRCon pras -> case a of
        UNode Zero d as -> PRCon (parRoleArgsShift sig rt c (rolesOf rt d) as pras)
    PRConBad bad ps -> case a of
        UNode Zero d as -> case sameLenUShift c (rolesOf rt d) as of
            Refl -> PRConBad bad (parNomShifts c as ps)
    PRNew ld pras -> case a of
        UNode Zero d as -> case lookupVal sig ld of
            Is decl -> case decl of
                MkNewDecl _ rep -> case parRoleArgsTarget sig rt (rolesOf rt d) as pras of
                    Is bs -> case shiftParamsU c (revUs bs) (eraseTy rep) of
                        Refl -> case shiftRevUs c bs of
                            Refl -> PRNew ld (parRoleArgsShift sig rt c (rolesOf rt d) as pras)
    PRNodeSucc ps -> case a of
        UNode (Succ _) _ as -> PRNodeSucc (parsRepShift sig rt c as ps)
    PRBind pb -> case a of
        UBind b -> PRBind (parRepShift sig rt (Succ c) b pb)
    PRNom pn -> case a of
        UNom u -> PRNom (parNomShift c u pn)
    PRHead eh pn -> PRHead (exprHeadShift @c eh) (parNomShift c a pn)

-- | 'parRepShift' on a list.
parsRepShift :: foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (as :: List U) -> ParsRep sig rt as bs -> ParsRep sig rt (shiftUs c as) (shiftUs c bs)
parsRepShift _ _ _ [] PRNil = PRNil
parsRepShift sig rt c (a : as) (PRCons p ps) = PRCons (parRepShift sig rt c a p) (parsRepShift sig rt c as ps)

-- | Substitution of a 'ParNom'-stepping replacement preserves 'ParRole'.
parRoleSubst ::
    foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (s :: U) ->
    ParNom s s' ->
    foreach (r :: Role) (a :: U) ->
    ParRole sig rt r a b ->
    ParRole sig rt r (substU c s a) (substU c s' b)
parRoleSubst _ _ c s ps RNom a (PRoleNom p) = PRoleNom (parNomSubst c s ps a p)
parRoleSubst sig rt c s ps RRep a (PRoleRep p) = PRoleRep (parRepSubst sig rt c s ps a p)
parRoleSubst _ _ c s ps RPhant _ (PRolePhant (Is b)) = case parNomTarget s ps of
    Is s' -> PRolePhant (Is (substU c s' b))

-- | Substitution of a 'ParNom'-stepping replacement preserves 'ParRoleArgs'.
parRoleArgsSubst ::
    foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (s :: U) ->
    ParNom s s' ->
    foreach (rs :: List Role) (as :: List U) ->
    ParRoleArgs sig rt rs as bs ->
    ParRoleArgs sig rt rs (substUs c s as) (substUs c s' bs)
parRoleArgsSubst _ _ _ _ _ [] [] PRANil = PRANil
parRoleArgsSubst sig rt c s ps (r : rs) (a : as) (PRACons p rest) =
    PRACons (parRoleSubst sig rt c s ps r a p) (parRoleArgsSubst sig rt c s ps rs as rest)

-- | Substitution of a 'ParNom'-stepping replacement preserves 'ParRep'.
parRepSubst ::
    foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (s :: U) ->
    ParNom s s' ->
    foreach (a :: U) ->
    ParRep sig rt a b ->
    ParRep sig rt (substU c s a) (substU c s' b)
parRepSubst sig rt c s ps a p = case p of
    PRVar -> case a of
        UVar x -> parRepVar sig rt s ps (thick c x)
    PRCon pras -> case a of
        UNode Zero d as -> PRCon (parRoleArgsSubst sig rt c s ps (rolesOf rt d) as pras)
    PRConBad bad ps' -> case a of
        UNode Zero d as -> case sameLenUSubst c s (rolesOf rt d) as of
            Refl -> PRConBad bad (parNomSubsts c s ps as ps')
    PRNew ld pras -> case a of
        UNode Zero d as -> case lookupVal sig ld of
            Is decl -> case decl of
                MkNewDecl _ rep -> case parNomTarget s ps of
                    Is s' -> case parRoleArgsTarget sig rt (rolesOf rt d) as pras of
                        Is bs -> case substSubstParamsU c s' (revUs bs) (eraseTy rep) of
                            Refl -> case substRevUs c s' bs of
                                Refl -> PRNew ld (parRoleArgsSubst sig rt c s ps (rolesOf rt d) as pras)
    PRNodeSucc ps' -> case a of
        UNode (Succ _) _ as -> PRNodeSucc (parsRepSubst sig rt c s ps as ps')
    PRBind pb -> case a of
        UBind b -> PRBind (parRepSubst sig rt (Succ c) (shiftU Zero s) (parNomShift Zero s ps) b pb)
    PRNom pn -> case a of
        UNom u -> PRNom (parNomSubst c s ps u pn)
    PRHead eh pn -> PRHead (exprHeadSubst @c @s eh) (parNomSubst c s ps a pn)

-- | Variable case of 'parRepSubst'.
parRepVar :: foreach (sig :: Sig) (rt :: RoleTable) (s :: U) -> ParNom s s' -> foreach (m :: Maybe Nat) -> ParRep sig rt (substVarU s m) (substVarU s' m)
parRepVar sig rt s ps Nothing = parNomToRep sig rt s ps
parRepVar _ _ _ _ (Just _) = PRVar

-- | 'parRepSubst' on a list.
parsRepSubst ::
    foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (s :: U) ->
    ParNom s s' ->
    foreach (as :: List U) ->
    ParsRep sig rt as bs ->
    ParsRep sig rt (substUs c s as) (substUs c s' bs)
parsRepSubst _ _ _ _ _ [] PRNil = PRNil
parsRepSubst sig rt c s ps (a : as) (PRCons p rest) = PRCons (parRepSubst sig rt c s ps a p) (parsRepSubst sig rt c s ps as rest)

-- | Weaken a 'ParRole' step along 'RoleGe'.
parRoleGe ::
    foreach (sig :: Sig) (rt :: RoleTable) (r :: Role) (req :: Role) (a :: U) ->
    RoleGe r req ->
    ParRole sig rt r a b ->
    ParRole sig rt req a b
parRoleGe sig rt r RPhant a _ pr = PRolePhant (parRoleTarget sig rt r a pr)
parRoleGe _ _ RRep RRep _ RGRep pr = pr
parRoleGe _ _ RNom RNom _ RGNom pr = pr
parRoleGe sig rt RNom RRep a RGNom (PRoleNom pn) = PRoleRep (parNomToRep sig rt a pn)

-- | Look up a role-indexed parameter step in 'ParRoleArgs'.
parRoleArgsNth ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (bs :: List U) (p :: Nat) (req :: Role) ->
    Lookup rs p r ->
    RoleGe r req ->
    ParRoleArgs sig rt rs bs cs ->
    ParRole sig rt req (nthU bs p) (nthU cs p)
parRoleArgsNth _ _ [] [] _ _ l _ PRANil = case l of {}
parRoleArgsNth sig rt (r : _) (b : _) Zero req LHere ge (PRACons pr _) = parRoleGe sig rt r req b ge pr
parRoleArgsNth sig rt (_ : rs) (_ : bs) (Succ p) req (LThere l) ge (PRACons _ rest) = parRoleArgsNth sig rt rs bs p req l ge rest

-- | Extract 'ParNom' from 'ParRole' at 'RNom'.
unPRoleNom :: ParRole sig rt RNom a b -> ParNom a b
unPRoleNom (PRoleNom p) = p

-- | Extract 'ParRep' from 'ParRole' at 'RRep'.
unPRoleRep :: ParRole sig rt RRep a b -> ParRep sig rt a b
unPRoleRep (PRoleRep p) = p

{- | Lift role-checked parameter steps through 'substParamsU' on a role-checked
type. Used by 'triangleRep' when 'PRNew' unfolds a newtype body.
-}
parRoleSubstParams ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (bs :: List U) (t :: Ty) (req :: Role) ->
    RoleTy rt rs t req ->
    ParRoleArgs sig rt rs bs cs ->
    ParRole sig rt req (substParamsU bs (eraseTy t)) (substParamsU cs (eraseTy t))
parRoleSubstParams sig rt rs bs t RPhant _ pras = case parRoleArgsTarget sig rt rs bs pras of
    Is cs -> PRolePhant (Is (substParamsU cs (eraseTy t)))
parRoleSubstParams sig rt rs bs t RNom rty pras = case rty of
    RTVar l ge -> case t of
        TVar p -> parRoleArgsNth sig rt rs bs p RNom l ge pras
    RTArr ra rb -> case t of
        TArr a b ->
            PRoleNom
                ( PNNode
                    ( PNCons
                        (unPRoleNom (parRoleSubstParams sig rt rs bs a RNom ra pras))
                        (PNCons (unPRoleNom (parRoleSubstParams sig rt rs bs b RNom rb pras)) PNNil)
                    )
                )
    RTAll rk rb -> case t of
        TAll k b ->
            let pras' = PRACons (PRoleNom PNVar) (parRoleArgsShift sig rt Zero rs bs pras)
             in PRoleNom
                    ( PNNode
                        ( PNCons
                            (parRoleSubstParamsKindNom sig rt rs bs k rk pras)
                            ( PNCons
                                (PNBind (unPRoleNom (parRoleSubstParams sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs) b RNom rb pras')))
                                PNNil
                            )
                        )
                    )
    RTPi ra rb -> case t of
        TPi a b ->
            let pras' = PRACons (PRoleNom PNVar) (parRoleArgsShift sig rt Zero rs bs pras)
             in PRoleNom
                    ( PNNode
                        ( PNCons
                            (unPRoleNom (parRoleSubstParams sig rt rs bs a RNom ra pras))
                            (PNCons (PNBind (unPRoleNom (parRoleSubstParams sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs) b RNom rb pras'))) PNNil)
                        )
                    )
    RTCoArr r1 r2 rb -> case t of
        TCoArr t1 t2 b ->
            let pras' = PRACons (PRoleNom PNVar) (parRoleArgsShift sig rt Zero rs bs pras)
             in PRoleNom
                    ( PNNode
                        ( PNCons
                            (PNNom (unPRoleNom (parRoleSubstParams sig rt rs bs t1 RNom r1 pras)))
                            ( PNCons
                                (PNNom (unPRoleNom (parRoleSubstParams sig rt rs bs t2 RNom r2 pras)))
                                (PNCons (PNBind (unPRoleNom (parRoleSubstParams sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs) b RNom rb pras'))) PNNil)
                            )
                        )
                    )
    RTCon _ rargs -> case t of
        TCon _ us -> PRoleNom (PNNode (parRoleSubstParamsNomArgs sig rt rs bs us rargs pras))
    RTPro _ rfs -> case t of
        TPro _ _ _ fs -> PRoleNom (PNCon (parRoleSubstParamsNomTys sig rt rs bs fs rfs pras))
parRoleSubstParams sig rt rs bs t RRep rty pras = case rty of
    RTVar l ge -> case t of
        TVar p -> parRoleArgsNth sig rt rs bs p RRep l ge pras
    RTArr ra rb -> case t of
        TArr a b ->
            PRoleRep
                ( PRNodeSucc
                    ( PRCons
                        (unPRoleRep (parRoleSubstParams sig rt rs bs a RRep ra pras))
                        (PRCons (unPRoleRep (parRoleSubstParams sig rt rs bs b RRep rb pras)) PRNil)
                    )
                )
    RTAll rk rb -> case t of
        TAll k b ->
            let pras' = PRACons (PRoleNom PNVar) (parRoleArgsShift sig rt Zero rs bs pras)
             in PRoleRep
                    ( PRNodeSucc
                        ( PRCons
                            (parRoleSubstParamsKindRep sig rt rs bs k rk pras)
                            ( PRCons
                                (PRBind (unPRoleRep (parRoleSubstParams sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs) b RRep rb pras')))
                                PRNil
                            )
                        )
                    )
    RTPi ra rb -> case t of
        TPi a b ->
            let pras' = PRACons (PRoleNom PNVar) (parRoleArgsShift sig rt Zero rs bs pras)
             in PRoleRep
                    ( PRNodeSucc
                        ( PRCons
                            (parNomToRep sig rt (substParamsU bs (eraseTy a)) (unPRoleNom (parRoleSubstParams sig rt rs bs a RNom ra pras)))
                            (PRCons (PRBind (unPRoleRep (parRoleSubstParams sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs) b RRep rb pras'))) PRNil)
                        )
                    )
    RTCoArr r1 r2 rb -> case t of
        TCoArr t1 t2 b ->
            let pras' = PRACons (PRoleNom PNVar) (parRoleArgsShift sig rt Zero rs bs pras)
             in PRoleRep
                    ( PRNodeSucc
                        ( PRCons
                            (PRNom (unPRoleNom (parRoleSubstParams sig rt rs bs t1 RNom r1 pras)))
                            ( PRCons
                                (PRNom (unPRoleNom (parRoleSubstParams sig rt rs bs t2 RNom r2 pras)))
                                (PRCons (PRBind (unPRoleRep (parRoleSubstParams sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs) b RRep rb pras'))) PRNil)
                            )
                        )
                    )
    RTCon l rargs -> case t of
        TCon d us -> case rolesOfLookup rt l of
            Refl -> PRoleRep (PRCon (parRoleSubstParamsRepArgs sig rt rs bs us (rolesOf rt d) rargs pras))
    RTPro _ rfs -> case t of
        TPro _ _ _ fs -> PRoleRep (PRHead EHCon (PNCon (parRoleSubstParamsNomTys sig rt rs bs fs rfs pras)))

-- | 'parRoleSubstParams' on a kind at nominal polarity.
parRoleSubstParamsKindNom ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (bs :: List U) (k :: Kind) ->
    RoleKind rt rs k ->
    ParRoleArgs sig rt rs bs cs ->
    ParNom (substParamsU bs (eraseKind k)) (substParamsU cs (eraseKind k))
parRoleSubstParamsKindNom _ _ _ _ KType RKType _ = PNNode PNNil
parRoleSubstParamsKindNom sig rt rs bs (KTy a) (RKTy ra) pras =
    PNNode (PNCons (PNNom (unPRoleNom (parRoleSubstParams sig rt rs bs a RNom ra pras))) PNNil)

-- | 'parRoleSubstParams' on a kind at representational polarity.
parRoleSubstParamsKindRep ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (bs :: List U) (k :: Kind) ->
    RoleKind rt rs k ->
    ParRoleArgs sig rt rs bs cs ->
    ParRep sig rt (substParamsU bs (eraseKind k)) (substParamsU cs (eraseKind k))
parRoleSubstParamsKindRep _ _ _ _ KType RKType _ = PRNodeSucc PRNil
parRoleSubstParamsKindRep sig rt rs bs (KTy a) (RKTy ra) pras =
    PRNodeSucc (PRCons (PRNom (unPRoleNom (parRoleSubstParams sig rt rs bs a RNom ra pras))) PRNil)

-- | 'parRoleSubstParams' on 'RoleArgs' at 'RNom' demand.
parRoleSubstParamsNomArgs ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (bs :: List U) (us :: List Ty) ->
    RoleArgs rt rs us drs RNom ->
    ParRoleArgs sig rt rs bs cs ->
    ParsNom (substParamsUs bs (eraseTys us)) (substParamsUs cs (eraseTys us))
parRoleSubstParamsNomArgs _ _ _ _ [] RANil _ = PNNil
parRoleSubstParamsNomArgs sig rt rs bs (u : us) (RACons ru rest) pras =
    PNCons
        (unPRoleNom (parRoleSubstParams sig rt rs bs u RNom ru pras))
        (parRoleSubstParamsNomArgs sig rt rs bs us rest pras)

-- | 'parRoleSubstParams' on 'RoleArgs' at 'RRep' demand.
parRoleSubstParamsRepArgs ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (bs :: List U) (us :: List Ty) (drs :: List Role) ->
    RoleArgs rt rs us drs RRep ->
    ParRoleArgs sig rt rs bs cs ->
    ParRoleArgs sig rt drs (substParamsUs bs (eraseTys us)) (substParamsUs cs (eraseTys us))
parRoleSubstParamsRepArgs _ _ _ _ [] [] RANil _ = PRANil
parRoleSubstParamsRepArgs sig rt rs bs (u : us) (r : drs) (RACons ru rest) pras =
    PRACons
        (parRoleSubstParams sig rt rs bs u r ru pras)
        (parRoleSubstParamsRepArgs sig rt rs bs us drs rest pras)

-- | 'parRoleSubstParams' on 'RoleTys' at 'RNom' demand.
parRoleSubstParamsNomTys ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (bs :: List U) (us :: List Ty) ->
    RoleTys rt rs us RNom ->
    ParRoleArgs sig rt rs bs cs ->
    ParsNom (substParamsUs bs (eraseTys us)) (substParamsUs cs (eraseTys us))
parRoleSubstParamsNomTys _ _ _ _ [] RTysNil _ = PNNil
parRoleSubstParamsNomTys sig rt rs bs (u : us) (RTysCons ru rest) pras =
    PNCons
        (unPRoleNom (parRoleSubstParams sig rt rs bs u RNom ru pras))
        (parRoleSubstParamsNomTys sig rt rs bs us rest pras)

-- | Complete development for one role-tagged argument.
devRole :: Sig -> RoleTable -> Role -> U -> U
devRole _ _ RNom u = devNom u
devRole sig rt RRep u = devRep sig rt u
devRole _ _ RPhant _ = UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) Zero []

-- | Complete development for role-tagged arguments.
devRoleArgs :: Sig -> RoleTable -> List Role -> List U -> List U
devRoleArgs _ _ _ [] = []
devRoleArgs sig rt [] (a : as) = devNom a : devRoleArgs sig rt [] as
devRoleArgs sig rt (r : rs) (a : as) = devRole sig rt r a : devRoleArgs sig rt rs as

-- | Complete development for 'ParRep'.
devRep :: Sig -> RoleTable -> U -> U
devRep _ _ (UVar x) = UVar x
devRep sig rt (UNode t d as) = devRepTag sig rt t d as
devRep sig rt (UBind b) = UBind (devRep sig rt b)
devRep _ _ (UNom u) = UNom (devNom u)
devRep _ _ (ULam b) = devNom (ULam b)
devRep _ _ (UApp f a) = devNom (UApp f a)
devRep _ _ (UCon d i as) = devNom (UCon d i as)
devRep _ _ (UCase s alts) = devNom (UCase s alts)
devRep _ _ (UCaseR s alts) = devNom (UCaseR s alts)
devRep _ _ (UFix b) = devNom (UFix b)

-- | 'devRep' of a 'UNode' by its tag.
devRepTag :: Sig -> RoleTable -> Nat -> Nat -> List U -> U
devRepTag sig rt Zero d as = devRepTagLen (sameLenU (rolesOf rt d) as) sig rt d as
devRepTag sig rt (Succ t) d as = UNode (Succ t) d (devsRep sig rt as)

-- | 'devRep' of a tag-0 'UNode' by arity match.
devRepTagLen :: Bool -> Sig -> RoleTable -> Nat -> List U -> U
devRepTagLen True sig rt d as = devRepNode d (devRoleArgs sig rt (rolesOf rt d) as) (nthMay sig d)
devRepTagLen False _ _ d as = UNode Zero d (devsNom as)

-- | 'devRep' of a tag-0 'UNode' by its declaration in @sig@.
devRepNode :: Nat -> List U -> Maybe Decl -> U
devRepNode d as Nothing = UNode Zero d as
devRepNode d as (Just (MkDecl _ _)) = UNode Zero d as
devRepNode _ as (Just (MkNewDecl _ rep)) = substParamsU (revUs as) (eraseTy rep)

-- | 'devRep' on a list.
devsRep :: Sig -> RoleTable -> List U -> List U
devsRep _ _ [] = []
devsRep sig rt (a : as) = devRep sig rt a : devsRep sig rt as

-- | Classification of declaration @d@ in @sig@.
type SigAt :: Sig -> Nat -> Type
data SigAt sig d where
    SigNone :: nthMay sig d :~: Nothing -> SigAt sig d
    SigData :: Lookup sig d (MkDecl ks cs) -> nthMay sig d :~: Just (MkDecl ks cs) -> SigAt sig d
    SigNew :: Is rep -> Lookup sig d (MkNewDecl ks rep) -> nthMay sig d :~: Just (MkNewDecl ks rep) -> SigAt sig d

-- | Classify declaration @d@ in @sig@.
sigAt :: foreach (sig :: Sig) (d :: Nat) -> SigAt sig d
sigAt [] _ = SigNone Refl
sigAt (MkDecl _ _ : _) Zero = SigData LHere Refl
sigAt (MkNewDecl _ rep : _) Zero = SigNew (Is rep) LHere Refl
sigAt (_ : sig) (Succ d) = case sigAt sig d of
    SigNone eq -> SigNone eq
    SigData l eq -> SigData (LThere l) eq
    SigNew irep l eq -> SigNew irep (LThere l) eq

-- | Triangle property for 'ParRole'.
triangleRole ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (r :: Role) (a :: U) ->
    ParRole sig rt r a b ->
    ParRole sig rt r b (devRole sig rt r a)
triangleRole _ _ _ RNom a (PRoleNom p) = PRoleNom (triangleNom a p)
triangleRole sig rt rsig RRep a (PRoleRep p) = PRoleRep (triangleRep sig rt rsig a p)
triangleRole _ _ _ RPhant _ (PRolePhant _) = PRolePhant (Is (UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) Zero []))

-- | Triangle property for 'ParRoleArgs'.
triangleRoleArgs ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (rs :: List Role) (as :: List U) ->
    ParRoleArgs sig rt rs as bs ->
    ParRoleArgs sig rt rs bs (devRoleArgs sig rt rs as)
triangleRoleArgs _ _ _ [] [] PRANil = PRANil
triangleRoleArgs sig rt rsig (r : rs) (a : as) (PRACons p rest) =
    PRACons (triangleRole sig rt rsig r a p) (triangleRoleArgs sig rt rsig rs as rest)

-- | Triangle property for 'ParRep'.
triangleRep ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (a :: U) ->
    ParRep sig rt a b ->
    ParRep sig rt b (devRep sig rt a)
triangleRep _ _ _ (UVar _) PRVar = PRVar
triangleRep _ _ _ (UVar _) (PRHead eh _) = case eh of {}
triangleRep sig rt rsig (UNode t d as) p = triangleRepNode sig rt rsig t d as p
triangleRep sig rt rsig (UBind b) (PRBind p) = PRBind (triangleRep sig rt rsig b p)
triangleRep _ _ _ (UBind _) (PRHead eh _) = case eh of {}
triangleRep _ _ _ (UNom u) (PRNom p) = PRNom (triangleNom u p)
triangleRep _ _ _ (UNom _) (PRHead eh _) = case eh of {}
triangleRep sig rt _ (ULam b) (PRHead EHLam p) = case parNomTarget (ULam b) p of
    Is b' -> parNomToRep sig rt b' (triangleNom (ULam b) p)
triangleRep sig rt _ (UApp f a) (PRHead EHApp p) = case parNomTarget (UApp f a) p of
    Is b' -> parNomToRep sig rt b' (triangleNom (UApp f a) p)
triangleRep sig rt _ (UCon d i as) (PRHead EHCon p) = case parNomTarget (UCon d i as) p of
    Is b' -> parNomToRep sig rt b' (triangleNom (UCon d i as) p)
triangleRep sig rt _ (UCase s alts) (PRHead EHCase p) = case parNomTarget (UCase s alts) p of
    Is b' -> parNomToRep sig rt b' (triangleNom (UCase s alts) p)
triangleRep sig rt _ (UCaseR s alts) (PRHead EHCaseR p) = case parNomTarget (UCaseR s alts) p of
    Is b' -> parNomToRep sig rt b' (triangleNom (UCaseR s alts) p)
triangleRep sig rt _ (UFix b) (PRHead EHFix p) = case parNomTarget (UFix b) p of
    Is b' -> parNomToRep sig rt b' (triangleNom (UFix b) p)

-- | 'triangleRep' for a 'UNode'.
triangleRepNode ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (t :: Nat) (d :: Nat) (as :: List U) ->
    ParRep sig rt (UNode t d as) b ->
    ParRep sig rt b (devRepTag sig rt t d as)
triangleRepNode sig rt rsig Zero d as (PRCon pras) = case parRoleArgsSameLen pras of
    Refl -> case sigAt sig d of
        SigNone Refl -> PRCon (triangleRoleArgs sig rt rsig (rolesOf rt d) as pras)
        SigData _ Refl -> PRCon (triangleRoleArgs sig rt rsig (rolesOf rt d) as pras)
        SigNew _ ld Refl -> PRNew ld (triangleRoleArgs sig rt rsig (rolesOf rt d) as pras)
triangleRepNode _ rt _ Zero d as (PRConBad bad ps) = case bad of
    Refl -> case sameLenUParsNom (rolesOf rt d) ps of
        Refl -> PRConBad bad (trianglesNom as ps)
triangleRepNode sig rt rsig Zero d as (PRNew ld pras) = case parRoleArgsSameLen pras of
    Refl -> case lookupVal sig ld of
        Is decl -> case decl of
            MkNewDecl _ rep -> case lookupNthMay ld of
                Refl -> case rolesNewAt rsig ld of
                    RolesNewAt lrs _ rrep -> case rolesOfLookup rt lrs of
                        Refl -> case parRoleArgsTarget sig rt (rolesOf rt d) as pras of
                            Is bs ->
                                unPRoleRep
                                    ( parRoleSubstParams
                                        sig
                                        rt
                                        (revRoles (rolesOf rt d))
                                        (revUs bs)
                                        rep
                                        RRep
                                        rrep
                                        (parRoleArgsRev (triangleRoleArgs sig rt rsig (rolesOf rt d) as pras))
                                    )
triangleRepNode sig rt rsig (Succ _) _ as (PRNodeSucc ps) = PRNodeSucc (trianglesRep sig rt rsig as ps)
triangleRepNode _ _ _ _ _ _ (PRHead eh _) = case eh of {}

-- | 'triangleRep' on a list.
trianglesRep ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (as :: List U) ->
    ParsRep sig rt as bs ->
    ParsRep sig rt bs (devsRep sig rt as)
trianglesRep _ _ _ [] PRNil = PRNil
trianglesRep sig rt rsig (a : as) (PRCons p ps) = PRCons (triangleRep sig rt rsig a p) (trianglesRep sig rt rsig as ps)

-- | Many representational parallel steps.
type ParRepStar sig rt = Star (ParRep sig rt)

-- | Many representational steps on each term of a list.
type StarArgsRep sig rt = All2 (ParRepStar sig rt)

-- | Many role-indexed steps on one argument.
type StarRole :: Sig -> RoleTable -> Role -> U -> U -> Type
data StarRole sig rt r a b where
    SRNom :: ParNomStar a b -> StarRole sig rt RNom a b
    SRRep :: ParRepStar sig rt a b -> StarRole sig rt RRep a b
    SRPhant :: Is b -> StarRole sig rt RPhant a b

-- | Many role-indexed steps on a list of arguments of matching arity.
type StarRoleArgs :: Sig -> RoleTable -> List Role -> List U -> List U -> Type
data StarRoleArgs sig rt rs as bs where
    SRANil :: StarRoleArgs sig rt [] [] []
    SRACons :: StarRole sig rt r a b -> StarRoleArgs sig rt rs as bs -> StarRoleArgs sig rt (r : rs) (a : as) (b : bs)

-- | 'StarRoleArgs' implies 'sameLenU' on its source arguments.
starRoleArgsSameLen :: StarRoleArgs sig rt rs as bs -> sameLenU rs as :~: True
starRoleArgsSameLen SRANil = Refl
starRoleArgsSameLen (SRACons _ rest) = starRoleArgsSameLen rest

-- | 'StarRoleArgs' implies 'sameLenU' on its target arguments.
starRoleArgsSameLenR :: StarRoleArgs sig rt rs as bs -> sameLenU rs bs :~: True
starRoleArgsSameLenR SRANil = Refl
starRoleArgsSameLenR (SRACons _ rest) = starRoleArgsSameLenR rest

-- | Two terms with a common reduct under 'ParRep'.
type JoinRep sig rt = Rew.Join (ParRep sig rt)

-- | Two lists with a common reduct under 'ParRep', term by term.
type JoinArgsRep sig rt = All2 (JoinRep sig rt)

-- | Role-indexed joinability.
type JoinRole :: Sig -> RoleTable -> Role -> U -> U -> Type
data JoinRole sig rt r a b where
    JRNom :: JoinNom a b -> JoinRole sig rt RNom a b
    JRRep :: JoinRep sig rt a b -> JoinRole sig rt RRep a b
    JRPhant :: JoinRole sig rt RPhant a b

-- | Role-indexed joinability on a list of arguments of matching arity.
type JoinRoleArgs :: Sig -> RoleTable -> List Role -> List U -> List U -> Type
data JoinRoleArgs sig rt rs as bs where
    JRANil :: JoinRoleArgs sig rt [] [] []
    JRACons :: JoinRole sig rt r a b -> JoinRoleArgs sig rt rs as bs -> JoinRoleArgs sig rt (r : rs) (a : as) (b : bs)

-- | Reverse-append two 'JoinRoleArgs' lists.
joinRoleArgsRevAppend ::
    JoinRoleArgs sig rt rs1 as1 bs1 ->
    JoinRoleArgs sig rt rs2 as2 bs2 ->
    JoinRoleArgs sig rt (revAppendRoles rs1 rs2) (revAppendUs as1 as2) (revAppendUs bs1 bs2)
joinRoleArgsRevAppend JRANil acc = acc
joinRoleArgsRevAppend (JRACons j rest) acc = joinRoleArgsRevAppend rest (JRACons j acc)

-- | Reverse a 'JoinRoleArgs' list.
joinRoleArgsRev ::
    JoinRoleArgs sig rt rs as bs ->
    JoinRoleArgs sig rt (revRoles rs) (revUs as) (revUs bs)
joinRoleArgsRev ja = joinRoleArgsRevAppend ja JRANil

-- | Target of many representational steps.
starRepTarget :: foreach (sig :: Sig) (rt :: RoleTable) (a :: U) -> ParRepStar sig rt a b -> Is b
starRepTarget _ _ a StarRefl = Is a
starRepTarget sig rt a (StarStep p rest) = case parRepTarget sig rt a p of
    Is b -> starRepTarget sig rt b rest

-- | Target recovery in 'Inspect' form for 'triangleToConfluentR'.
parRepTargetInspect :: foreach (sig :: Sig) (rt :: RoleTable) (a :: U) -> ParRep sig rt a b -> Inspect b
parRepTargetInspect sig rt a p = case parRepTarget sig rt a p of
    Is b -> Reveal b Refl

-- | Confluence of 'ParRep'.
confluenceRep ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (a :: U) ->
    ParRepStar sig rt a b ->
    ParRepStar sig rt a c ->
    JoinRep sig rt b c
confluenceRep sig rt rsig = triangleToConfluentR @(devRep sig rt) (parRepTargetInspect sig rt) (triangleRep sig rt rsig)

-- | Reflexivity of 'JoinRep'.
joinRepRefl :: JoinRep sig rt a a
joinRepRefl = Rew.joinRefl

-- | Symmetry of 'JoinRep'.
joinRepSym :: JoinRep sig rt a b -> JoinRep sig rt b a
joinRepSym = Rew.joinSym

-- | Transitivity of 'JoinRep'.
joinRepTrans ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (b :: U) ->
    JoinRep sig rt a b ->
    JoinRep sig rt b c ->
    JoinRep sig rt a c
joinRepTrans sig rt rsig = joinTransR (confluenceRep sig rt rsig)

-- | One 'ParRep' step gives 'JoinRep'.
joinRepStep :: ParRep sig rt a b -> JoinRep sig rt a b
joinRepStep p = Rew.MkJoin (starSingle p) StarRefl

-- | Lift 'ParNomStar' to 'ParRepStar'.
starNomToRep :: foreach (sig :: Sig) (rt :: RoleTable) (a :: U) -> ParNomStar a b -> ParRepStar sig rt a b
starNomToRep sig rt = Rew.starMapR parNomTargetInspect (\u p -> parNomToRep sig rt u p)

-- | Lift 'JoinNom' to 'JoinRep'.
joinNomToRep :: foreach (sig :: Sig) (rt :: RoleTable) (a :: U) (b :: U) -> JoinNom a b -> JoinRep sig rt a b
joinNomToRep sig rt = Rew.joinMapR parNomTargetInspect (\u p -> parNomToRep sig rt u p)

-- | Many representational steps on a list.
type ParsRepStar sig rt = Star (ParsRep sig rt)

-- | Steps of the head of a list under 'ParRep'.
parsRepStarHead :: foreach (sig :: Sig) (rt :: RoleTable) (as :: List U) -> ParRepStar sig rt a b -> ParsRepStar sig rt (a : as) (b : as)
parsRepStarHead _ _ _ StarRefl = StarRefl
parsRepStarHead sig rt as (StarStep p rest) = StarStep (PRCons p (parsRepRefl sig rt as)) (parsRepStarHead sig rt as rest)

-- | Steps of the tail of a list under 'ParRep'.
parsRepStarTail :: foreach (sig :: Sig) (rt :: RoleTable) (b :: U) -> ParsRepStar sig rt as bs -> ParsRepStar sig rt (b : as) (b : bs)
parsRepStarTail _ _ _ StarRefl = StarRefl
parsRepStarTail sig rt b (StarStep ps rest) = StarStep (PRCons (parRepRefl sig rt b) ps) (parsRepStarTail sig rt b rest)

-- | Combine element-wise representational reductions into a list reduction.
starArgsRepToPars :: foreach (sig :: Sig) (rt :: RoleTable) (as :: List U) -> StarArgsRep sig rt as bs -> ParsRepStar sig rt as bs
starArgsRepToPars _ _ [] ANil2 = StarRefl
starArgsRepToPars sig rt (a : as) (ACons2 s ss) = case starRepTarget sig rt a s of
    Is b -> starTrans (parsRepStarHead sig rt as s) (parsRepStarTail sig rt b (starArgsRepToPars sig rt as ss))

-- | Split 'JoinArgsRep' into two 'StarArgsRep'.
data SplitJoinRep (sig :: Sig) (rt :: RoleTable) (as :: List U) (bs :: List U) where
    SplitJoinRep :: StarArgsRep sig rt as us -> StarArgsRep sig rt bs us -> SplitJoinRep sig rt as bs

-- | See 'SplitJoinRep'.
splitJoinRep :: foreach (as :: List U) (bs :: List U) -> JoinArgsRep sig rt as bs -> SplitJoinRep sig rt as bs
splitJoinRep [] [] ANil2 = SplitJoinRep ANil2 ANil2
splitJoinRep (_ : as) (_ : bs) (ACons2 (Rew.MkJoin x y) ja) = case splitJoinRep as bs ja of
    SplitJoinRep sa sb -> SplitJoinRep (ACons2 x sa) (ACons2 y sb)
splitJoinRep [] (_ : _) ja = case ja of {}
splitJoinRep (_ : _) [] ja = case ja of {}

-- | Lift a list reduction to a non-zero-tag former under 'ParRep'.
parsRepStarNodeSucc ::
    forall sig rt t d as bs.
    ParsRepStar sig rt as bs ->
    ParRepStar sig rt (UNode (Succ t) d as) (UNode (Succ t) d bs)
parsRepStarNodeSucc StarRefl = StarRefl
parsRepStarNodeSucc (StarStep ps rest) = StarStep (PRNodeSucc ps) (parsRepStarNodeSucc rest)

-- | Joinable arguments give a joinable non-zero-tag former under 'ParRep'.
joinRepNodeSucc ::
    foreach (sig :: Sig) (rt :: RoleTable) (t :: Nat) (d :: Nat) (as :: List U) (bs :: List U) ->
    JoinArgsRep sig rt as bs ->
    JoinRep sig rt (UNode (Succ t) d as) (UNode (Succ t) d bs)
joinRepNodeSucc sig rt _ _ as bs ja = case splitJoinRep as bs ja of
    SplitJoinRep sa sb ->
        Rew.MkJoin
            (parsRepStarNodeSucc (starArgsRepToPars sig rt as sa))
            (parsRepStarNodeSucc (starArgsRepToPars sig rt bs sb))

-- | Many role-indexed steps on a list.
type ParRoleArgsStar sig rt rs = Star (ParRoleArgs sig rt rs)

-- | Target of 'StarRole'.
starRoleTarget :: foreach (sig :: Sig) (rt :: RoleTable) (r :: Role) (a :: U) -> StarRole sig rt r a b -> Is b
starRoleTarget _ _ RNom a (SRNom s) = starNomTarget a s
starRoleTarget sig rt RRep a (SRRep s) = starRepTarget sig rt a s
starRoleTarget _ _ RPhant _ (SRPhant ib) = ib

-- | Steps of the head of 'ParRoleArgs'.
parRoleArgsStarHead ::
    foreach (sig :: Sig) (rt :: RoleTable) (r :: Role) (rs :: List Role) (as :: List U) ->
    sameLenU rs as :~: True ->
    StarRole sig rt r a b ->
    ParRoleArgsStar sig rt (r : rs) (a : as) (b : as)
parRoleArgsStarHead _ _ RNom _ _ _ (SRNom StarRefl) = StarRefl
parRoleArgsStarHead sig rt RNom rs as eq (SRNom (StarStep p rest)) =
    StarStep (PRACons (PRoleNom p) (parRoleArgsRefl sig rt rs as eq)) (parRoleArgsStarHead sig rt RNom rs as eq (SRNom rest))
parRoleArgsStarHead _ _ RRep _ _ _ (SRRep StarRefl) = StarRefl
parRoleArgsStarHead sig rt RRep rs as eq (SRRep (StarStep p rest)) =
    StarStep (PRACons (PRoleRep p) (parRoleArgsRefl sig rt rs as eq)) (parRoleArgsStarHead sig rt RRep rs as eq (SRRep rest))
parRoleArgsStarHead sig rt RPhant rs as eq (SRPhant ib) =
    starSingle (PRACons (PRolePhant ib) (parRoleArgsRefl sig rt rs as eq))

-- | Steps of the tail of 'ParRoleArgs'.
parRoleArgsStarTail ::
    foreach (sig :: Sig) (rt :: RoleTable) (r :: Role) (b :: U) ->
    ParRoleArgsStar sig rt rs as bs ->
    ParRoleArgsStar sig rt (r : rs) (b : as) (b : bs)
parRoleArgsStarTail _ _ _ _ StarRefl = StarRefl
parRoleArgsStarTail sig rt r b (StarStep ps rest) =
    StarStep (PRACons (parRoleRefl sig rt r b) ps) (parRoleArgsStarTail sig rt r b rest)

-- | Combine element-wise role-indexed reductions into a list reduction.
starRoleArgsToPars ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (as :: List U) ->
    StarRoleArgs sig rt rs as bs ->
    ParRoleArgsStar sig rt rs as bs
starRoleArgsToPars _ _ [] [] SRANil = StarRefl
starRoleArgsToPars sig rt (r : rs) (a : as) (SRACons s ss) = case starRoleTarget sig rt r a s of
    Is b -> starTrans (parRoleArgsStarHead sig rt r rs as (starRoleArgsSameLen ss) s) (parRoleArgsStarTail sig rt r b (starRoleArgsToPars sig rt rs as ss))

-- | Split 'JoinRole' into two 'StarRole'.
data SplitJoinRole (sig :: Sig) (rt :: RoleTable) (r :: Role) (a :: U) (b :: U) where
    SplitJoinRole :: StarRole sig rt r a u -> StarRole sig rt r b u -> SplitJoinRole sig rt r a b

-- | See 'SplitJoinRole'.
splitJoinRole :: JoinRole sig rt r a b -> SplitJoinRole sig rt r a b
splitJoinRole (JRNom (Rew.MkJoin x y)) = SplitJoinRole (SRNom x) (SRNom y)
splitJoinRole (JRRep (Rew.MkJoin x y)) = SplitJoinRole (SRRep x) (SRRep y)
splitJoinRole JRPhant = SplitJoinRole (SRPhant (Is uPhant)) (SRPhant (Is uPhant))

-- | Split 'JoinRoleArgs' into two 'StarRoleArgs'.
data SplitJoinRoleArgs (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (as :: List U) (bs :: List U) where
    SplitJoinRoleArgs :: StarRoleArgs sig rt rs as us -> StarRoleArgs sig rt rs bs us -> SplitJoinRoleArgs sig rt rs as bs

-- | See 'SplitJoinRoleArgs'.
splitJoinRoleArgs :: foreach (as :: List U) (bs :: List U) -> JoinRoleArgs sig rt rs as bs -> SplitJoinRoleArgs sig rt rs as bs
splitJoinRoleArgs [] [] JRANil = SplitJoinRoleArgs SRANil SRANil
splitJoinRoleArgs (_ : as) (_ : bs) (JRACons j rest) = case splitJoinRole j of
    SplitJoinRole sa sb -> case splitJoinRoleArgs as bs rest of
        SplitJoinRoleArgs sas sbs -> SplitJoinRoleArgs (SRACons sa sas) (SRACons sb sbs)
splitJoinRoleArgs [] (_ : _) ja = case ja of {}
splitJoinRoleArgs (_ : _) [] ja = case ja of {}

-- | Lift a role-indexed list reduction to a tag-0 former under 'ParRep'.
parsRepStarCon ::
    forall sig rt d as bs.
    ParRoleArgsStar sig rt (rolesOf rt d) as bs ->
    ParRepStar sig rt (UNode Zero d as) (UNode Zero d bs)
parsRepStarCon StarRefl = StarRefl
parsRepStarCon (StarStep ps rest) = StarStep (PRCon ps) (parsRepStarCon rest)

-- | Joinable role-indexed arguments give a joinable tag-0 former under 'ParRep'.
joinRepCon ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (as :: List U) (bs :: List U) ->
    JoinRoleArgs sig rt (rolesOf rt d) as bs ->
    JoinRep sig rt (UNode Zero d as) (UNode Zero d bs)
joinRepCon sig rt d as bs ja = case splitJoinRoleArgs as bs ja of
    SplitJoinRoleArgs sa sb ->
        Rew.MkJoin
            (parsRepStarCon (starRoleArgsToPars sig rt (rolesOf rt d) as sa))
            (parsRepStarCon (starRoleArgsToPars sig rt (rolesOf rt d) bs sb))

-- | Joinable bodies give a joinable binder under 'ParRep'.
joinRepBind :: JoinRep sig rt a b -> JoinRep sig rt (UBind a) (UBind b)
joinRepBind = Rew.joinImage @UBind PRBind

-- | Nominally joinable payloads give a joinable 'UNom' under 'ParRep'.
joinRepNom :: JoinNom a b -> JoinRep sig rt (UNom a) (UNom b)
joinRepNom = Rew.joinImage @UNom PRNom

-- | Many representational steps under a shift.
starRepShift :: foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (a :: U) -> ParRepStar sig rt a b -> ParRepStar sig rt (shiftU c a) (shiftU c b)
starRepShift _ _ _ _ StarRefl = StarRefl
starRepShift sig rt c a (StarStep p rest) = case parRepTarget sig rt a p of
    Is a1 -> StarStep (parRepShift sig rt c a p) (starRepShift sig rt c a1 rest)

-- | Shifting preserves 'JoinRep'.
joinRepShift :: foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (a :: U) (b :: U) -> JoinRep sig rt a b -> JoinRep sig rt (shiftU c a) (shiftU c b)
joinRepShift sig rt c a b (Rew.MkJoin x y) = Rew.MkJoin (starRepShift sig rt c a x) (starRepShift sig rt c b y)

-- | Shifting preserves 'JoinRole'.
joinRoleShift :: foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (r :: Role) (a :: U) (b :: U) -> JoinRole sig rt r a b -> JoinRole sig rt r (shiftU c a) (shiftU c b)
joinRoleShift _ _ c RNom a b (JRNom j) = JRNom (joinNomShift c a b j)
joinRoleShift sig rt c RRep a b (JRRep j) = JRRep (joinRepShift sig rt c a b j)
joinRoleShift _ _ _ RPhant _ _ JRPhant = JRPhant

-- | Shifting preserves 'JoinRoleArgs'.
joinRoleArgsShift ::
    foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (rs :: List Role) (as :: List U) (bs :: List U) ->
    JoinRoleArgs sig rt rs as bs ->
    JoinRoleArgs sig rt rs (shiftUs c as) (shiftUs c bs)
joinRoleArgsShift _ _ _ [] [] [] JRANil = JRANil
joinRoleArgsShift sig rt c (r : rs) (a : as) (b : bs) (JRACons j rest) =
    JRACons (joinRoleShift sig rt c r a b j) (joinRoleArgsShift sig rt c rs as bs rest)
joinRoleArgsShift _ _ _ (_ : _) [] _ ja = case ja of {}
joinRoleArgsShift _ _ _ (_ : _) _ [] ja = case ja of {}
joinRoleArgsShift _ _ _ [] (_ : _) _ ja = case ja of {}
joinRoleArgsShift _ _ _ [] _ (_ : _) ja = case ja of {}

-- | Many representational steps under a substitution.
starRepSubst :: foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (s :: U) (a :: U) -> ParRepStar sig rt a b -> ParRepStar sig rt (substU c s a) (substU c s b)
starRepSubst _ _ _ _ _ StarRefl = StarRefl
starRepSubst sig rt c s a (StarStep p rest) = case parRepTarget sig rt a p of
    Is a1 -> StarStep (parRepSubst sig rt c s (parNomRefl s) a p) (starRepSubst sig rt c s a1 rest)

-- | Substitution preserves 'JoinRep'.
joinRepSubst :: foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (s :: U) (a :: U) (b :: U) -> JoinRep sig rt a b -> JoinRep sig rt (substU c s a) (substU c s b)
joinRepSubst sig rt c s a b (Rew.MkJoin x y) = Rew.MkJoin (starRepSubst sig rt c s a x) (starRepSubst sig rt c s b y)

-- | Reflexivity of 'JoinRole'.
joinRoleRefl :: foreach (r :: Role) -> JoinRole sig rt r a a
joinRoleRefl RNom = JRNom joinNomRefl
joinRoleRefl RRep = JRRep joinRepRefl
joinRoleRefl RPhant = JRPhant

-- | Weaken 'JoinRole' along 'RoleGe'.
joinRoleGe ::
    foreach (sig :: Sig) (rt :: RoleTable) (r :: Role) (req :: Role) (a :: U) (b :: U) ->
    RoleGe r req ->
    JoinRole sig rt r a b ->
    JoinRole sig rt req a b
joinRoleGe _ _ _ RPhant _ _ _ _ = JRPhant
joinRoleGe _ _ RRep RRep _ _ RGRep jr = jr
joinRoleGe _ _ RNom RNom _ _ RGNom jr = jr
joinRoleGe sig rt RNom RRep a b RGNom (JRNom j) = JRRep (joinNomToRep sig rt a b j)

-- | No representational steps of each term.
starArgsRepRefl :: foreach (as :: List U) -> StarArgsRep sig rt as as
starArgsRepRefl = all2Refl (\_ -> StarRefl)

-- | One representational step of each term, then more steps.
starArgsRepCons :: ParsRep sig rt as bs -> StarArgsRep sig rt bs cs -> StarArgsRep sig rt as cs
starArgsRepCons PRNil ANil2 = ANil2
starArgsRepCons (PRCons p ps) (ACons2 s ss) = ACons2 (StarStep p s) (starArgsRepCons ps ss)

-- | Meet two 'StarArgsRep'.
meetArgsRep :: StarArgsRep sig rt as us -> StarArgsRep sig rt bs us -> JoinArgsRep sig rt as bs
meetArgsRep ANil2 ANil2 = ANil2
meetArgsRep (ACons2 x sa) (ACons2 y sb) = ACons2 (Rew.MkJoin x y) (meetArgsRep sa sb)

-- | Reflexivity of 'StarRole'.
starRoleRefl :: foreach (r :: Role) (a :: U) -> StarRole sig rt r a a
starRoleRefl RNom _ = SRNom StarRefl
starRoleRefl RRep _ = SRRep StarRefl
starRoleRefl RPhant a = SRPhant (Is a)

-- | Reflexivity of 'StarRoleArgs' at matching arity.
starRoleArgsRefl ::
    foreach (rs :: List Role) (as :: List U) ->
    sameLenU rs as :~: True ->
    StarRoleArgs sig rt rs as as
starRoleArgsRefl [] [] Refl = SRANil
starRoleArgsRefl (r : rs) (a : as) eq = SRACons (starRoleRefl r a) (starRoleArgsRefl rs as eq)
starRoleArgsRefl [] (_ : _) eq = case eq of {}
starRoleArgsRefl (_ : _) [] eq = case eq of {}

-- | Prepend one 'ParRole' step to 'StarRole'.
starRoleCons :: ParRole sig rt r a b -> StarRole sig rt r b c -> StarRole sig rt r a c
starRoleCons (PRoleNom p) (SRNom s) = SRNom (StarStep p s)
starRoleCons (PRoleRep p) (SRRep s) = SRRep (StarStep p s)
starRoleCons (PRolePhant _) (SRPhant c) = SRPhant c

-- | Prepend one 'ParRoleArgs' step to 'StarRoleArgs'.
starRoleArgsCons :: ParRoleArgs sig rt rs as bs -> StarRoleArgs sig rt rs bs cs -> StarRoleArgs sig rt rs as cs
starRoleArgsCons PRANil SRANil = SRANil
starRoleArgsCons (PRACons p ps) (SRACons s ss) = SRACons (starRoleCons p s) (starRoleArgsCons ps ss)

-- | Meet two 'StarRole'.
meetRole :: StarRole sig rt r a u -> StarRole sig rt r b u -> JoinRole sig rt r a b
meetRole (SRNom x) (SRNom y) = JRNom (Rew.MkJoin x y)
meetRole (SRRep x) (SRRep y) = JRRep (Rew.MkJoin x y)
meetRole (SRPhant _) (SRPhant _) = JRPhant

-- | Meet two 'StarRoleArgs'.
meetRoleArgs :: StarRoleArgs sig rt rs as us -> StarRoleArgs sig rt rs bs us -> JoinRoleArgs sig rt rs as bs
meetRoleArgs SRANil SRANil = JRANil
meetRoleArgs (SRACons x sa) (SRACons y sb) = JRACons (meetRole x y) (meetRoleArgs sa sb)

-- | Steps from a non-zero-tag former keep its head under 'ParRep'.
data FromNodeRepSucc (sig :: Sig) (rt :: RoleTable) (t :: Nat) (d :: Nat) (as :: List U) (u :: U) where
    FromNodeRepSucc :: StarArgsRep sig rt as bs -> FromNodeRepSucc sig rt t d as (UNode (Succ t) d bs)

-- | See 'FromNodeRepSucc'.
fromNodeRepSucc ::
    foreach (sig :: Sig) (rt :: RoleTable) (as :: List U) ->
    ParRepStar sig rt (UNode (Succ t) d as) u ->
    FromNodeRepSucc sig rt t d as u
fromNodeRepSucc _ _ as StarRefl = FromNodeRepSucc (starArgsRepRefl as)
fromNodeRepSucc sig rt as (StarStep (PRNodeSucc ps) rest) = case parsRepTarget sig rt as ps of
    Is bs -> case fromNodeRepSucc sig rt bs rest of
        FromNodeRepSucc ss -> FromNodeRepSucc (starArgsRepCons ps ss)
fromNodeRepSucc _ _ _ (StarStep (PRHead eh _) _) = case eh of {}

-- | Result of 'nodeJoinRepSucc'.
data NodeJoinRepSucc (sig :: Sig) (rt :: RoleTable) (t1 :: Nat) (d1 :: Nat) (as :: List U) (b :: U) where
    NodeJoinRepSucc :: JoinArgsRep sig rt as bs -> NodeJoinRepSucc sig rt t d as (UNode (Succ t) d bs)

-- | Two 'ParRep'-joinable non-zero-tag formers have the same tag and datum.
nodeJoinRepSucc ::
    foreach (sig :: Sig) (rt :: RoleTable) (as :: List U) (bs :: List U) ->
    JoinRep sig rt (UNode (Succ t1) d1 as) (UNode (Succ t2) d2 bs) ->
    NodeJoinRepSucc sig rt t1 d1 as (UNode (Succ t2) d2 bs)
nodeJoinRepSucc sig rt as bs (Rew.MkJoin x y) = case fromNodeRepSucc sig rt as x of
    FromNodeRepSucc sa -> case fromNodeRepSucc sig rt bs y of
        FromNodeRepSucc sb -> NodeJoinRepSucc (meetArgsRep sa sb)

-- | Steps from an algebraic datatype former keep its head under 'ParRep'.
data FromNodeRepData (sig :: Sig) (rt :: RoleTable) (d :: Nat) (as :: List U) (u :: U) where
    FromNodeRepData :: StarRoleArgs sig rt (rolesOf rt d) as bs -> FromNodeRepData sig rt d as (UNode Zero d bs)
    FromNodeRepDataBad :: sameLenU (rolesOf rt d) as :~: False -> StarArgsNom as bs -> FromNodeRepData sig rt d as (UNode Zero d bs)

-- | Dispatch 'StarRefl' in 'fromNodeRepData' by 'sameLenU'.
fromNodeRepDataRefl ::
    foreach (rt :: RoleTable) (d :: Nat) (as :: List U) (b :: Bool) ->
    sameLenU (rolesOf rt d) as :~: b ->
    FromNodeRepData sig rt d as (UNode Zero d as)
fromNodeRepDataRefl rt d as True eq = FromNodeRepData (starRoleArgsRefl (rolesOf rt d) as eq)
fromNodeRepDataRefl _ _ as False eq = FromNodeRepDataBad eq (starArgsNomRefl as)

-- | See 'FromNodeRepData'.
fromNodeRepData ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (as :: List U) ->
    Lookup sig d (MkDecl ks cs) ->
    ParRepStar sig rt (UNode Zero d as) u ->
    FromNodeRepData sig rt d as u
fromNodeRepData _ rt d as _ StarRefl = fromNodeRepDataRefl rt d as (sameLenU (rolesOf rt d) as) Refl
fromNodeRepData sig rt d as ld (StarStep (PRCon pras) rest) = case parRoleArgsTarget sig rt (rolesOf rt d) as pras of
    Is bs -> case parRoleArgsSameLenR pras of
        Refl -> case fromNodeRepData sig rt d bs ld rest of
            FromNodeRepData ss -> FromNodeRepData (starRoleArgsCons pras ss)
            FromNodeRepDataBad bad _ -> case bad of {}
fromNodeRepData sig rt d as ld (StarStep (PRConBad bad ps) rest) = case parNomTargets as ps of
    Is bs -> case sameLenUParsNom (rolesOf rt d) ps of
        Refl -> case fromNodeRepData sig rt d bs ld rest of
            FromNodeRepData ss -> case starRoleArgsSameLen ss of
                Refl -> case bad of {}
            FromNodeRepDataBad _ ss -> FromNodeRepDataBad bad (starArgsNomCons ps ss)
fromNodeRepData _ _ _ _ ld (StarStep (PRNew ld' _) _) = case lookupUnique ld ld' of {}
fromNodeRepData _ _ _ _ _ (StarStep (PRHead eh _) _) = case eh of {}

-- | Result of 'nodeJoinRepData'.
data NodeJoinRepData (sig :: Sig) (rt :: RoleTable) (d1 :: Nat) (as :: List U) (b :: U) where
    NodeJoinRepData :: JoinRoleArgs sig rt (rolesOf rt d) as bs -> NodeJoinRepData sig rt d as (UNode Zero d bs)
    NodeJoinRepDataBad :: JoinArgsNom as bs -> NodeJoinRepData sig rt d as (UNode Zero d bs)

-- | Two 'ParRep'-joinable algebraic datatype formers are the same datatype with role-joinable (or, at mismatched arity, nominally joinable) arguments.
nodeJoinRepData ::
    foreach (sig :: Sig) (rt :: RoleTable) (d1 :: Nat) (d2 :: Nat) (as :: List U) (bs :: List U) ->
    Lookup sig d1 (MkDecl ks1 cs1) ->
    Lookup sig d2 (MkDecl ks2 cs2) ->
    JoinRep sig rt (UNode Zero d1 as) (UNode Zero d2 bs) ->
    NodeJoinRepData sig rt d1 as (UNode Zero d2 bs)
nodeJoinRepData sig rt d1 d2 as bs l1 l2 (Rew.MkJoin x y) = case fromNodeRepData sig rt d1 as l1 x of
    FromNodeRepData sa -> case fromNodeRepData sig rt d2 bs l2 y of
        FromNodeRepData sb -> NodeJoinRepData (meetRoleArgs sa sb)
        FromNodeRepDataBad bad2 sb -> case starRoleArgsSameLenR sa of
            Refl -> case sameLenUStarArgsNom (rolesOf rt d1) sb of
                Refl -> case bad2 of {}
    FromNodeRepDataBad bad1 sa -> case fromNodeRepData sig rt d2 bs l2 y of
        FromNodeRepData sb -> case starRoleArgsSameLenR sb of
            Refl -> case sameLenUStarArgsNom (rolesOf rt d1) sa of
                Refl -> case bad1 of {}
        FromNodeRepDataBad _ sb -> NodeJoinRepDataBad (meetArgsNom sa sb)

-- | An algebraic datatype former cannot join a non-zero-tag former under 'ParRep'.
nodeJoinRepDataSucc ::
    foreach (sig :: Sig) (rt :: RoleTable) (d1 :: Nat) (as :: List U) (bs :: List U) ->
    Lookup sig d1 (MkDecl ks cs) ->
    JoinRep sig rt (UNode Zero d1 as) (UNode (Succ t2) d2 bs) ->
    r
nodeJoinRepDataSucc sig rt d1 as bs l1 (Rew.MkJoin x y) = case fromNodeRepData sig rt d1 as l1 x of
    FromNodeRepData _ -> case fromNodeRepSucc sig rt bs y of {}
    FromNodeRepDataBad _ _ -> case fromNodeRepSucc sig rt bs y of {}

-- | Steps from a binder keep the binder under 'ParRep'.
data FromBindRep (sig :: Sig) (rt :: RoleTable) (a :: U) (u :: U) where
    FromBindRep :: ParRepStar sig rt a b -> FromBindRep sig rt a (UBind b)

-- | See 'FromBindRep'.
fromBindRep :: ParRepStar sig rt (UBind a) u -> FromBindRep sig rt a u
fromBindRep StarRefl = FromBindRep StarRefl
fromBindRep (StarStep (PRBind p) rest) = case fromBindRep rest of
    FromBindRep s -> FromBindRep (StarStep p s)
fromBindRep (StarStep (PRHead eh _) _) = case eh of {}

-- | Two 'ParRep'-joinable binders have 'ParRep'-joinable bodies.
bindJoinRep :: JoinRep sig rt (UBind a) (UBind b) -> JoinRep sig rt a b
bindJoinRep (Rew.MkJoin x y) = case fromBindRep x of
    FromBindRep sa -> case fromBindRep y of
        FromBindRep sb -> Rew.MkJoin sa sb

-- | Steps from 'UNom' under 'ParRep' stay 'UNom' and step strictly by 'ParNom'.
data FromNomRep (a :: U) (u :: U) where
    FromNomRep :: ParNomStar a b -> FromNomRep a (UNom b)

-- | See 'FromNomRep'.
fromNomRep :: ParRepStar sig rt (UNom a) u -> FromNomRep a u
fromNomRep StarRefl = FromNomRep StarRefl
fromNomRep (StarStep (PRNom p) rest) = case fromNomRep rest of
    FromNomRep s -> FromNomRep (StarStep p s)
fromNomRep (StarStep (PRHead eh _) _) = case eh of {}

-- | The 'UNom' barrier: 'ParRep'-joinable 'UNom' terms are 'ParNom'-joinable.
nomJoinFromRep :: JoinRep sig rt (UNom a) (UNom b) -> JoinNom a b
nomJoinFromRep (Rew.MkJoin x y) = case fromNomRep x of
    FromNomRep sa -> case fromNomRep y of
        FromNomRep sb -> Rew.MkJoin sa sb
