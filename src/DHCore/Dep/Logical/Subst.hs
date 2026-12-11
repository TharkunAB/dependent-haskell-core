{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Note [Substituting a list]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
@SubOk sig gt sl g@ takes the source context @g@ to the target context @gt@.
Each head replacement is typed under the whole tail: its 'Hit' lives in @gt@,
not in the part of @gt@ that the tail replacements have already passed. This
is @Delta |- sigma : Gamma@ of logrel-mltt (Abel, Oehman and Vezzosi, POPL
2018). The 'Hit' is the kernel premise. The 'LogicalTypeHit' is the logical
kind of a replaced type variable. 'SubLogTerms' holds the logical typing of
the term replacements. It is a separate list, because a kernel 'HasType' does
not give a 'LogicalHasType'.

'logicalHasTypeSubstList' proves the substitution theorem by induction on
the source context, as 'DHCore.Dep.Logical.NbE.closeHasTypePre' does for
'CloseSub'. The prefix @pre@ of entries that the term has passed grows by one
entry in each step. The tail goes first. Then 'logicalHasTypeSubst' of
"DHCore.Dep.Logical.SubstTyping" replaces the head, at the cutoff
@lenEntries pre@, under the prefix. For an empty source context the proof
weakens the term by the whole target context at the end of the prefix
('logicalHasTypeWkBlock'): one 'Insert' for each target entry, with
'logicalHasTypeWk'. This is the nil clause of the list action.

The proof differs from the closed one in two places. The 'Hit' of the head
lives in the target context @gt@, not in @[]@, so 'buildSubUnderPre' ends in
@SZ@ at @gt@. And the entries of the prefix are shifted by the target length
('actPreOff' with 'SLNil'), not left as they are.
-}
module DHCore.Dep.Logical.Subst (
    SubOk (..),
    SubLogTerms (..),
    ctxAppend (..),
    snocEntry (..),
    substPre (..),
    shiftPre (..),
    actPreOff (..),
    ctxAppendNil (..),
    appendSnoc (..),
    lenSnoc (..),
    lenActPre (..),
    actEntryAtCons (..),
    actEntryAtNilSucc (..),
    actEntryAtNilZero (..),
    actPreOffNilZero (..),
    actPreOffNilSucc (..),
    actPreSnoc (..),
    actPreStep (..),
    insertPre (..),
    buildSubUnderPre (..),
    buildLshUnderPre (..),
    logicalHasTypeSubstList (..),
    SubVarRes (..),
    subOkVar (..),
    closeToSubOk (..),
) where

import DHCore.Dep.Context
import DHCore.Dep.Lemmas (substShiftE (..))
import DHCore.Dep.Logical.NbE (CloseSub (..), LogicalTypeHit (..), SemHit (..), SubList (..), lenEntries (..), lthWk (..), semHitToHit (..), semHitToLth (..), shiftEN (..), shiftEntryN (..), shiftRArgN (..))
import DHCore.Dep.Logical.SubAction
import DHCore.Dep.Logical.SubActionCon (actEAtShift, actEAtVarZero, actEntryAtShift)
import DHCore.Dep.Logical.SubstTyping (LogicalSubHit (..), LogicalTermHit (..), logicalHasTypeSubst (..), lshWk (..))
import DHCore.Dep.Logical.Typing
import DHCore.Dep.Logical.Weaken (logicalHasTypeWk (..))
import DHCore.Dep.Retained
import DHCore.Dep.Subst (Hit (..), SubstAt (..), under (..))
import DHCore.Dep.Syntax hiding (shiftEN)
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | A typed list of replacements: @SubOk sig gt sl g@ takes @g@ to the target context @gt@.
type SubOk :: Sig -> List Entry -> SubList -> List Entry -> Type
data SubOk sig gt sl g where
    SONil :: SubOk sig gt SLNil []
    SOCons ::
        SubOk sig gt rest g ->
        Hit sig gt k0 e0 (actEntryAt (lenEntries gt) Zero rest en) ->
        LogicalTypeHit sig gt e0 (actEntryAt (lenEntries gt) Zero rest en) ->
        SubOk sig gt (SLCons k0 e0 rest) (en : g)

-- | The logical typing of the term replacements of a 'SubOk'.
type SubLogTerms :: Sig -> List Entry -> SubList -> List Entry -> Type
data SubLogTerms sig gt sl g where
    SLTNil :: SubLogTerms sig gt SLNil []
    SLTCons ::
        SubLogTerms sig gt rest g ->
        LogicalTermHit sig gt e0 (actEntryAt (lenEntries gt) Zero rest en) ->
        SubLogTerms sig gt (SLCons k0 e0 rest) (en : g)

-- | Append two context segments.
ctxAppend :: List Entry -> List Entry -> List Entry
ctxAppend [] ys = ys
ctxAppend (x : xs) ys = x : ctxAppend xs ys

-- | Append one entry at the end of a context prefix.
snocEntry :: List Entry -> Entry -> List Entry
snocEntry [] y = [y]
snocEntry (x : xs) y = x : snocEntry xs y

-- | @ctxAppend pre [] == pre@.
ctxAppendNil :: foreach (pre :: List Entry) -> ctxAppend pre [] :~: pre
ctxAppendNil [] = Refl
ctxAppendNil (_ : pre) = case ctxAppendNil pre of Refl -> Refl

-- | @ctxAppend (snocEntry pre en) g == ctxAppend pre (en : g)@.
appendSnoc :: foreach (pre :: List Entry) (en :: Entry) (g :: List Entry) -> ctxAppend (snocEntry pre en) g :~: ctxAppend pre (en : g)
appendSnoc [] _ _ = Refl
appendSnoc (_ : pre) en g = case appendSnoc pre en g of Refl -> Refl

-- | @lenEntries (snocEntry pre en) == Succ (lenEntries pre)@.
lenSnoc :: foreach (pre :: List Entry) (en :: Entry) -> lenEntries (snocEntry pre en) :~: Succ (lenEntries pre)
lenSnoc [] _ = Refl
lenSnoc (_ : pre) en = case lenSnoc pre en of Refl -> Refl

-- | Apply the list action across a context prefix at offset @off@, with target length @n@.
actPreOff :: Nat -> Nat -> SubList -> List Entry -> List Entry
actPreOff _ _ _ [] = []
actPreOff n off sl (b : pre) = actEntryAt n (plus off (lenEntries pre)) sl b : actPreOff n off sl pre

-- | Apply one replacement across a context prefix.
substPre :: RArg -> Expr -> List Entry -> List Entry
substPre _ _ [] = []
substPre k0 e0 (b : pre) =
    substEntry (lenEntries pre) (cohEvidence (shiftRArgN (lenEntries pre) k0) (shiftEN (lenEntries pre) e0)) b
        : substPre k0 e0 pre

-- | Shift each entry of a context prefix at its own cutoff.
shiftPre :: List Entry -> List Entry
shiftPre [] = []
shiftPre (b : pre) = shiftEntry (lenEntries pre) b : shiftPre pre

-- | @lenEntries (actPreOff n off sl pre) == lenEntries pre@.
lenActPre :: foreach (n :: Nat) (off :: Nat) (sl :: SubList) (pre :: List Entry) -> lenEntries (actPreOff n off sl pre) :~: lenEntries pre
lenActPre _ _ _ [] = Refl
lenActPre n off sl (_ : pre) = case lenActPre n off sl pre of Refl -> Refl

-- | The action of a head replacement on an entry.
actEntryAtCons :: foreach (n :: Nat) (c :: Nat) (k0 :: RArg) (e0 :: Expr) (rest :: SubList) (b :: Entry) -> actEntryAt n c (SLCons k0 e0 rest) b :~: substEntry c (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (actEntryAt n (Succ c) rest b)
actEntryAtCons _ _ _ _ _ (EType _) = Refl
actEntryAtCons _ _ _ _ _ (ETerm _) = Refl
actEntryAtCons _ _ _ _ _ (ERet _) = Refl
actEntryAtCons _ _ _ _ _ (ETypeR _) = Refl
actEntryAtCons _ _ _ _ _ (ECoer _ _) = Refl
actEntryAtCons _ _ _ _ _ (ECoerR _ _) = Refl
actEntryAtCons _ _ _ _ _ (ESizeOrd _) = Refl
actEntryAtCons _ _ _ _ _ (ESizeSub _ _) = Refl

-- | The action of the empty list is the shift by the target length.
actEntryAtNilSucc :: foreach (n :: Nat) (c :: Nat) (b :: Entry) -> actEntryAt (Succ n) c SLNil b :~: shiftEntry c (actEntryAt n c SLNil b)
actEntryAtNilSucc _ _ (EType _) = Refl
actEntryAtNilSucc _ _ (ETerm _) = Refl
actEntryAtNilSucc _ _ (ERet _) = Refl
actEntryAtNilSucc _ _ (ETypeR _) = Refl
actEntryAtNilSucc _ _ (ECoer _ _) = Refl
actEntryAtNilSucc _ _ (ECoerR _ _) = Refl
actEntryAtNilSucc _ _ (ESizeOrd _) = Refl
actEntryAtNilSucc _ _ (ESizeSub _ _) = Refl

-- | The action of the empty list at target length 'Zero' is the identity.
actEntryAtNilZero :: foreach (c :: Nat) (b :: Entry) -> actEntryAt Zero c SLNil b :~: b
actEntryAtNilZero _ (EType _) = Refl
actEntryAtNilZero _ (ETerm _) = Refl
actEntryAtNilZero _ (ERet _) = Refl
actEntryAtNilZero _ (ETypeR _) = Refl
actEntryAtNilZero _ (ECoer _ _) = Refl
actEntryAtNilZero _ (ECoerR _ _) = Refl
actEntryAtNilZero _ (ESizeOrd _) = Refl
actEntryAtNilZero _ (ESizeSub _ _) = Refl

-- | @actPreOff Zero off SLNil pre == pre@.
actPreOffNilZero :: foreach (off :: Nat) (pre :: List Entry) -> actPreOff Zero off SLNil pre :~: pre
actPreOffNilZero _ [] = Refl
actPreOffNilZero off (b : pre) = case actEntryAtNilZero (plus off (lenEntries pre)) b of
    Refl -> case actPreOffNilZero off pre of Refl -> Refl

-- | One more shift of the target moves each entry of the prefix once more.
actPreOffNilSucc :: foreach (n :: Nat) (pre :: List Entry) -> actPreOff (Succ n) Zero SLNil pre :~: shiftPre (actPreOff n Zero SLNil pre)
actPreOffNilSucc _ [] = Refl
actPreOffNilSucc n (b : pre) = case lenActPre n Zero SLNil pre of
    Refl -> case actEntryAtNilSucc n (lenEntries pre) b of
        Refl -> case actPreOffNilSucc n pre of Refl -> Refl

-- | @actPreOff n Zero sl (snocEntry pre en)@ splits off the entry @en@.
actPreSnoc :: foreach (n :: Nat) (sl :: SubList) (pre :: List Entry) (en :: Entry) -> actPreOff n Zero sl (snocEntry pre en) :~: snocEntry (actPreOff n (Succ Zero) sl pre) (actEntryAt n Zero sl en)
actPreSnoc _ _ [] _ = Refl
actPreSnoc n sl (_ : pre) en = case lenSnoc pre en of
    Refl -> case actPreSnoc n sl pre en of Refl -> Refl

-- | One replacement applied after the rest of the list.
actPreStep :: foreach (n :: Nat) (k0 :: RArg) (e0 :: Expr) (rest :: SubList) (pre :: List Entry) -> substPre k0 e0 (actPreOff n (Succ Zero) rest pre) :~: actPreOff n Zero (SLCons k0 e0 rest) pre
actPreStep _ _ _ _ [] = Refl
actPreStep n k0 e0 rest (b : pre) =
    case lenActPre n (Succ Zero) rest pre of
        Refl -> case actEntryAtCons n (lenEntries pre) k0 e0 rest b of
            Refl -> case actPreStep n k0 e0 rest pre of Refl -> Refl

-- | An 'Insert' at the end of a prefix.
insertPre :: forall en. foreach (pre :: List Entry) (g :: List Entry) -> Insert (lenEntries pre) en (ctxAppend pre g) (ctxAppend (shiftPre pre) (en : g))
insertPre [] _ = InsZ
insertPre (_ : pre) g = InsS (insertPre pre g)

-- | Weaken a logical typing derivation by a whole target context at the end of the prefix.
logicalHasTypeWkBlock ::
    forall r.
    foreach (sig :: Sig) (gt :: List Entry) (pre :: List Entry) (lvl :: Level) (e :: Expr) ->
    LogicalHasType sig pre lvl e r ->
    LogicalHasType sig (ctxAppend (actPreOff (lenEntries gt) Zero SLNil pre) gt) lvl (shiftEAtN (lenEntries gt) (lenEntries pre) e) (shiftTyAtN (lenEntries gt) (lenEntries pre) r)
logicalHasTypeWkBlock _ [] pre _ _ d = case actPreOffNilZero Zero pre of
    Refl -> case ctxAppendNil pre of Refl -> d
logicalHasTypeWkBlock sig (x : gt) pre lvl e d =
    let d1 = logicalHasTypeWkBlock sig gt pre lvl e d
     in case actPreOffNilSucc (lenEntries gt) pre of
            Refl -> case lenActPre (lenEntries gt) Zero SLNil pre of
                Refl ->
                    logicalHasTypeWk
                        sig
                        (lenEntries pre)
                        (ctxAppend (actPreOff (lenEntries gt) Zero SLNil pre) gt)
                        (shiftEAtN (lenEntries gt) (lenEntries pre) e)
                        (insertPre @x (actPreOff (lenEntries gt) Zero SLNil pre) gt)
                        d1

-- | Build a single-variable 'SubstAt' under an arbitrary prefix, with an arbitrary target context.
buildSubUnderPre ::
    foreach (sig :: Sig) (gt :: List Entry) (k0 :: RArg) (e0 :: Expr) (en :: Entry) (pre :: List Entry) ->
    Hit sig gt k0 e0 en ->
    SubstAt sig (lenEntries pre) (ctxAppend pre (en : gt)) (ctxAppend (substPre k0 e0 pre) gt) (shiftRArgN (lenEntries pre) k0) (shiftEN (lenEntries pre) e0) (shiftEntryN (lenEntries pre) en)
buildSubUnderPre _ _ _ _ en [] hit = SZ (Is en) hit
buildSubUnderPre sig gt k0 e0 en (_ : pre) hit = under sig (lenEntries pre) (ctxAppend (substPre k0 e0 pre) gt) (buildSubUnderPre sig gt k0 e0 en pre hit)

-- | Build the logical data of a replacement under an arbitrary prefix.
buildLshUnderPre ::
    foreach (sig :: Sig) (gt :: List Entry) (k0 :: RArg) (e0 :: Expr) (en :: Entry) (pre :: List Entry) ->
    LogicalSubHit sig gt e0 en ->
    LogicalSubHit sig (ctxAppend (substPre k0 e0 pre) gt) (shiftEN (lenEntries pre) e0) (shiftEntryN (lenEntries pre) en)
buildLshUnderPre _ _ _ _ _ [] lsh = lsh
buildLshUnderPre sig gt k0 e0 en (_ : pre) lsh = lshWk sig (ctxAppend (substPre k0 e0 pre) gt) (shiftEN (lenEntries pre) e0) (buildLshUnderPre sig gt k0 e0 en pre lsh)

-- | The substitution theorem of 'LogicalHasType' for a typed list. See Note [Substituting a list].
logicalHasTypeSubstList ::
    forall r.
    foreach (sig :: Sig) (gt :: List Entry) (g :: List Entry) (sl :: SubList) (pre :: List Entry) (lvl :: Level) (e :: Expr) ->
    SubOk sig gt sl g ->
    SubLogTerms sig gt sl g ->
    LogicalHasType sig (ctxAppend pre g) lvl e r ->
    LogicalHasType sig (ctxAppend (actPreOff (lenEntries gt) Zero sl pre) gt) lvl (actEAt (lenEntries gt) (lenEntries pre) sl e) (actTyAt (lenEntries gt) (lenEntries pre) sl r)
logicalHasTypeSubstList sig gt [] SLNil pre lvl e SONil SLTNil d = case ctxAppendNil pre of
    Refl -> logicalHasTypeWkBlock sig gt pre lvl e d
logicalHasTypeSubstList sig gt (en : g) (SLCons k0 e0 rest) pre lvl e (SOCons so hit lth) (SLTCons slt ltm) d =
    case appendSnoc pre en g of
        Refl ->
            let d1 = logicalHasTypeSubstList sig gt g rest (snocEntry pre en) lvl e so slt d
             in case lenSnoc pre en of
                    Refl -> case actPreSnoc (lenEntries gt) rest pre en of
                        Refl -> case appendSnoc (actPreOff (lenEntries gt) (Succ Zero) rest pre) (actEntryAt (lenEntries gt) Zero rest en) gt of
                            Refl -> case lenActPre (lenEntries gt) (Succ Zero) rest pre of
                                Refl -> case actPreStep (lenEntries gt) k0 e0 rest pre of
                                    Refl ->
                                        logicalHasTypeSubst
                                            sig
                                            lvl
                                            (lenEntries pre)
                                            (ctxAppend (actPreOff (lenEntries gt) (Succ Zero) rest pre) (actEntryAt (lenEntries gt) Zero rest en : gt))
                                            (ctxAppend (substPre k0 e0 (actPreOff (lenEntries gt) (Succ Zero) rest pre)) gt)
                                            (shiftRArgN (lenEntries pre) k0)
                                            (shiftEN (lenEntries pre) e0)
                                            (actEAt (lenEntries gt) (Succ (lenEntries pre)) rest e)
                                            (buildSubUnderPre sig gt k0 e0 (actEntryAt (lenEntries gt) Zero rest en) (actPreOff (lenEntries gt) (Succ Zero) rest pre) hit)
                                            (buildLshUnderPre sig gt k0 e0 (actEntryAt (lenEntries gt) Zero rest en) (actPreOff (lenEntries gt) (Succ Zero) rest pre) (LSH lth ltm))
                                            d1

-- | Every 'CloseSub' is a 'SubOk' at the empty target context.
closeToSubOk :: foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (sl :: SubList) -> CloseSub sig rt g sl -> SubOk sig [] sl g
closeToSubOk _ _ [] SLNil CSNil = SONil
closeToSubOk sig rt (en : g) (SLCons _ _ rest) (CSCons cs sh) =
    case closeEntryAtEq Zero rest en of
        Refl -> SOCons (closeToSubOk sig rt g rest cs) (semHitToHit sig sh) (semHitToLth sig sh)

-- | The result of looking up a context variable in a typed list.
type SubVarRes :: Sig -> List Entry -> Expr -> Entry -> Type
data SubVarRes sig gt e en where
    SubVarRes :: foreach (k0 :: RArg) -> Hit sig gt k0 e en -> LogicalTypeHit sig gt e en -> LogicalTermHit sig gt e en -> SubVarRes sig gt e en

-- | Look up a context variable in a typed list: the open form of @closeVar@.
subOkVar ::
    foreach (sig :: Sig) (gt :: List Entry) (g :: List Entry) (sl :: SubList) (x :: Nat) ->
    SubOk sig gt sl g ->
    SubLogTerms sig gt sl g ->
    LookupEntry g x en ->
    SubVarRes sig gt (actEAt (lenEntries gt) Zero sl (EVar x)) (actEntryAt (lenEntries gt) Zero sl en)
subOkVar _ gt (en0 : _) (SLCons k0 e0 rest) Zero (SOCons _ hit lth) (SLTCons _ ltm) EHere =
    case actEAtVarZero (lenEntries gt) Zero rest of
        Refl -> case actEntryAtCons (lenEntries gt) Zero k0 e0 rest (shiftEntry Zero en0) of
            Refl -> case actEntryAtShift (lenEntries gt) Zero rest en0 of
                Refl -> case substShiftEntry Zero (cohEvidence k0 e0) (actEntryAt (lenEntries gt) Zero rest en0) of
                    Refl -> SubVarRes k0 hit lth ltm
subOkVar sig gt (_ : g) (SLCons k0 e0 rest) (Succ x) (SOCons so _ _) (SLTCons slt _) (EThere l) =
    case entryAt g l of
        Is en' -> case actEAtShift (lenEntries gt) Zero rest (EVar x) of
            Refl -> case actEntryAtCons (lenEntries gt) Zero k0 e0 rest (shiftEntry Zero en') of
                Refl -> case substShiftE Zero (cohEvidence k0 e0) (actEAt (lenEntries gt) Zero rest (EVar x)) of
                    Refl -> case actEntryAtShift (lenEntries gt) Zero rest en' of
                        Refl -> case substShiftEntry Zero (cohEvidence k0 e0) (actEntryAt (lenEntries gt) Zero rest en') of
                            Refl -> subOkVar sig gt g rest x so slt l
