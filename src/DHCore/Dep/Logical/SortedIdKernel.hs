{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Note [Kernel identity law]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
"DHCore.Dep.Logical.SortedId" proves the identity law on the generic term
'Tm4'. This module transports it to the kernel sorts 'Kind', 'Ty', 'Expr' and
'RArg'.

'descRs' maps a 'SubList' to the replacement records of its image. 'toActTy'
and its siblings show that the kernel action is 'act4' on the image. The
shifted replacement of the cons clause is the shifted image of the
replacement ('descCohN').

The identity list 'idSL' of a context without size entries satisfies
'FixL' for the classes of its entries ('fixId'). The proof reads only the
class of each entry, not the typing content of 'LogicalWfCtx'. The
constructors of 'LogicalWfCtx' exclude size entries, and a size variable has
no hit. The tail of 'idSL' is the
shifted list. So its image is the shifted image ('descRsShift'), and
'fixShift' moves the offset by one.

The law is conditional on 'SortedL'. This condition is the sort condition of
Pico: a variable occurs at the sort of its entry. A typed value satisfies it.
The proof of this is the follow-up (13b-4b, slice 3). Nothing here assumes it
for a typed value.
-}
module DHCore.Dep.Logical.SortedIdKernel (
    shiftTm4NZero (..),
    shiftTms4NZero (..),
    shiftArg4NZero (..),
    shiftArgs4NZero (..),
    shiftTm4NSucc (..),
    shiftTms4NSucc (..),
    shiftArg4NSucc (..),
    shiftArgs4NSucc (..),
    eqShiftReplN (..),
    cohShiftN (..),
    descCohN (..),
    descRs (..),
    clsOf (..),
    clsList (..),
    mapShift (..),
    descRsShift (..),
    fixShift (..),
    fixId (..),
    lwcTail (..),
    tgtGen (..),
    lenShiftSL (..),
    lenIdSL (..),
    tgtId (..),
    toShiftKAtN (..),
    toActK (..),
    idLawK (..),
    toShiftTyAtN (..),
    toActTy (..),
    idLawTy (..),
    toShiftEAtN (..),
    toActE (..),
    idLawE (..),
    toShiftRArgAtN (..),
    toActRArg (..),
    idLawRArg (..),
) where

import DHCore.Arith (plusSucc, plusZero)
import DHCore.Dep.Desc (Arg4 (..), Repl4 (..), Tm4 (..), shiftArg4 (..), shiftArgs4 (..), shiftRepl4 (..), shiftTm4 (..), shiftTms4 (..))
import DHCore.Dep.Logical.NbE (SubList (..), lenEntries (..), shiftEN (..), shiftRArgN (..))
import DHCore.Dep.Logical.SortedId
import DHCore.Dep.Logical.SubAction
import DHCore.Dep.Logical.SubActionWk
import DHCore.Dep.Logical.SubstIdList
import DHCore.Dep.Logical.Typing (LogicalWfCtx (..))
import DHCore.Dep.Reflect (shiftCohEvidence (..))
import DHCore.Dep.Syntax hiding (shiftEN)
import DHCore.Dep.Syntax.Desc
import DHCore.Dep.Syntax.DescLaws
import DHCore.Dep.Typing (Entry (..))
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | No shift is the identity.
shiftTm4NZero :: forall {tag}. foreach (c :: Nat) (t :: Tm4 tag) -> shiftTm4N Zero c t :~: t
shiftTm4NZero _ (DVar _ _) = Refl
shiftTm4NZero c (DCon _ as) = case shiftArgs4NZero c as of Refl -> Refl

-- | 'shiftTm4NZero' on a list of terms.
shiftTms4NZero :: forall {tag}. foreach (c :: Nat) (ts :: List (Tm4 tag)) -> shiftTms4N Zero c ts :~: ts
shiftTms4NZero _ [] = Refl
shiftTms4NZero c (t : ts) = case shiftTm4NZero c t of
    Refl -> case shiftTms4NZero c ts of Refl -> Refl

-- | 'shiftTm4NZero' on one constructor field.
shiftArg4NZero :: forall {tag}. foreach (c :: Nat) (a :: Arg4 tag) -> shiftArg4N Zero c a :~: a
shiftArg4NZero c (AOne t) = case shiftTm4NZero c t of Refl -> Refl
shiftArg4NZero c (AMany ts) = case shiftTms4NZero c ts of Refl -> Refl
shiftArg4NZero c (AUnder a) = case shiftArg4NZero (Succ c) a of Refl -> Refl

-- | 'shiftTm4NZero' on a list of constructor fields.
shiftArgs4NZero :: forall {tag}. foreach (c :: Nat) (as :: List (Arg4 tag)) -> shiftArgs4N Zero c as :~: as
shiftArgs4NZero _ [] = Refl
shiftArgs4NZero c (a : as) = case shiftArg4NZero c a of
    Refl -> case shiftArgs4NZero c as of Refl -> Refl

-- | One more shift is the outer shift.
shiftTm4NSucc :: forall {tag}. foreach (n :: Nat) (c :: Nat) (t :: Tm4 tag) -> shiftTm4N (Succ n) c t :~: shiftTm4 c (shiftTm4N n c t)
shiftTm4NSucc _ _ (DVar _ _) = Refl
shiftTm4NSucc n c (DCon _ as) = case shiftArgs4NSucc n c as of Refl -> Refl

-- | 'shiftTm4NSucc' on a list of terms.
shiftTms4NSucc :: forall {tag}. foreach (n :: Nat) (c :: Nat) (ts :: List (Tm4 tag)) -> shiftTms4N (Succ n) c ts :~: shiftTms4 c (shiftTms4N n c ts)
shiftTms4NSucc _ _ [] = Refl
shiftTms4NSucc n c (t : ts) = case shiftTm4NSucc n c t of
    Refl -> case shiftTms4NSucc n c ts of Refl -> Refl

-- | 'shiftTm4NSucc' on one constructor field.
shiftArg4NSucc :: forall {tag}. foreach (n :: Nat) (c :: Nat) (a :: Arg4 tag) -> shiftArg4N (Succ n) c a :~: shiftArg4 c (shiftArg4N n c a)
shiftArg4NSucc n c (AOne t) = case shiftTm4NSucc n c t of Refl -> Refl
shiftArg4NSucc n c (AMany ts) = case shiftTms4NSucc n c ts of Refl -> Refl
shiftArg4NSucc n c (AUnder a) = case shiftArg4NSucc n (Succ c) a of Refl -> Refl

-- | 'shiftTm4NSucc' on a list of constructor fields.
shiftArgs4NSucc :: forall {tag}. foreach (n :: Nat) (c :: Nat) (as :: List (Arg4 tag)) -> shiftArgs4N (Succ n) c as :~: shiftArgs4 c (shiftArgs4N n c as)
shiftArgs4NSucc _ _ [] = Refl
shiftArgs4NSucc n c (a : as) = case shiftArg4NSucc n c a of
    Refl -> case shiftArgs4NSucc n c as of Refl -> Refl

-- | The generic and the kernel iterated shifts of a replacement agree.
eqShiftReplN :: foreach (c :: Nat) (r :: Repl4 SynTag) -> shiftReplN4 c r :~: shiftRepl4N c r
eqShiftReplN Zero _ = Refl
eqShiftReplN (Succ c) r = case eqShiftReplN c r of Refl -> Refl

-- | Shifting a coherent replacement @c@ times shifts its parts @c@ times.
cohShiftN :: foreach (c :: Nat) (k :: RArg) (e :: Expr) -> shiftReplN c (cohEvidence k e) :~: cohEvidence (shiftRArgN c k) (shiftEN c e)
cohShiftN Zero _ _ = Refl
cohShiftN (Succ c) k e = case cohShiftN c k e of
    Refl -> shiftCohEvidence Zero (shiftRArgN c k) (shiftEN c e)

-- | The image of the shifted coherent replacement is the shifted image.
descCohN :: foreach (c :: Nat) (k :: RArg) (e :: Expr) -> toDescRepl (cohEvidence (shiftRArgN c k) (shiftEN c e)) :~: shiftReplN4 c (toDescRepl (cohEvidence k e))
descCohN c k e = case cohShiftN c k e of
    Refl -> case toShiftReplN c (cohEvidence k e) of
        Refl -> case eqShiftReplN c (toDescRepl (cohEvidence k e)) of Refl -> Refl

-- | The images of the replacements of a list.
descRs :: SubList -> List (Repl4 SynTag)
descRs SLNil = []
descRs (SLCons k0 e0 rest) = toDescRepl (cohEvidence k0 e0) : descRs rest

-- | The class of the position of an entry.
clsOf :: Entry -> Cls
clsOf (EType _) = CTm
clsOf (ETerm _) = CTm
clsOf (ERet _) = CTm
clsOf (ETypeR _) = CTm
clsOf (ECoer _ _) = CCo
clsOf (ECoerR _ _) = CRCo
clsOf (ESizeOrd _) = CSzO
clsOf (ESizeSub _ _) = CSzS

-- | The classes of the positions of a context.
clsList :: List Entry -> List Cls
clsList [] = []
clsList (en : g) = clsOf en : clsList g

-- | Shift each replacement record at cutoff 'Zero'.
mapShift :: forall {tag}. List (Repl4 tag) -> List (Repl4 tag)
mapShift [] = []
mapShift (r : rs) = shiftRepl4 Zero r : mapShift rs

-- | The image of the shifted list is the shifted image.
descRsShift :: foreach (sl :: SubList) -> descRs (shiftSL sl) :~: mapShift (descRs sl)
descRsShift SLNil = Refl
descRsShift (SLCons k0 e0 rest) =
    case shiftCohEvidence Zero k0 e0 of
        Refl -> case toShiftRepl Zero (cohEvidence k0 e0) of
            Refl -> case descRsShift rest of Refl -> Refl

-- | Shifting the replacements moves the offset by one.
fixShift :: forall {tag} cs (rs :: List (Repl4 tag)) k. FixL cs rs k -> FixL cs (mapShift rs) (Succ k)
fixShift FixNil = FixNil
fixShift (FixCons h t) = FixCons (hitShift h) (fixShift t)

-- | The tail of a 'LogicalWfCtx'.
lwcTail :: LogicalWfCtx sig (en : g) -> LogicalWfCtx sig g
lwcTail (LWCType w) = w
lwcTail (LWCTypeIdx _ w) = w
lwcTail (LWCTerm _ w) = w
lwcTail (LWCTermPrim w) = w
lwcTail (LWCRet _ w) = w
lwcTail (LWCTypeR _ w) = w
lwcTail (LWCCoer _ _ w) = w
lwcTail (LWCCoerR _ _ w) = w

-- | The identity list of a context without size entries fixes its classes.
fixId :: forall sig. foreach (g :: List Entry) -> LogicalWfCtx sig g -> FixL (clsList g) (descRs (idSL g)) Zero
fixId [] LWCNil = FixNil
fixId (_ : g) (LWCType w) = case descRsShift (idSL g) of Refl -> FixCons HitTm (fixShift (fixId g w))
fixId (_ : g) (LWCTypeIdx _ w) = case descRsShift (idSL g) of Refl -> FixCons HitTm (fixShift (fixId g w))
fixId (_ : g) (LWCTerm _ w) = case descRsShift (idSL g) of Refl -> FixCons HitTm (fixShift (fixId g w))
fixId (_ : g) (LWCTermPrim w) = case descRsShift (idSL g) of Refl -> FixCons HitTm (fixShift (fixId g w))
fixId (_ : g) (LWCRet _ w) = case descRsShift (idSL g) of Refl -> FixCons HitTm (fixShift (fixId g w))
fixId (_ : g) (LWCTypeR _ w) = case descRsShift (idSL g) of Refl -> FixCons HitTm (fixShift (fixId g w))
fixId (_ : g) (LWCCoer _ _ w) = case descRsShift (idSL g) of Refl -> FixCons HitCo (fixShift (fixId g w))
fixId (_ : g) (LWCCoerR _ _ w) = case descRsShift (idSL g) of Refl -> FixCons HitRCo (fixShift (fixId g w))

-- | The target length of the image of a list.
tgtGen :: foreach (sl :: SubList) (k :: Nat) -> Target (plus (lenSL sl) k) k (descRs sl)
tgtGen SLNil _ = TgtNil
tgtGen (SLCons _ _ rest) k = case plusSucc (lenSL rest) k of
    Refl -> TgtCons (tgtGen rest (Succ k))

-- | Shifting the replacements keeps the length.
lenShiftSL :: foreach (sl :: SubList) -> lenSL (shiftSL sl) :~: lenSL sl
lenShiftSL SLNil = Refl
lenShiftSL (SLCons _ _ rest) = case lenShiftSL rest of Refl -> Refl

-- | The identity list has the length of its context.
lenIdSL :: foreach (g :: List Entry) -> lenSL (idSL g) :~: lenEntries g
lenIdSL [] = Refl
lenIdSL (_ : g) = case lenShiftSL (idSL g) of
    Refl -> case lenIdSL g of Refl -> Refl

-- | The target length of the image of the identity list.
tgtId :: foreach (g :: List Entry) -> Target (lenEntries g) Zero (descRs (idSL g))
tgtId g = case lenIdSL g of
    Refl -> case plusZero (lenEntries g) of
        Refl -> tgtGen (idSL g) Zero

-- | The nil clause of the action on 'Kind' as 'shiftTm4N'.
toShiftKAtN :: foreach (n :: Nat) (c :: Nat) (t :: Kind) -> toDescK (shiftKindAtN n c t) :~: shiftTm4N n c (toDescK t)
toShiftKAtN Zero c t = case shiftTm4NZero c (toDescK t) of Refl -> Refl
toShiftKAtN (Succ n) c t = case toShiftK c (shiftKindAtN n c t) of
    Refl -> case toShiftKAtN n c t of
        Refl -> case shiftTm4NSucc n c (toDescK t) of Refl -> Refl

-- | The list action on 'Kind' is 'act4' on the image.
toActK :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (t :: Kind) -> toDescK (actKindAt n c sl t) :~: act4 n c (descRs sl) (toDescK t)
toActK n c SLNil t = toShiftKAtN n c t
toActK n c (SLCons k0 e0 rest) t =
    case toSubstK c (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (actKindAt n (Succ c) rest t) of
        Refl -> case toActK n (Succ c) rest t of
            Refl -> case descCohN c k0 e0 of
                Refl -> case eqShiftReplN c (toDescRepl (cohEvidence k0 e0)) of Refl -> Refl

-- | The identity law of the list action on 'Kind' for sorted values.
idLawK :: forall sig. foreach (g :: List Entry) (t :: Kind) -> LogicalWfCtx sig g -> SortedL Zero (clsList g) (toDescK t) -> actKindAt (lenEntries g) Zero (idSL g) t :~: t
idLawK g t w s =
    toDescKInj (actKindAt (lenEntries g) Zero (idSL g) t) t $
        case toActK (lenEntries g) Zero (idSL g) t of
            Refl -> case lawTm4 (lenEntries g) Zero Zero (descRs (idSL g)) (toDescK t) (tgtId g) (fixId g w) s of
                Refl -> case shiftTm4NZero Zero (toDescK t) of
                    Refl -> Refl

-- | The nil clause of the action on 'Ty' as 'shiftTm4N'.
toShiftTyAtN :: foreach (n :: Nat) (c :: Nat) (t :: Ty) -> toDescTy (shiftTyAtN n c t) :~: shiftTm4N n c (toDescTy t)
toShiftTyAtN Zero c t = case shiftTm4NZero c (toDescTy t) of Refl -> Refl
toShiftTyAtN (Succ n) c t = case toShiftTy c (shiftTyAtN n c t) of
    Refl -> case toShiftTyAtN n c t of
        Refl -> case shiftTm4NSucc n c (toDescTy t) of Refl -> Refl

-- | The list action on 'Ty' is 'act4' on the image.
toActTy :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (t :: Ty) -> toDescTy (actTyAt n c sl t) :~: act4 n c (descRs sl) (toDescTy t)
toActTy n c SLNil t = toShiftTyAtN n c t
toActTy n c (SLCons k0 e0 rest) t =
    case toSubstTy c (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (actTyAt n (Succ c) rest t) of
        Refl -> case toActTy n (Succ c) rest t of
            Refl -> case descCohN c k0 e0 of
                Refl -> case eqShiftReplN c (toDescRepl (cohEvidence k0 e0)) of Refl -> Refl

-- | The identity law of the list action on 'Ty' for sorted values.
idLawTy :: forall sig. foreach (g :: List Entry) (t :: Ty) -> LogicalWfCtx sig g -> SortedL Zero (clsList g) (toDescTy t) -> actTyAt (lenEntries g) Zero (idSL g) t :~: t
idLawTy g t w s =
    toDescTyInj (actTyAt (lenEntries g) Zero (idSL g) t) t $
        case toActTy (lenEntries g) Zero (idSL g) t of
            Refl -> case lawTm4 (lenEntries g) Zero Zero (descRs (idSL g)) (toDescTy t) (tgtId g) (fixId g w) s of
                Refl -> case shiftTm4NZero Zero (toDescTy t) of
                    Refl -> Refl

-- | The nil clause of the action on 'Expr' as 'shiftTm4N'.
toShiftEAtN :: foreach (n :: Nat) (c :: Nat) (t :: Expr) -> toDescE (shiftEAtN n c t) :~: shiftTm4N n c (toDescE t)
toShiftEAtN Zero c t = case shiftTm4NZero c (toDescE t) of Refl -> Refl
toShiftEAtN (Succ n) c t = case toShiftE c (shiftEAtN n c t) of
    Refl -> case toShiftEAtN n c t of
        Refl -> case shiftTm4NSucc n c (toDescE t) of Refl -> Refl

-- | The list action on 'Expr' is 'act4' on the image.
toActE :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (t :: Expr) -> toDescE (actEAt n c sl t) :~: act4 n c (descRs sl) (toDescE t)
toActE n c SLNil t = toShiftEAtN n c t
toActE n c (SLCons k0 e0 rest) t =
    case toSubstE c (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (actEAt n (Succ c) rest t) of
        Refl -> case toActE n (Succ c) rest t of
            Refl -> case descCohN c k0 e0 of
                Refl -> case eqShiftReplN c (toDescRepl (cohEvidence k0 e0)) of Refl -> Refl

-- | The identity law of the list action on 'Expr' for sorted values.
idLawE :: forall sig. foreach (g :: List Entry) (t :: Expr) -> LogicalWfCtx sig g -> SortedL Zero (clsList g) (toDescE t) -> actEAt (lenEntries g) Zero (idSL g) t :~: t
idLawE g t w s =
    toDescEInj (actEAt (lenEntries g) Zero (idSL g) t) t $
        case toActE (lenEntries g) Zero (idSL g) t of
            Refl -> case lawTm4 (lenEntries g) Zero Zero (descRs (idSL g)) (toDescE t) (tgtId g) (fixId g w) s of
                Refl -> case shiftTm4NZero Zero (toDescE t) of
                    Refl -> Refl

-- | The nil clause of the action on 'RArg' as 'shiftTm4N'.
toShiftRArgAtN :: foreach (n :: Nat) (c :: Nat) (t :: RArg) -> toDescRArg (shiftRArgAtN n c t) :~: shiftTm4N n c (toDescRArg t)
toShiftRArgAtN Zero c t = case shiftTm4NZero c (toDescRArg t) of Refl -> Refl
toShiftRArgAtN (Succ n) c t = case toShiftRArg c (shiftRArgAtN n c t) of
    Refl -> case toShiftRArgAtN n c t of
        Refl -> case shiftTm4NSucc n c (toDescRArg t) of Refl -> Refl

-- | The list action on 'RArg' is 'act4' on the image.
toActRArg :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (t :: RArg) -> toDescRArg (actRArgAt n c sl t) :~: act4 n c (descRs sl) (toDescRArg t)
toActRArg n c SLNil t = toShiftRArgAtN n c t
toActRArg n c (SLCons k0 e0 rest) t =
    case toSubstRArg c (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (actRArgAt n (Succ c) rest t) of
        Refl -> case toActRArg n (Succ c) rest t of
            Refl -> case descCohN c k0 e0 of
                Refl -> case eqShiftReplN c (toDescRepl (cohEvidence k0 e0)) of Refl -> Refl

-- | The identity law of the list action on 'RArg' for sorted values.
idLawRArg :: forall sig. foreach (g :: List Entry) (t :: RArg) -> LogicalWfCtx sig g -> SortedL Zero (clsList g) (toDescRArg t) -> actRArgAt (lenEntries g) Zero (idSL g) t :~: t
idLawRArg g t w s =
    toDescRArgInj (actRArgAt (lenEntries g) Zero (idSL g) t) t $
        case toActRArg (lenEntries g) Zero (idSL g) t of
            Refl -> case lawTm4 (lenEntries g) Zero Zero (descRs (idSL g)) (toDescRArg t) (tgtId g) (fixId g w) s of
                Refl -> case shiftTm4NZero Zero (toDescRArg t) of
                    Refl -> Refl
