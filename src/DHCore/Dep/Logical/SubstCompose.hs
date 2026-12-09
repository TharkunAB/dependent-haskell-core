{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeAbstractions #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Note [Composing typed lists]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
@SubOk sig g2 sl1 g1@ and @SubOk sig g3 sl2 g2@ give
@SubOk sig g3 (compSL (lenEntries g3) sl1 sl2) g1@ ('compSubOk'). The head
replacement of the composite is @sl2@ acting on the head replacement of
@sl1@. Its entry in @g3@ is @sl2@ acting on the entry of @sl1@, by
'actEntryComp' and 'subOkLen' (the length of @sl2@ is the length of @g2@).

The 'Hit' is acted on by 'hitSubstList', one case for each kernel form. Each
case folds the kernel judgment of the replacement with the fold of its
sort ('hasTypeSubstList', 'hasKindSubstList', 'coHasSubstList',
'rcoHasSubstList'), and it rewrites the index of the 'Hit' with the
constructor lemmas of the list action ('actRArgNom', 'actCoRefl',
'actTyUnit', 'actETy', 'actEUnreflect'). 'actEUnreflect' needs the replacements
of @sl2@ to be canonical. The hits of the 'SubOk' give that. The size
entries have a kernel 'Hit', but no 'LogicalTypeHit', so they cannot occur
in a 'SubOk'. The logical kind data is acted on by 'lthSubstList' with
'logicalKindSubstList'. The logical term data of a 'SubLogTerms' is acted on
by 'ltmSubstList' with 'logicalHasTypeSubstList'. So 'compSubLogTerms' makes
composition hold for 'LogicalHasType' too.

Identity. 'compSL' with the identity list needs the identity law, and the
Note [Composing list actions] in "DHCore.Dep.Logical.SubAction" explains that
it holds only for well-sorted syntax. This module therefore has no identity
substitution of a context.

CloseSub. 'closeToSubOk' in "DHCore.Dep.Logical.Subst" maps 'CloseSub' to
'SubOk' at the empty target context. So 'CloseSub' is that instance for the
kernel and kind-level judgments. It is not the instance for 'LogicalHasType':
a 'SemHit' holds a kernel 'HasType', and no map goes from 'HasType' to
'LogicalHasType'. The logical term data stays in 'SubLogTerms'.
-}

module DHCore.Dep.Logical.SubstCompose (
    buildLthUnderPre (..),
    hasTypeWkBlock (..),
    hasTypeSubstList (..),
    hasKindWkBlock (..),
    hasKindSubstList (..),
    coHasWkBlock (..),
    coHasSubstList (..),
    rcoHasWkBlock (..),
    rcoHasSubstList (..),
    logicalKindWkBlock (..),
    logicalKindSubstList (..),
    shiftRArgAtNNom (..),
    actRArgNom (..),
    shiftRArgAtNRep (..),
    actRArgRep (..),
    shiftCoAtNRefl (..),
    actCoRefl (..),
    shiftTyAtNUnit (..),
    actTyUnit (..),
    shiftEAtNTy (..),
    actETy (..),
    shiftEAtNUnreflect (..),
    shiftCanon (..),
    shiftCanonN (..),
    hitCanonC (..),
    actEUnreflect (..),
    shiftTyAtNReflect (..),
    actTyReflect (..),
    shiftKindAtNType (..),
    actKindType (..),
    shiftKindAtNKTy (..),
    actKindKTy (..),
    subOkLen (..),
    hitSubstList (..),
    lthSubstList (..),
    ltmSubstList (..),
    compSubOk (..),
    compSubLogTerms (..),
) where

import DHCore.Dep.Context
import DHCore.Dep.Logical.NbE (
    LogicalTypeHit (..),
    SubList (..),
    lenEntries (..),
    logicalKindSubst (..),
    logicalKindWk (..),
    lthWk (..),
    shiftEN (..),
    shiftEntryN (..),
    shiftRArgN (..),
 )
import DHCore.Dep.Logical.SubAction
import DHCore.Dep.Logical.Subst
import DHCore.Dep.Logical.SubstTyping (LogicalTermHit (..))
import DHCore.Dep.Logical.Typing
import DHCore.Dep.Meta (kindedCanon, typedCanon)
import DHCore.Dep.Params (shiftUnreflect (..), substUnreflect (..))
import DHCore.Dep.Reflect (shiftReflect (..))
import DHCore.Dep.Retained
import DHCore.Dep.StepLemmas (substReflect (..))
import DHCore.Dep.Subst (Hit (..), SubstAt (..), coSubst (..), kindSubst (..), rcoSubst (..), tySubst (..), under (..))
import DHCore.Dep.Syntax hiding (shiftEN)
import DHCore.Dep.Typing
import DHCore.Dep.Weaken (coWk (..), kindWk (..), rcoWk (..), tyWk (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Build the logical kind data of a replacement under an arbitrary prefix.
buildLthUnderPre ::
    foreach (sig :: Sig) (gt :: List Entry) (k0 :: RArg) (e0 :: Expr) (en :: Entry) (pre :: List Entry) ->
    LogicalTypeHit sig gt e0 en ->
    LogicalTypeHit sig (ctxAppend (substPre k0 e0 pre) gt) (shiftEN (lenEntries pre) e0) (shiftEntryN (lenEntries pre) en)
buildLthUnderPre _ _ _ _ _ [] lth = lth
buildLthUnderPre sig gt k0 e0 en (_ : pre) lth = lthWk sig (ctxAppend (substPre k0 e0 pre) gt) (shiftEN (lenEntries pre) e0) (buildLthUnderPre sig gt k0 e0 en pre lth)

-- | Weaken a derivation by a whole target context at the end of the prefix.
hasTypeWkBlock ::
    forall r.
    foreach (sig :: Sig) (gt :: List Entry) (pre :: List Entry) (e :: Expr) ->
    HasType sig pre e r ->
    HasType sig (ctxAppend (actPreOff (lenEntries gt) Zero SLNil pre) gt) (shiftEAtN (lenEntries gt) (lenEntries pre) e) (shiftTyAtN (lenEntries gt) (lenEntries pre) r)
hasTypeWkBlock _ [] pre e d = case actPreOffNilZero Zero pre of
    Refl -> case ctxAppendNil pre of Refl -> d
hasTypeWkBlock sig (x : gt) pre e d =
    let d1 = hasTypeWkBlock sig gt pre e d
     in case actPreOffNilSucc (lenEntries gt) pre of
            Refl -> case lenActPre (lenEntries gt) Zero SLNil pre of
                Refl -> tyWk sig (lenEntries pre) (ctxAppend (actPreOff (lenEntries gt) Zero SLNil pre) gt) (shiftEAtN (lenEntries gt) (lenEntries pre) e) (insertPre @x (actPreOff (lenEntries gt) Zero SLNil pre) gt) d1

-- | The substitution theorem for a typed list.
hasTypeSubstList ::
    forall r.
    foreach (sig :: Sig) (gt :: List Entry) (g :: List Entry) (sl :: SubList) (pre :: List Entry) (e :: Expr) ->
    SubOk sig gt sl g ->
    HasType sig (ctxAppend pre g) e r ->
    HasType sig (ctxAppend (actPreOff (lenEntries gt) Zero sl pre) gt) (actEAt (lenEntries gt) (lenEntries pre) sl e) (actTyAt (lenEntries gt) (lenEntries pre) sl r)
hasTypeSubstList sig gt [] SLNil pre e SONil d = case ctxAppendNil pre of
    Refl -> hasTypeWkBlock sig gt pre e d
hasTypeSubstList sig gt (en : g) (SLCons k0 e0 rest) pre e (SOCons so hit lth) d =
    case appendSnoc pre en g of
        Refl ->
            let d1 = hasTypeSubstList sig gt g rest (snocEntry pre en) e so d
             in case lenSnoc pre en of
                    Refl -> case actPreSnoc (lenEntries gt) rest pre en of
                        Refl -> case appendSnoc (actPreOff (lenEntries gt) (Succ Zero) rest pre) (actEntryAt (lenEntries gt) Zero rest en) gt of
                            Refl -> case lenActPre (lenEntries gt) (Succ Zero) rest pre of
                                Refl -> case actPreStep (lenEntries gt) k0 e0 rest pre of
                                    Refl -> tySubst sig (lenEntries pre) (ctxAppend (actPreOff (lenEntries gt) (Succ Zero) rest pre) (actEntryAt (lenEntries gt) Zero rest en : gt)) (ctxAppend (substPre k0 e0 (actPreOff (lenEntries gt) (Succ Zero) rest pre)) gt) (shiftRArgN (lenEntries pre) k0) (shiftEN (lenEntries pre) e0) (actEAt (lenEntries gt) (Succ (lenEntries pre)) rest e) (buildSubUnderPre sig gt k0 e0 (actEntryAt (lenEntries gt) Zero rest en) (actPreOff (lenEntries gt) (Succ Zero) rest pre) hit) d1

-- | Weaken a derivation by a whole target context at the end of the prefix.
hasKindWkBlock ::
    forall k.
    foreach (sig :: Sig) (gt :: List Entry) (pre :: List Entry) (t :: Ty) ->
    HasKind sig pre t k ->
    HasKind sig (ctxAppend (actPreOff (lenEntries gt) Zero SLNil pre) gt) (shiftTyAtN (lenEntries gt) (lenEntries pre) t) (shiftKindAtN (lenEntries gt) (lenEntries pre) k)
hasKindWkBlock _ [] pre t d = case actPreOffNilZero Zero pre of
    Refl -> case ctxAppendNil pre of Refl -> d
hasKindWkBlock sig (x : gt) pre t d =
    let d1 = hasKindWkBlock sig gt pre t d
     in case actPreOffNilSucc (lenEntries gt) pre of
            Refl -> case lenActPre (lenEntries gt) Zero SLNil pre of
                Refl -> kindWk sig (lenEntries pre) (ctxAppend (actPreOff (lenEntries gt) Zero SLNil pre) gt) (shiftTyAtN (lenEntries gt) (lenEntries pre) t) (insertPre @x (actPreOff (lenEntries gt) Zero SLNil pre) gt) d1

-- | The substitution theorem for a typed list.
hasKindSubstList ::
    forall k.
    foreach (sig :: Sig) (gt :: List Entry) (g :: List Entry) (sl :: SubList) (pre :: List Entry) (t :: Ty) ->
    SubOk sig gt sl g ->
    HasKind sig (ctxAppend pre g) t k ->
    HasKind sig (ctxAppend (actPreOff (lenEntries gt) Zero sl pre) gt) (actTyAt (lenEntries gt) (lenEntries pre) sl t) (actKindAt (lenEntries gt) (lenEntries pre) sl k)
hasKindSubstList sig gt [] SLNil pre t SONil d = case ctxAppendNil pre of
    Refl -> hasKindWkBlock sig gt pre t d
hasKindSubstList sig gt (en : g) (SLCons k0 e0 rest) pre t (SOCons so hit lth) d =
    case appendSnoc pre en g of
        Refl ->
            let d1 = hasKindSubstList sig gt g rest (snocEntry pre en) t so d
             in case lenSnoc pre en of
                    Refl -> case actPreSnoc (lenEntries gt) rest pre en of
                        Refl -> case appendSnoc (actPreOff (lenEntries gt) (Succ Zero) rest pre) (actEntryAt (lenEntries gt) Zero rest en) gt of
                            Refl -> case lenActPre (lenEntries gt) (Succ Zero) rest pre of
                                Refl -> case actPreStep (lenEntries gt) k0 e0 rest pre of
                                    Refl -> kindSubst sig (lenEntries pre) (ctxAppend (actPreOff (lenEntries gt) (Succ Zero) rest pre) (actEntryAt (lenEntries gt) Zero rest en : gt)) (ctxAppend (substPre k0 e0 (actPreOff (lenEntries gt) (Succ Zero) rest pre)) gt) (shiftRArgN (lenEntries pre) k0) (shiftEN (lenEntries pre) e0) (actTyAt (lenEntries gt) (Succ (lenEntries pre)) rest t) (buildSubUnderPre sig gt k0 e0 (actEntryAt (lenEntries gt) Zero rest en) (actPreOff (lenEntries gt) (Succ Zero) rest pre) hit) d1

-- | Weaken a derivation by a whole target context at the end of the prefix.
coHasWkBlock ::
    forall t1 t2.
    foreach (sig :: Sig) (gt :: List Entry) (pre :: List Entry) (co :: Co) ->
    CoHas sig pre co t1 t2 ->
    CoHas sig (ctxAppend (actPreOff (lenEntries gt) Zero SLNil pre) gt) (shiftCoAtN (lenEntries gt) (lenEntries pre) co) (shiftTyAtN (lenEntries gt) (lenEntries pre) t1) (shiftTyAtN (lenEntries gt) (lenEntries pre) t2)
coHasWkBlock _ [] pre co d = case actPreOffNilZero Zero pre of
    Refl -> case ctxAppendNil pre of Refl -> d
coHasWkBlock sig (x : gt) pre co d =
    let d1 = coHasWkBlock sig gt pre co d
     in case actPreOffNilSucc (lenEntries gt) pre of
            Refl -> case lenActPre (lenEntries gt) Zero SLNil pre of
                Refl -> coWk sig (lenEntries pre) (ctxAppend (actPreOff (lenEntries gt) Zero SLNil pre) gt) (shiftCoAtN (lenEntries gt) (lenEntries pre) co) (insertPre @x (actPreOff (lenEntries gt) Zero SLNil pre) gt) d1

-- | The substitution theorem for a typed list.
coHasSubstList ::
    forall t1 t2.
    foreach (sig :: Sig) (gt :: List Entry) (g :: List Entry) (sl :: SubList) (pre :: List Entry) (co :: Co) ->
    SubOk sig gt sl g ->
    CoHas sig (ctxAppend pre g) co t1 t2 ->
    CoHas sig (ctxAppend (actPreOff (lenEntries gt) Zero sl pre) gt) (actCoAt (lenEntries gt) (lenEntries pre) sl co) (actTyAt (lenEntries gt) (lenEntries pre) sl t1) (actTyAt (lenEntries gt) (lenEntries pre) sl t2)
coHasSubstList sig gt [] SLNil pre co SONil d = case ctxAppendNil pre of
    Refl -> coHasWkBlock sig gt pre co d
coHasSubstList sig gt (en : g) (SLCons k0 e0 rest) pre co (SOCons so hit lth) d =
    case appendSnoc pre en g of
        Refl ->
            let d1 = coHasSubstList sig gt g rest (snocEntry pre en) co so d
             in case lenSnoc pre en of
                    Refl -> case actPreSnoc (lenEntries gt) rest pre en of
                        Refl -> case appendSnoc (actPreOff (lenEntries gt) (Succ Zero) rest pre) (actEntryAt (lenEntries gt) Zero rest en) gt of
                            Refl -> case lenActPre (lenEntries gt) (Succ Zero) rest pre of
                                Refl -> case actPreStep (lenEntries gt) k0 e0 rest pre of
                                    Refl -> coSubst sig (lenEntries pre) (ctxAppend (actPreOff (lenEntries gt) (Succ Zero) rest pre) (actEntryAt (lenEntries gt) Zero rest en : gt)) (ctxAppend (substPre k0 e0 (actPreOff (lenEntries gt) (Succ Zero) rest pre)) gt) (shiftRArgN (lenEntries pre) k0) (shiftEN (lenEntries pre) e0) (actCoAt (lenEntries gt) (Succ (lenEntries pre)) rest co) (buildSubUnderPre sig gt k0 e0 (actEntryAt (lenEntries gt) Zero rest en) (actPreOff (lenEntries gt) (Succ Zero) rest pre) hit) d1

-- | Weaken a derivation by a whole target context at the end of the prefix.
rcoHasWkBlock ::
    forall t1 t2.
    foreach (sig :: Sig) (gt :: List Entry) (pre :: List Entry) (rco :: RCo) ->
    RCoHas sig pre rco t1 t2 ->
    RCoHas sig (ctxAppend (actPreOff (lenEntries gt) Zero SLNil pre) gt) (shiftRCoAtN (lenEntries gt) (lenEntries pre) rco) (shiftTyAtN (lenEntries gt) (lenEntries pre) t1) (shiftTyAtN (lenEntries gt) (lenEntries pre) t2)
rcoHasWkBlock _ [] pre rco d = case actPreOffNilZero Zero pre of
    Refl -> case ctxAppendNil pre of Refl -> d
rcoHasWkBlock sig (x : gt) pre rco d =
    let d1 = rcoHasWkBlock sig gt pre rco d
     in case actPreOffNilSucc (lenEntries gt) pre of
            Refl -> case lenActPre (lenEntries gt) Zero SLNil pre of
                Refl -> rcoWk sig (lenEntries pre) (ctxAppend (actPreOff (lenEntries gt) Zero SLNil pre) gt) (shiftRCoAtN (lenEntries gt) (lenEntries pre) rco) (insertPre @x (actPreOff (lenEntries gt) Zero SLNil pre) gt) d1

-- | The substitution theorem for a typed list.
rcoHasSubstList ::
    forall t1 t2.
    foreach (sig :: Sig) (gt :: List Entry) (g :: List Entry) (sl :: SubList) (pre :: List Entry) (rco :: RCo) ->
    SubOk sig gt sl g ->
    RCoHas sig (ctxAppend pre g) rco t1 t2 ->
    RCoHas sig (ctxAppend (actPreOff (lenEntries gt) Zero sl pre) gt) (actRCoAt (lenEntries gt) (lenEntries pre) sl rco) (actTyAt (lenEntries gt) (lenEntries pre) sl t1) (actTyAt (lenEntries gt) (lenEntries pre) sl t2)
rcoHasSubstList sig gt [] SLNil pre rco SONil d = case ctxAppendNil pre of
    Refl -> rcoHasWkBlock sig gt pre rco d
rcoHasSubstList sig gt (en : g) (SLCons k0 e0 rest) pre rco (SOCons so hit lth) d =
    case appendSnoc pre en g of
        Refl ->
            let d1 = rcoHasSubstList sig gt g rest (snocEntry pre en) rco so d
             in case lenSnoc pre en of
                    Refl -> case actPreSnoc (lenEntries gt) rest pre en of
                        Refl -> case appendSnoc (actPreOff (lenEntries gt) (Succ Zero) rest pre) (actEntryAt (lenEntries gt) Zero rest en) gt of
                            Refl -> case lenActPre (lenEntries gt) (Succ Zero) rest pre of
                                Refl -> case actPreStep (lenEntries gt) k0 e0 rest pre of
                                    Refl -> rcoSubst sig (lenEntries pre) (ctxAppend (actPreOff (lenEntries gt) (Succ Zero) rest pre) (actEntryAt (lenEntries gt) Zero rest en : gt)) (ctxAppend (substPre k0 e0 (actPreOff (lenEntries gt) (Succ Zero) rest pre)) gt) (shiftRArgN (lenEntries pre) k0) (shiftEN (lenEntries pre) e0) (actRCoAt (lenEntries gt) (Succ (lenEntries pre)) rest rco) (buildSubUnderPre sig gt k0 e0 (actEntryAt (lenEntries gt) Zero rest en) (actPreOff (lenEntries gt) (Succ Zero) rest pre) hit) d1

-- | Weaken a derivation by a whole target context at the end of the prefix.
logicalKindWkBlock ::
    forall lvl k.
    foreach (sig :: Sig) (gt :: List Entry) (pre :: List Entry) (t :: Ty) ->
    LogicalKind sig pre lvl t k ->
    LogicalKind sig (ctxAppend (actPreOff (lenEntries gt) Zero SLNil pre) gt) lvl (shiftTyAtN (lenEntries gt) (lenEntries pre) t) (shiftKindAtN (lenEntries gt) (lenEntries pre) k)
logicalKindWkBlock _ [] pre t d = case actPreOffNilZero Zero pre of
    Refl -> case ctxAppendNil pre of Refl -> d
logicalKindWkBlock sig (x : gt) pre t d =
    let d1 = logicalKindWkBlock sig gt pre t d
     in case actPreOffNilSucc (lenEntries gt) pre of
            Refl -> case lenActPre (lenEntries gt) Zero SLNil pre of
                Refl -> logicalKindWk sig (lenEntries pre) (ctxAppend (actPreOff (lenEntries gt) Zero SLNil pre) gt) (shiftTyAtN (lenEntries gt) (lenEntries pre) t) (insertPre @x (actPreOff (lenEntries gt) Zero SLNil pre) gt) d1

-- | The substitution theorem for a typed list.
logicalKindSubstList ::
    forall lvl k.
    foreach (sig :: Sig) (gt :: List Entry) (g :: List Entry) (sl :: SubList) (pre :: List Entry) (t :: Ty) ->
    SubOk sig gt sl g ->
    LogicalKind sig (ctxAppend pre g) lvl t k ->
    LogicalKind sig (ctxAppend (actPreOff (lenEntries gt) Zero sl pre) gt) lvl (actTyAt (lenEntries gt) (lenEntries pre) sl t) (actKindAt (lenEntries gt) (lenEntries pre) sl k)
logicalKindSubstList sig gt [] SLNil pre t SONil d = case ctxAppendNil pre of
    Refl -> logicalKindWkBlock sig gt pre t d
logicalKindSubstList sig gt (en : g) (SLCons k0 e0 rest) pre t (SOCons so hit lth) d =
    case appendSnoc pre en g of
        Refl ->
            let d1 = logicalKindSubstList sig gt g rest (snocEntry pre en) t so d
             in case lenSnoc pre en of
                    Refl -> case actPreSnoc (lenEntries gt) rest pre en of
                        Refl -> case appendSnoc (actPreOff (lenEntries gt) (Succ Zero) rest pre) (actEntryAt (lenEntries gt) Zero rest en) gt of
                            Refl -> case lenActPre (lenEntries gt) (Succ Zero) rest pre of
                                Refl -> case actPreStep (lenEntries gt) k0 e0 rest pre of
                                    Refl -> logicalKindSubst sig (lenEntries pre) (ctxAppend (actPreOff (lenEntries gt) (Succ Zero) rest pre) (actEntryAt (lenEntries gt) Zero rest en : gt)) (ctxAppend (substPre k0 e0 (actPreOff (lenEntries gt) (Succ Zero) rest pre)) gt) (shiftRArgN (lenEntries pre) k0) (shiftEN (lenEntries pre) e0) (actTyAt (lenEntries gt) (Succ (lenEntries pre)) rest t) (buildSubUnderPre sig gt k0 e0 (actEntryAt (lenEntries gt) Zero rest en) (actPreOff (lenEntries gt) (Succ Zero) rest pre) hit) (buildLthUnderPre sig gt k0 e0 (actEntryAt (lenEntries gt) Zero rest en) (actPreOff (lenEntries gt) (Succ Zero) rest pre) lth) d1

-- | @shiftRArgAtN@ on a nominal argument.
shiftRArgAtNNom :: foreach (n :: Nat) (c :: Nat) (co :: Co) -> shiftRArgAtN n c (RANom co) :~: RANom (shiftCoAtN n c co)
shiftRArgAtNNom Zero _ _ = Refl
shiftRArgAtNNom (Succ n) c co = case shiftRArgAtNNom n c co of Refl -> Refl

-- | The list action on a nominal argument.
actRArgNom :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (co :: Co) -> actRArgAt n c sl (RANom co) :~: RANom (actCoAt n c sl co)
actRArgNom n c SLNil co = shiftRArgAtNNom n c co
actRArgNom n c (SLCons _ _ rest) co = case actRArgNom n (Succ c) rest co of Refl -> Refl

-- | @shiftRArgAtN@ on a representational argument.
shiftRArgAtNRep :: foreach (n :: Nat) (c :: Nat) (r :: RCo) -> shiftRArgAtN n c (RARep r) :~: RARep (shiftRCoAtN n c r)
shiftRArgAtNRep Zero _ _ = Refl
shiftRArgAtNRep (Succ n) c r = case shiftRArgAtNRep n c r of Refl -> Refl

-- | The list action on a representational argument.
actRArgRep :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (r :: RCo) -> actRArgAt n c sl (RARep r) :~: RARep (actRCoAt n c sl r)
actRArgRep n c SLNil r = shiftRArgAtNRep n c r
actRArgRep n c (SLCons _ _ rest) r = case actRArgRep n (Succ c) rest r of Refl -> Refl

-- | @shiftCoAtN@ on a reflexivity coercion.
shiftCoAtNRefl :: foreach (n :: Nat) (c :: Nat) (t :: Ty) -> shiftCoAtN n c (CoRefl t) :~: CoRefl (shiftTyAtN n c t)
shiftCoAtNRefl Zero _ _ = Refl
shiftCoAtNRefl (Succ n) c t = case shiftCoAtNRefl n c t of Refl -> Refl

-- | The list action on a reflexivity coercion.
actCoRefl :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (t :: Ty) -> actCoAt n c sl (CoRefl t) :~: CoRefl (actTyAt n c sl t)
actCoRefl n c SLNil t = shiftCoAtNRefl n c t
actCoRefl n c (SLCons _ _ rest) t = case actCoRefl n (Succ c) rest t of Refl -> Refl

-- | @shiftTyAtN@ fixes the closed type 'unitBody'.
shiftTyAtNUnit :: foreach (n :: Nat) (c :: Nat) -> shiftTyAtN n c unitBody :~: unitBody
shiftTyAtNUnit Zero _ = Refl
shiftTyAtNUnit (Succ n) c = case shiftTyAtNUnit n c of Refl -> Refl

-- | The list action fixes the closed type 'unitBody'.
actTyUnit :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) -> actTyAt n c sl unitBody :~: unitBody
actTyUnit n c SLNil = shiftTyAtNUnit n c
actTyUnit n c (SLCons _ _ rest) = case actTyUnit n (Succ c) rest of Refl -> Refl

-- | @shiftEAtN@ on 'ETy'.
shiftEAtNTy :: foreach (n :: Nat) (c :: Nat) (t :: Ty) -> shiftEAtN n c (ETy t) :~: ETy (shiftTyAtN n c t)
shiftEAtNTy Zero _ _ = Refl
shiftEAtNTy (Succ n) c t = case shiftEAtNTy n c t of Refl -> Refl

-- | The list action on 'ETy'.
actETy :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (t :: Ty) -> actEAt n c sl (ETy t) :~: ETy (actTyAt n c sl t)
actETy n c SLNil t = shiftEAtNTy n c t
actETy n c (SLCons _ _ rest) t = case actETy n (Succ c) rest t of Refl -> Refl

-- | @shiftEAtN@ commutes with 'unreflect'.
shiftEAtNUnreflect :: foreach (n :: Nat) (c :: Nat) (t :: Ty) -> shiftEAtN n c (unreflect t) :~: unreflect (shiftTyAtN n c t)
shiftEAtNUnreflect Zero _ _ = Refl
shiftEAtNUnreflect (Succ n) c t = case shiftEAtNUnreflect n c t of Refl -> shiftUnreflect c (shiftTyAtN n c t)

-- | A shifted canonical expression is canonical.
shiftCanon :: foreach (c :: Nat) (e :: Expr) -> unreflect (reflect e) :~: e -> unreflect (reflect (shiftE c e)) :~: shiftE c e
shiftCanon c e ur = case shiftReflect c e of
    Refl -> case shiftUnreflect c (reflect e) of
        Refl -> case ur of Refl -> Refl

-- | 'shiftCanon' for @n@ shifts at cutoff 'Zero'.
shiftCanonN :: foreach (c :: Nat) (e :: Expr) -> unreflect (reflect e) :~: e -> unreflect (reflect (shiftEN c e)) :~: shiftEN c e
shiftCanonN Zero _ ur = ur
shiftCanonN (Succ c) e ur = shiftCanon Zero (shiftEN c e) (shiftCanonN c e ur)

-- | The replacement of a 'Hit' is canonical.
hitCanonC :: foreach (sig :: Sig) -> Hit sig g k0 e0 en -> unreflect (reflect e0) :~: e0
hitCanonC _ (HitType (Is t) k) = case kindedCanon t k of Refl -> Refl
hitCanonC sig (HitTerm (Is e) d) = typedCanon sig e d
hitCanonC sig (HitRet (Is e) d) = typedCanon sig e d
hitCanonC _ (HitRep _ _) = Refl
hitCanonC _ (HitCoer _ _) = Refl
hitCanonC _ (HitSizeOrd _ _) = Refl
hitCanonC _ (HitSizeSub _ _) = Refl
hitCanonC _ (HitTypeR (Is t) k _) = case kindedCanon t k of Refl -> Refl

-- | The list action commutes with 'unreflect'.
actEUnreflect :: foreach (sig :: Sig) (n :: Nat) (c :: Nat) (sl :: SubList) (g :: List Entry) (gt :: List Entry) (t :: Ty) -> SubOk sig gt sl g -> actEAt n c sl (unreflect t) :~: unreflect (actTyAt n c sl t)
actEUnreflect _ n c SLNil [] _ t SONil = shiftEAtNUnreflect n c t
actEUnreflect sig n c (SLCons k0 e0 rest) (_ : g) gt t (SOCons so hit _) =
    case actEUnreflect sig n (Succ c) rest g gt t so of
        Refl -> substUnreflect c (shiftRArgN c k0) (shiftEN c e0) (actTyAt n (Succ c) rest t) (shiftCanonN c e0 (hitCanonC sig hit))

-- | @shiftTyAtN@ commutes with 'reflect'.
shiftTyAtNReflect :: foreach (n :: Nat) (c :: Nat) (e :: Expr) -> shiftTyAtN n c (reflect e) :~: reflect (shiftEAtN n c e)
shiftTyAtNReflect Zero _ _ = Refl
shiftTyAtNReflect (Succ n) c e = case shiftTyAtNReflect n c e of Refl -> shiftReflect c (shiftEAtN n c e)

-- | The list action commutes with 'reflect'.
actTyReflect :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (e :: Expr) -> actTyAt n c sl (reflect e) :~: reflect (actEAt n c sl e)
actTyReflect n c SLNil e = shiftTyAtNReflect n c e
actTyReflect n c (SLCons k0 e0 rest) e = case actTyReflect n (Succ c) rest e of
    Refl -> substReflect c (shiftRArgN c k0) (shiftEN c e0) (actEAt n (Succ c) rest e)

-- | The shifts fix 'KType'.
shiftKindAtNType :: foreach (n :: Nat) (c :: Nat) -> shiftKindAtN n c KType :~: KType
shiftKindAtNType Zero _ = Refl
shiftKindAtNType (Succ n) c = case shiftKindAtNType n c of Refl -> Refl

-- | The list action fixes 'KType'.
actKindType :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) -> actKindAt n c sl KType :~: KType
actKindType n c SLNil = shiftKindAtNType n c
actKindType n c (SLCons _ _ rest) = case actKindType n (Succ c) rest of Refl -> Refl

-- | @shiftKindAtN@ on 'KTy'.
shiftKindAtNKTy :: forall a. foreach (n :: Nat) (c :: Nat) -> shiftKindAtN n c (KTy a) :~: KTy (shiftTyAtN n c a)
shiftKindAtNKTy Zero _ = Refl
shiftKindAtNKTy (Succ n) c = case shiftKindAtNKTy @a n c of Refl -> Refl

-- | The list action on 'KTy'.
actKindKTy :: forall a. foreach (n :: Nat) (c :: Nat) (sl :: SubList) -> actKindAt n c sl (KTy a) :~: KTy (actTyAt n c sl a)
actKindKTy n c SLNil = shiftKindAtNKTy @a n c
actKindKTy n c (SLCons _ _ rest) = case actKindKTy @a n (Succ c) rest of Refl -> Refl

-- | The length of the list of a 'SubOk' is the length of its source context.
subOkLen :: SubOk sig gt sl g -> lenSL sl :~: lenEntries g
subOkLen SONil = Refl
subOkLen (SOCons so _ _) = case subOkLen so of Refl -> Refl

-- | Act on the kernel replacement of a 'Hit' with a typed list.
hitSubstList ::
    foreach (sig :: Sig) (g2 :: List Entry) (g3 :: List Entry) (sl2 :: SubList) (k0 :: RArg) (e0 :: Expr) (en :: Entry) ->
    SubOk sig g3 sl2 g2 ->
    Hit sig g2 k0 e0 en ->
    LogicalTypeHit sig g2 e0 en ->
    Hit sig g3 (actRArgAt (lenEntries g3) Zero sl2 k0) (actEAt (lenEntries g3) Zero sl2 e0) (actEntryAt (lenEntries g3) Zero sl2 en)
hitSubstList sig g2 g3 sl2 _ _ _ so (HitType (Is t) kd) _ =
    case actRArgNom (lenEntries g3) Zero sl2 (CoRefl unitBody) of
        Refl -> case actCoRefl (lenEntries g3) Zero sl2 unitBody of
            Refl -> case actTyUnit (lenEntries g3) Zero sl2 of
                Refl -> case actEUnreflect sig (lenEntries g3) Zero sl2 g2 g3 t so of
                    Refl -> HitType (Is (actTyAt (lenEntries g3) Zero sl2 t)) (hasKindSubstList sig g3 g2 sl2 [] t so kd)
hitSubstList sig g2 g3 sl2 _ _ _ so (HitTerm (Is e) d) _ =
    case actRArgNom (lenEntries g3) Zero sl2 (CoRefl unitBody) of
        Refl -> case actCoRefl (lenEntries g3) Zero sl2 unitBody of
            Refl -> case actTyUnit (lenEntries g3) Zero sl2 of
                Refl -> HitTerm (Is (actEAt (lenEntries g3) Zero sl2 e)) (hasTypeSubstList sig g3 g2 sl2 [] e so d)
hitSubstList sig g2 g3 sl2 _ _ _ so (HitRet (Is e) d) _ =
    case actRArgNom (lenEntries g3) Zero sl2 (CoRefl unitBody) of
        Refl -> case actCoRefl (lenEntries g3) Zero sl2 unitBody of
            Refl -> case actTyUnit (lenEntries g3) Zero sl2 of
                Refl -> HitRet (Is (actEAt (lenEntries g3) Zero sl2 e)) (hasTypeSubstList sig g3 g2 sl2 [] e so d)
hitSubstList sig g2 g3 sl2 _ _ _ so (HitRep (Is k) d) _ =
    case actRArgRep (lenEntries g3) Zero sl2 k of
        Refl -> case actETy (lenEntries g3) Zero sl2 unitBody of
            Refl -> case actTyUnit (lenEntries g3) Zero sl2 of
                Refl -> HitRep (Is (actRCoAt (lenEntries g3) Zero sl2 k)) (rcoHasSubstList sig g3 g2 sl2 [] k so d)
hitSubstList sig g2 g3 sl2 _ _ _ so (HitCoer (Is k) d) _ =
    case actRArgNom (lenEntries g3) Zero sl2 k of
        Refl -> case actETy (lenEntries g3) Zero sl2 unitBody of
            Refl -> case actTyUnit (lenEntries g3) Zero sl2 of
                Refl -> HitCoer (Is (actCoAt (lenEntries g3) Zero sl2 k)) (coHasSubstList sig g3 g2 sl2 [] k so d)
hitSubstList _ _ _ _ _ _ _ _ (HitSizeOrd _ _) lth = case lth of {}
hitSubstList _ _ _ _ _ _ _ _ (HitSizeSub _ _) lth = case lth of {}
hitSubstList sig g2 g3 sl2 _ _ _ so (HitTypeR @_ @_ @_ @a (Is t) kd d) _ =
    case actRArgNom (lenEntries g3) Zero sl2 (CoRefl unitBody) of
        Refl -> case actCoRefl (lenEntries g3) Zero sl2 unitBody of
            Refl -> case actTyUnit (lenEntries g3) Zero sl2 of
                Refl -> case actEUnreflect sig (lenEntries g3) Zero sl2 g2 g3 t so of
                    Refl -> case actKindKTy @a (lenEntries g3) Zero sl2 of
                        Refl -> HitTypeR (Is (actTyAt (lenEntries g3) Zero sl2 t)) (hasKindSubstList sig g3 g2 sl2 [] t so kd) (hasTypeSubstList sig g3 g2 sl2 [] (unreflect t) so d)

-- | Act on the logical kind data of a replacement with a typed list.
lthSubstList ::
    foreach (sig :: Sig) (g2 :: List Entry) (g3 :: List Entry) (sl2 :: SubList) (e0 :: Expr) (en :: Entry) ->
    SubOk sig g3 sl2 g2 ->
    LogicalTypeHit sig g2 e0 en ->
    LogicalTypeHit sig g3 (actEAt (lenEntries g3) Zero sl2 e0) (actEntryAt (lenEntries g3) Zero sl2 en)
lthSubstList sig g2 g3 sl2 e0 _ so (LTHType (Is t) eq kt) =
    case actKindType (lenEntries g3) Zero sl2 of
        Refl -> case eq of
            Refl -> case actTyReflect (lenEntries g3) Zero sl2 e0 of
                Refl -> LTHType (Is (actTyAt (lenEntries g3) Zero sl2 (reflect e0))) Refl (logicalKindSubstList sig g3 g2 sl2 [] (reflect e0) so kt)
lthSubstList _ _ g3 sl2 _ _ _ (LTHIdx @_ @_ @_ @a) = case actKindKTy @a (lenEntries g3) Zero sl2 of Refl -> LTHIdx
lthSubstList _ _ _ _ _ _ _ LTHTerm = LTHTerm
lthSubstList _ _ _ _ _ _ _ LTHRet = LTHRet
lthSubstList _ _ _ _ _ _ _ LTHTypeR = LTHTypeR
lthSubstList _ _ _ _ _ _ _ LTHCoer = LTHCoer
lthSubstList _ _ _ _ _ _ _ LTHCoerR = LTHCoerR

-- | Act on the logical term data of a replacement with a typed list.
ltmSubstList ::
    foreach (sig :: Sig) (g2 :: List Entry) (g3 :: List Entry) (sl2 :: SubList) (e0 :: Expr) (en :: Entry) ->
    SubOk sig g3 sl2 g2 ->
    SubLogTerms sig g3 sl2 g2 ->
    LogicalTermHit sig g2 e0 en ->
    LogicalTermHit sig g3 (actEAt (lenEntries g3) Zero sl2 e0) (actEntryAt (lenEntries g3) Zero sl2 en)
ltmSubstList sig g2 g3 sl2 e0 _ so slt (LTMTerm d) = LTMTerm (logicalHasTypeSubstList sig g3 g2 sl2 [] L0 e0 so slt d)
ltmSubstList sig g2 g3 sl2 e0 _ so slt (LTMRet d) = LTMRet (logicalHasTypeSubstList sig g3 g2 sl2 [] L0 e0 so slt d)
ltmSubstList sig g2 g3 sl2 e0 _ so slt (LTMTypeR d) = LTMTypeR (logicalHasTypeSubstList sig g3 g2 sl2 [] L0 e0 so slt d)
ltmSubstList _ _ _ _ _ _ _ _ LTMType = LTMType
ltmSubstList _ _ _ _ _ _ _ _ LTMCoer = LTMCoer
ltmSubstList _ _ _ _ _ _ _ _ LTMCoerR = LTMCoerR

-- | Composition of typed lists: the kernel and kind-level half. See Note [Composing typed lists].
compSubOk ::
    foreach (sig :: Sig) (g1 :: List Entry) (g2 :: List Entry) (g3 :: List Entry) (sl1 :: SubList) (sl2 :: SubList) ->
    SubOk sig g2 sl1 g1 ->
    SubOk sig g3 sl2 g2 ->
    SubOk sig g3 (compSL (lenEntries g3) sl1 sl2) g1
compSubOk _ [] _ _ SLNil _ SONil _ = SONil
compSubOk sig (en : g1) g2 g3 (SLCons k0 e0 rest) sl2 (SOCons so1 hit lth) so2 =
    case subOkLen so2 of
        Refl -> case actEntryComp Zero (lenEntries g3) rest sl2 en of
            Refl ->
                SOCons
                    (compSubOk sig g1 g2 g3 rest sl2 so1 so2)
                    (hitSubstList sig g2 g3 sl2 k0 e0 (actEntryAt (lenEntries g2) Zero rest en) so2 hit lth)
                    (lthSubstList sig g2 g3 sl2 e0 (actEntryAt (lenEntries g2) Zero rest en) so2 lth)

-- | Composition of typed lists: the logical term half.
compSubLogTerms ::
    foreach (sig :: Sig) (g1 :: List Entry) (g2 :: List Entry) (g3 :: List Entry) (sl1 :: SubList) (sl2 :: SubList) ->
    SubOk sig g2 sl1 g1 ->
    SubLogTerms sig g2 sl1 g1 ->
    SubOk sig g3 sl2 g2 ->
    SubLogTerms sig g3 sl2 g2 ->
    SubLogTerms sig g3 (compSL (lenEntries g3) sl1 sl2) g1
compSubLogTerms _ [] _ _ SLNil _ SONil SLTNil _ _ = SLTNil
compSubLogTerms sig (en : g1) g2 g3 (SLCons _ e0 rest) sl2 (SOCons so1 _ _) (SLTCons slt1 ltm) so2 slt2 =
    case subOkLen so2 of
        Refl -> case actEntryComp Zero (lenEntries g3) rest sl2 en of
            Refl ->
                SLTCons
                    (compSubLogTerms sig g1 g2 g3 rest sl2 so1 slt1 so2 slt2)
                    (ltmSubstList sig g2 g3 sl2 e0 (actEntryAt (lenEntries g2) Zero rest en) so2 slt2 ltm)
