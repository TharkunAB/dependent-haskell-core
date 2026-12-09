{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Neutral terms and weak head normal forms in an open context
(Slice 13b-3a).

See Note [Neutral terms].
-}
module DHCore.Dep.Logical.Neutral (
    -- * Neutral terms
    Ne (..),
    FieldsStuck (..),
    Whnf (..),

    -- * A neutral term does not step
    readyNotStuck (..),
    lamNotNe (..),
    neStuck (..),
    fieldsStuckNoStep (..),
    litNoReduction (..),

    -- * Weakening
    notCastShift (..),
    neWk (..),
    fieldsStuckWk (..),
    neWkChain (..),
    neWkOk (..),
) where

import DHCore.Dep.Context (Insert, lookupWk)
import DHCore.Dep.Logical.Wk (Wk, WkChain (..), WkOk, wkEAt (..), wkOkChain (..))
import DHCore.Dep.Sig (Sig)
import DHCore.Dep.StrictFields
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import GHC.List (List)

{- Note [Neutral terms]
~~~~~~~~~~~~~~~~~~~~~~~
A neutral term is a term that does not step because its head is a
variable. 'Ne' follows the congruence rules of 'Step' that stop at a
neutral subterm: 'SAppL', 'STAppL', 'SCoAppL', 'SCoAppLR', 'SCaseScrut',
'SCaseRScrut', 'SCaseMatchScrut', 'SCaseLitScrut', 'SCastCong',
'SCastRCong' and 'SConField'.

  * 'NeVar' needs a 'LookupEntry' witness. Thus @Ne sig [] e@ is empty.
  * 'NeCast' and 'NeCastR' need a neutral term that is not a cast
    ('isCast'). Two stacked casts fuse ('SCastTrans', 'SCastNomR',
    'SCastRNom' and 'SCastRTrans'), so they are not neutral.
  * 'NeConField' is a constructor whose first primitive field that is not
    a literal is neutral ('FieldsStuck'). 'LWCTermPrim' allows a variable
    of a primitive type. A constructor with this variable in a 'TagPrim'
    slot does not step, because 'SConField' needs a step of the field. It
    is not a value, because 'VCon' needs 'FieldsReady' with 'ELit'.

'neStuck' proves that a neutral term does not step. It validates the
grammar. Each rule that pushes a cast ('SPush', 'SPushRCon', 'SPushRApp'
and the others) needs a lambda, a value or a constructor with
'FieldsReady' below the cast. A neutral term is none of these
('lamNotNe', 'readyNotStuck').

'Whnf' is the target of reification in Slice 13b-3: the term reduces to a
value or to a neutral term. See Note [Slice 13b-3 design] in
"DHCore.Dep.Logical.KripkeProbe".
-}

-- | A neutral term in the context @g@. See Note [Neutral terms].
type Ne :: Sig -> List Entry -> Expr -> Type
data Ne sig g e where
    NeVar :: LookupEntry g x en -> Ne sig g (EVar x)
    NeApp :: Ne sig g n -> Ne sig g (EApp n u)
    NeTApp :: Ne sig g n -> Ne sig g (ETApp n t)
    NeCoApp :: Ne sig g n -> Ne sig g (ECoApp n co)
    NeCoAppR :: Ne sig g n -> Ne sig g (ECoAppR n co)
    NeCase :: Ne sig g n -> Ne sig g (ECase q n r alts)
    NeCaseR :: Ne sig g n -> Ne sig g (ECaseR q i n co r alts)
    NeCaseMatch :: Ne sig g n -> Ne sig g (ECaseMatch n r m u)
    NeCaseLit :: Ne sig g n -> Ne sig g (ECaseLit n r ks arms def)
    NeCast :: isCast n :~: False -> Ne sig g n -> Ne sig g (ECast n co)
    NeCastR :: isCast n :~: False -> Ne sig g n -> Ne sig g (ECastR n rco)
    NeConField :: FieldsStuck sig g ord es -> Ne sig g (ECon d j ts ord xs kos es)

{- | The first primitive field that is not a literal is neutral. The
fields before it are lazy, erased or literals, as in 'FieldStep'.
-}
type FieldsStuck :: Sig -> List Entry -> List SlotTag -> List Expr -> Type
data FieldsStuck sig g ord es where
    StuckHere :: Ne sig g x -> FieldsStuck sig g (TagPrim : ord) (x : xs)
    StuckPastPrim :: FieldsStuck sig g ord xs -> FieldsStuck sig g (TagPrim : ord) (ELit l : xs)
    StuckPastLazy :: LazySlot t -> FieldsStuck sig g ord xs -> FieldsStuck sig g (t : ord) (e : xs)
    StuckPastErased :: ErasedSlot t -> FieldsStuck sig g ord xs -> FieldsStuck sig g (t : ord) xs

-- | The term reduces to a value or to a neutral term in the context @g@.
type Whnf :: Sig -> List Entry -> Expr -> Type
data Whnf sig g e where
    WhnfVal :: foreach (v :: Expr) -> StepsTo sig g e v -> Value sig g v -> Whnf sig g e
    WhnfNe :: foreach (n :: Expr) -> StepsTo sig g e n -> Ne sig g n -> Whnf sig g e

-- | Ready fields are not stuck.
readyNotStuck :: FieldsReady ELit ord es -> FieldsStuck sig g ord es -> Void
readyNotStuck ReadyEnd st = case st of {}
readyNotStuck (ReadyErased _ r) (StuckPastErased _ st) = readyNotStuck r st
readyNotStuck (ReadyErased e _) (StuckPastLazy l _) = disjointFields e l
readyNotStuck (ReadyErased e _) (StuckHere _) = case e of {}
readyNotStuck (ReadyErased e _) (StuckPastPrim _) = case e of {}
readyNotStuck (ReadyLazy _ r) (StuckPastLazy _ st) = readyNotStuck r st
readyNotStuck (ReadyLazy l _) (StuckPastErased e _) = disjointFields e l
readyNotStuck (ReadyLazy l _) (StuckHere _) = case l of {}
readyNotStuck (ReadyLazy l _) (StuckPastPrim _) = case l of {}
readyNotStuck (ReadyPrim _) (StuckHere ne) = case ne of {}
readyNotStuck (ReadyPrim r) (StuckPastPrim st) = readyNotStuck r st
readyNotStuck (ReadyPrim _) (StuckPastLazy l _) = case l of {}
readyNotStuck (ReadyPrim _) (StuckPastErased e _) = case e of {}

-- | A lambda value is not neutral.
lamNotNe :: LamValue v -> Ne sig g v -> Void
lamNotNe LVLam ne = case ne of {}
lamNotNe LVLamR ne = case ne of {}
lamNotNe LVTLam ne = case ne of {}
lamNotNe LVCoLam ne = case ne of {}
lamNotNe LVCoLamR ne = case ne of {}
lamNotNe LVSizeOrdLam ne = case ne of {}
lamNotNe LVSizeSubLam ne = case ne of {}

-- | A neutral term does not step. See Note [Neutral terms].
neStuck :: Ne sig g n -> Step sig g n n' -> Void
neStuck (NeVar _) s = case s of {}
neStuck (NeApp ne) (SAppL s) = neStuck ne s
neStuck (NeApp ne) SBeta = case ne of {}
neStuck (NeApp ne) SBetaR = case ne of {}
neStuck (NeApp ne) (SSubMultAppOne _) = case ne of {}
neStuck (NeApp ne) (SSubMultAppArr _) = case ne of {}
neStuck (NeApp ne) (SSubMultAppPi _) = case ne of {}
neStuck (NeApp ne) (SCoerceSizeAppFun _) = case ne of {}
neStuck (NeApp ne) SPushRApp = case ne of NeCastR _ ne' -> case ne' of {}
neStuck (NeApp ne) SPushRAppR = case ne of NeCastR _ ne' -> case ne' of {}
neStuck (NeApp ne) (SPushRAppSM _ _) = case ne of NeCastR _ ne' -> case ne' of {}
neStuck (NeApp ne) (SPushRAppCS _) = case ne of NeCastR _ ne' -> case ne' of {}
neStuck (NeTApp ne) (STAppL s) = neStuck ne s
neStuck (NeTApp ne) STBeta = case ne of {}
neStuck (NeTApp ne) (SSubMultTApp _) = case ne of {}
neStuck (NeTApp ne) (SPushRTApp _) = case ne of NeCastR _ ne' -> case ne' of {}
neStuck (NeTApp ne) (SPushRTAppK _) = case ne of NeCastR _ ne' -> case ne' of {}
neStuck (NeTApp ne) (SPushRTAppArr _ _) = case ne of NeCastR _ ne' -> case ne' of {}
neStuck (NeTApp ne) (SPushRTAppSM _ _) = case ne of NeCastR _ ne' -> case ne' of {}
neStuck (NeTApp ne) (SPushRTAppKSM _ _) = case ne of NeCastR _ ne' -> case ne' of {}
neStuck (NeTApp ne) (SPushRTAppArrSM _ _ _) = case ne of NeCastR _ ne' -> case ne' of {}
neStuck (NeCoApp ne) (SCoAppL s) = neStuck ne s
neStuck (NeCoApp ne) SCoBeta = case ne of {}
neStuck (NeCoApp ne) SPushRCoApp = case ne of NeCastR _ ne' -> case ne' of {}
neStuck (NeCoAppR ne) (SCoAppLR s) = neStuck ne s
neStuck (NeCoAppR ne) SCoBetaR = case ne of {}
neStuck (NeCoAppR ne) SPushRCoAppR = case ne of NeCastR _ ne' -> case ne' of {}
neStuck (NeCase ne) (SCaseScrut s) = neStuck ne s
neStuck (NeCase ne) (SCase ready _) = case ne of NeConField st -> readyNotStuck ready st
neStuck (NeCaseR ne) (SCaseRScrut s) = neStuck ne s
neStuck (NeCaseR ne) (SCaseR ready _) = case ne of NeConField st -> readyNotStuck ready st
neStuck (NeCaseMatch ne) (SCaseMatchScrut s) = neStuck ne s
neStuck (NeCaseMatch ne) SCaseMatchM = case ne of {}
neStuck (NeCaseMatch ne) SCaseMatchU = case ne of {}
neStuck (NeCaseMatch ne) SCaseMatchCastM = case ne of NeCastR _ ne' -> case ne' of {}
neStuck (NeCaseMatch ne) SCaseMatchCastU = case ne of NeCastR _ ne' -> case ne' of {}
neStuck (NeCaseLit ne) (SCaseLitScrut s) = neStuck ne s
neStuck (NeCaseLit ne) SLitCase = case ne of {}
neStuck (NeCaseLit ne) (SLitCaseCast _) = case ne of NeCastR _ ne' -> case ne' of {}
neStuck (NeCast _ ne) (SCastCong _ s) = neStuck ne s
neStuck (NeCast _ ne) (SCastLam lv) = lamNotNe lv ne
neStuck (NeCast _ ne) SCastMatch = case ne of {}
neStuck (NeCast _ ne) SCastMultOne = case ne of {}
neStuck (NeCast _ ne) SCastMultMany = case ne of {}
neStuck (NeCast _ ne) SCastMultMul = case ne of {}
neStuck (NeCast _ ne) SCastSize0 = case ne of {}
neStuck (NeCast _ ne) SCastSizeUp = case ne of {}
neStuck (NeCast _ ne) SCastSizeMax = case ne of {}
neStuck (NeCast _ ne) SCastSizeFin = case ne of {}
neStuck (NeCast _ ne) SCastSizeInfty = case ne of {}
neStuck (NeCast _ ne) SCastLit = case ne of {}
neStuck (NeCast _ ne) (SCastPack _) = case ne of {}
neStuck (NeCast _ ne) (SCastSubMult _ _) = case ne of {}
neStuck (NeCast _ ne) SCastDelay = case ne of {}
neStuck (NeCast _ ne) (SCastCoerceSize _ _) = case ne of {}
neStuck (NeCast _ ne) (SCastCon ready _ _) = case ne of NeConField st -> readyNotStuck ready st
neStuck (NeCast _ ne) (SPush _ _ ready _ _) = case ne of NeConField st -> readyNotStuck ready st
neStuck (NeCast eq _) SCastTrans = case eq of {}
neStuck (NeCast eq _) SCastNomR = case eq of {}
neStuck (NeCastR _ ne) (SCastRCong _ s) = neStuck ne s
neStuck (NeCastR eq _) SCastRNom = case eq of {}
neStuck (NeCastR eq _) SCastRTrans = case eq of {}
neStuck (NeCastR _ ne) (SPushRCon ready _ _) = case ne of NeConField st -> readyNotStuck ready st
neStuck (NeConField st) (SConField s) = fieldsStuckNoStep st s

-- | A stuck field list takes no field step.
fieldsStuckNoStep :: FieldsStuck sig g ord es -> FieldStep ELit (PrimFieldReduction sig g) ord es fs -> Void
fieldsStuckNoStep (StuckHere ne) (FieldHere (FieldReduces s)) = neStuck ne s
fieldsStuckNoStep (StuckHere ne) (FieldHere (FieldDropsCast _)) = case ne of NeCastR _ ne' -> case ne' of {}
fieldsStuckNoStep (StuckHere ne) (FieldPastPrim _) = case ne of {}
fieldsStuckNoStep (StuckHere _) (FieldPastLazy l _) = case l of {}
fieldsStuckNoStep (StuckHere _) (FieldPastErased e _) = case e of {}
fieldsStuckNoStep (StuckPastPrim _) (FieldHere red) = litNoReduction red
fieldsStuckNoStep (StuckPastPrim st) (FieldPastPrim s) = fieldsStuckNoStep st s
fieldsStuckNoStep (StuckPastPrim _) (FieldPastLazy l _) = case l of {}
fieldsStuckNoStep (StuckPastPrim _) (FieldPastErased e _) = case e of {}
fieldsStuckNoStep (StuckPastLazy l _) (FieldHere _) = case l of {}
fieldsStuckNoStep (StuckPastLazy l _) (FieldPastPrim _) = case l of {}
fieldsStuckNoStep (StuckPastLazy _ st) (FieldPastLazy _ s) = fieldsStuckNoStep st s
fieldsStuckNoStep (StuckPastLazy l _) (FieldPastErased e _) = disjointFields e l
fieldsStuckNoStep (StuckPastErased e _) (FieldHere _) = case e of {}
fieldsStuckNoStep (StuckPastErased e _) (FieldPastPrim _) = case e of {}
fieldsStuckNoStep (StuckPastErased e _) (FieldPastLazy l _) = disjointFields e l
fieldsStuckNoStep (StuckPastErased _ st) (FieldPastErased _ s) = fieldsStuckNoStep st s

-- | A literal takes no field step.
litNoReduction :: PrimFieldReduction sig g (ELit l) e -> Void
litNoReduction (FieldReduces s) = case s of {}

-- | A shift keeps a neutral term that is not a cast out of the cast forms.
notCastShift :: forall c sig g n. Ne sig g n -> isCast n :~: False -> isCast (shiftE c n) :~: False
notCastShift (NeVar _) _ = Refl
notCastShift (NeApp _) _ = Refl
notCastShift (NeTApp _) _ = Refl
notCastShift (NeCoApp _) _ = Refl
notCastShift (NeCoAppR _) _ = Refl
notCastShift (NeCase _) _ = Refl
notCastShift (NeCaseR _) _ = Refl
notCastShift (NeCaseMatch _) _ = Refl
notCastShift (NeCaseLit _) _ = Refl
notCastShift (NeCast _ _) eq = case eq of {}
notCastShift (NeCastR _ _) eq = case eq of {}
notCastShift (NeConField _) _ = Refl

-- | Weakening of a neutral term across one insert.
neWk :: forall c en g' sig n. foreach (g :: List Entry) -> Insert c en g g' -> Ne sig g n -> Ne sig g' (shiftE c n)
neWk g ins (NeVar l) = NeVar (lookupWk g ins l)
neWk g ins (NeApp ne) = NeApp (neWk g ins ne)
neWk g ins (NeTApp ne) = NeTApp (neWk g ins ne)
neWk g ins (NeCoApp ne) = NeCoApp (neWk g ins ne)
neWk g ins (NeCoAppR ne) = NeCoAppR (neWk g ins ne)
neWk g ins (NeCase ne) = NeCase (neWk g ins ne)
neWk g ins (NeCaseR ne) = NeCaseR (neWk g ins ne)
neWk g ins (NeCaseMatch ne) = NeCaseMatch (neWk g ins ne)
neWk g ins (NeCaseLit ne) = NeCaseLit (neWk g ins ne)
neWk g ins (NeCast eq ne) = NeCast (notCastShift @c ne eq) (neWk g ins ne)
neWk g ins (NeCastR eq ne) = NeCastR (notCastShift @c ne eq) (neWk g ins ne)
neWk g ins (NeConField st) = NeConField (fieldsStuckWk g ins st)

-- | Weakening of a stuck field list across one insert.
fieldsStuckWk ::
    forall c en g' sig ord es.
    foreach (g :: List Entry) ->
    Insert c en g g' ->
    FieldsStuck sig g ord es ->
    FieldsStuck sig g' ord (shiftEs c es)
fieldsStuckWk g ins (StuckHere ne) = StuckHere (neWk g ins ne)
fieldsStuckWk g ins (StuckPastPrim st) = StuckPastPrim (fieldsStuckWk g ins st)
fieldsStuckWk g ins (StuckPastLazy l st) = StuckPastLazy l (fieldsStuckWk g ins st)
fieldsStuckWk g ins (StuckPastErased e st) = StuckPastErased e (fieldsStuckWk g ins st)

-- | 'neWk' along a 'WkChain'. It needs no retained argument.
neWkChain :: forall {c} {w} {g'} {g} {sig} {n}. WkChain c w g' g -> Ne sig g n -> Ne sig g' (wkEAt w c n)
neWkChain WkChainId ne = ne
neWkChain (WkChainStep g1 wo ins) ne = neWk g1 ins (neWkChain wo ne)
neWkChain (WkChainLift wo) ne = neWkChain wo ne

-- | 'neWk' along a 'WkOk'.
neWkOk :: forall {g'} {sig} {n}. foreach (w :: Wk) (g :: List Entry) -> WkOk w g' g -> Ne sig g n -> Ne sig g' (wkEAt w Zero n)
neWkOk w g wo = neWkChain (wkOkChain w g wo)
