{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Follow one demanded existential field through every evaluation context
from "DHCore.Dep.ScopedSelector.Occurrence", including cast-headed consumers,
retained matches, and strict constructor fields preceded by silent casts.
-}
module DHCore.Dep.ScopedSelector.Focus (
    FieldPath (..),
    fillField (..),
    FieldReady (..),
    Context (..),
    fill (..),
    CtxReady (..),
    runtimeFieldAt (..),
    runtimeAt (..),
    runtimeStep,
    initialRuntime,
    FieldTyped (..),
    fieldTyping,
    eraseFieldCtx (..),
    eraseCtx (..),
    eraseFillField,
    eraseFill,
    preserveStepsOpen,
    LiftedStep (..),
    liftStepsOpen,
    FromActive (..),
    fromActiveContext,
    observedSteps,
    FocusCursor (..),
    EnteredFocus (..),
    fromActive,
    AdvancedFocus (..),
    advance,
    AdvancedFocusSteps (..),
    advanceSteps,
    ReleasedFocus (..),
    finish,
    stripLitCasts,
    StrippedLit (..),
) where

import DHCore.Arith (LE (..), invLESucc, leSuccR, leTrans, ltLeTrans, plusAssoc, plusComm, plusSucc)
import DHCore.Dep.Complete (NonPrimHead (..), rClosedPrimEq, rClosedPrimNotHead)
import DHCore.Dep.Context (NoCoer (..), noSizeSubLookup)
import DHCore.Dep.Erase (eraseE (..))
import DHCore.Dep.EraseThm.Step
import DHCore.Dep.Eval (Progress (..), progress)
import DHCore.Dep.Par (ParNom (..), stepParNom)
import DHCore.Dep.Preserve (preserve, preserveOpen)
import DHCore.Dep.Preserve.Open (openVisible)
import DHCore.Dep.Preserve.Package (pushedPackageTyping)
import DHCore.Dep.Roles (HasLeastRoles (..), inferLeastRoles)
import DHCore.Dep.ScopedSelector.Occurrence (Active (..), Edge (..), Field (..))
import DHCore.Dep.Prim (Signed)
import DHCore.Dep.ScopedSelector.OpenReflect (OpenStrippedLit (..), stripLitCastsOpen)
import DHCore.Dep.Sig (Is (..), lookupVal, slotOrder (..))
import DHCore.Dep.Step
import DHCore.Dep.StrictFields
import DHCore.Dep.Syntax hiding (RCoApp)
import DHCore.Dep.Typing
import DHCore.Dep.Weaken (algConsVal)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Nat.Order.Dependent (leRefl, ltSuccToLe, notLtZero)
import Data.Relation.Rewriting.Dependent (OptStep (..), Star (..), starSnoc, starTrans)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Exhaustive lexical focus via typed step lifting]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Erased existentials ('TExists', 'EPack', 'EUnpackCase') extend the Pico
(Eisenberg 2016, PhD thesis, Ch. 5; arXiv:1610.07978) and System DC
(Weirich et al. 2017, ICFP; DOI: 10.1145/3110275) core calculus with lazy
package opening while preserving the System DC type-erasure contract
('DHCore.Dep.EraseThm').

'Occurrence.active' lifts every runtime demand path into one of the 17
source evaluation edges (including nominal and representational casts,
retained matches, nested package cases, and strict constructor fields
preceded by literal-erasing expressions).

'FocusCursor' mirrors those 17 contexts in a first-order 'Context'
datatype so 'fill' and 'runtimeAt' reduce in types. While the active
occurrence steps from @orig@ to @cur@, 'advance' updates only the active
position in 'runtimeAt', leaving every inactive sibling copy untouched at
@orig@.

Once @cur@ reaches a checked 'PackedWitness' @terminal@, 'finish' opens
the entire body with the authenticated witness @w@ and suspended field
@old = EObservedField schema orig terminal@, then lifts the typed steps
@StepsTo sig old (EObservedField schema terminal terminal)@ through the
opened 'Context'. For strict constructor fields whose preceding primitive
fields carry silent casts, 'stripLitCasts' drops those casts first via
'PrimFieldReduction' ('FieldReduces' and 'FieldDropsCast'). Preservation
('preserveStar') then types the final closed expression uniformly across
all 17 contexts while preserving the exact runtime term @runtimeAt orig q (eraseTerm terminal)@.
-}

-- | First-order position of a demanded strict field inside a constructor argument list.
data FieldPath
    = FHere (List Expr)
    | FAfterPrim Expr FieldPath
    | FAfterLazy Expr FieldPath
    | FAfterErased FieldPath

-- | Plug an expression into the selected strict constructor slot.
fillField :: FieldPath -> Expr -> List Expr
fillField (FHere rest) h = h : rest
fillField (FAfterPrim x fp) h = x : fillField fp h
fillField (FAfterLazy x fp) h = x : fillField fp h
fillField (FAfterErased fp) h = fillField fp h

-- | Proof that a 'FieldPath' aligns with @ord@ and every preceding strict field erases to a literal.
data FieldReady (ord :: List SlotTag) (fp :: FieldPath) where
    FRHere :: FieldReady (TagPrim : ord) (FHere rest)
    FRAfterPrim :: eraseTerm x :~: RLit l -> FieldReady ord fp -> FieldReady (TagPrim : ord) (FAfterPrim x fp)
    FRAfterLazy :: LazySlot t -> FieldReady ord fp -> FieldReady (t : ord) (FAfterLazy x fp)
    FRAfterErased :: ErasedSlot t -> FieldReady ord fp -> FieldReady (t : ord) (FAfterErased fp)

-- | First-order representation of all 17 source evaluation contexts from 'Occurrence.Edge'.
data Context
    = Hole
    | CtxIntAddLeft IntWidth Context Expr
    | CtxIntAddRight IntWidth Expr Context
    | Fun Context Expr
    | CtxTApp Context Ty
    | CtxCoApp Context Co
    | CtxCoAppR Context RCo
    | CtxSizeOrdApp Context SizeOrdEv
    | CtxSizeSubApp Context SizeSubEv
    | CtxForce Ty SizeOrdEv Context
    | Cast Context Co
    | CastR Context RCo
    | SubMult Context SubMultCo
    | CoerceSize Context SizeSubEv
    | Pack Ty Ty Context
    | PrivateField Ty Expr Context
    | ObservedField Ty Context Expr
    | ObservedCase Ty Expr Context Ty (List Expr)
    | UnpackNested Ty Context Ty (List Expr)
    | UnpackCase Ty Context Ty (List Expr)
    | Match Context Ty Expr Expr
    | CaseLit Context Ty (List PrimLit) (List Expr) Expr
    | Case Ty Context Ty (List Expr)
    | CaseR Ty Ty Context Co Ty (List Expr)
    | ConField Nat Nat (List Ty) (List SlotTag) (List Ty) (List RArg) FieldPath Context

-- | Plug an expression into the unique active focus of a 'Context'.
fill :: Context -> Expr -> Expr
fill Hole e = e
fill (CtxIntAddLeft w q b) e = EIntAdd w (fill q e) b
fill (CtxIntAddRight w a q) e = EIntAdd w a (fill q e)
fill (Fun q arg) e = EApp (fill q e) arg
fill (CtxTApp q t) e = ETApp (fill q e) t
fill (CtxCoApp q co) e = ECoApp (fill q e) co
fill (CtxCoAppR q rco) e = ECoAppR (fill q e) rco
fill (CtxSizeOrdApp q ev) e = ESizeOrdApp (fill q e) ev
fill (CtxSizeSubApp q ev) e = ESizeSubApp (fill q e) ev
fill (CtxForce j ev q) e = EForce j ev (fill q e)
fill (Cast q co) e = ECast (fill q e) co
fill (CastR q rco) e = ECastR (fill q e) rco
fill (SubMult q sc) e = ESubMult (fill q e) sc
fill (CoerceSize q sc) e = ECoerceSize (fill q e) sc
fill (Pack s w q) e = EPack s w (fill q e)
fill (PrivateField s orig q) e = EPrivateField s orig (fill q e)
fill (ObservedField s q end) e = EObservedField s (fill q e) end
fill (ObservedCase s orig q r arms) e = EObservedCase s orig (fill q e) r arms
fill (UnpackNested s q r arms) e = EUnpackNested s (fill q e) r arms
fill (UnpackCase s q r arms) e = EUnpackCase s (fill q e) r arms
fill (Match q r m u) e = ECaseMatch (fill q e) r m u
fill (CaseLit q r ks arms def) e = ECaseLit (fill q e) r ks arms def
fill (Case qm q r arms) e = ECase qm (fill q e) r arms
fill (CaseR qm i q co r arms) e = ECaseR qm i (fill q e) co r arms
fill (ConField d j ts ord xs ks fp q) e = ECon d j ts ord xs ks (fillField fp (fill q e))

-- | Proof that every 'ConField' node inside a 'Context' satisfies 'FieldReady'.
data CtxReady (q :: Context) where
    CRHole :: CtxReady Hole
    CRIntAddLeft :: CtxReady q -> CtxReady (CtxIntAddLeft w q b)
    CRIntAddRight :: Is (n :: Signed) -> eraseTerm a :~: RLit (LInt n) -> CtxReady q -> CtxReady (CtxIntAddRight w a q)
    CRFun :: CtxReady q -> CtxReady (Fun q arg)
    CRTApp :: CtxReady q -> CtxReady (CtxTApp q t)
    CRCoApp :: CtxReady q -> CtxReady (CtxCoApp q co)
    CRCoAppR :: CtxReady q -> CtxReady (CtxCoAppR q rco)
    CRSizeOrdApp :: CtxReady q -> CtxReady (CtxSizeOrdApp q ev)
    CRSizeSubApp :: CtxReady q -> CtxReady (CtxSizeSubApp q ev)
    CRForce :: CtxReady q -> CtxReady (CtxForce j ev q)
    CRCast :: CtxReady q -> CtxReady (Cast q co)
    CRCastR :: CtxReady q -> CtxReady (CastR q rco)
    CRSubMult :: CtxReady q -> CtxReady (SubMult q sc)
    CRCoerceSize :: CtxReady q -> CtxReady (CoerceSize q sc)
    CRPack :: CtxReady q -> CtxReady (Pack s w q)
    CRPrivateField :: CtxReady q -> CtxReady (PrivateField s orig q)
    CRObservedField :: CtxReady q -> CtxReady (ObservedField s q end)
    CRObservedCase :: CtxReady q -> CtxReady (ObservedCase s orig q r arms)
    CRUnpackNested :: CtxReady q -> CtxReady (UnpackNested s q r arms)
    CRUnpackCase :: CtxReady q -> CtxReady (UnpackCase s q r arms)
    CRMatch :: CtxReady q -> CtxReady (Match q r m u)
    CRCaseLit :: CtxReady q -> CtxReady (CaseLit q r ks arms def)
    CRCase :: CtxReady q -> CtxReady (Case qm q r arms)
    CRCaseR :: CtxReady q -> CtxReady (CaseR qm i q co r arms)
    CRConField :: FieldReady ord fp -> CtxReady q -> CtxReady (ConField d j ts ord xs ks fp q)

-- | Close an inactive runtime expression using the original package @p@.
type CloseSibling p r = substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd r)

-- | Close a list of inactive runtime expressions using the original package @p@.
type CloseSiblings p rs = substRTerms Zero (eraseTerm p) (substRTerms (Succ Zero) RAbsurd rs)

-- | Runtime constructor arguments with @h@ at the active strict slot and inactive copies at @p@.
runtimeFieldAt :: Expr -> FieldPath -> RTerm -> List RTerm
runtimeFieldAt p (FHere rest) h = h : substRTerms Zero (eraseTerm p) (substRTerms (Succ Zero) RAbsurd (eraseTerms rest))
runtimeFieldAt p (FAfterPrim x fp) h = substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd (eraseTerm x)) : runtimeFieldAt p fp h
runtimeFieldAt p (FAfterLazy x fp) h = substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd (eraseTerm x)) : runtimeFieldAt p fp h
runtimeFieldAt p (FAfterErased fp) h = runtimeFieldAt p fp h

-- | Runtime term with @h@ at the active focus and every inactive sibling at @p@.
runtimeAt :: Expr -> Context -> RTerm -> RTerm
runtimeAt _ Hole h = h
runtimeAt p (CtxIntAddLeft w q b) h =
    RIntAdd w (runtimeAt p q h) (substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd (eraseTerm b)))
runtimeAt p (CtxIntAddRight w a q) h =
    RIntAdd w (substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd (eraseTerm a))) (runtimeAt p q h)
runtimeAt p (Fun q arg) h = RApp (runtimeAt p q h) (substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd (eraseTerm arg)))
runtimeAt p (CtxTApp q _) h = RUnbox (runtimeAt p q h)
runtimeAt p (CtxCoApp q _) h = RCoApp (runtimeAt p q h)
runtimeAt p (CtxCoAppR q _) h = RCoApp (runtimeAt p q h)
runtimeAt p (CtxSizeOrdApp q _) h = RCoApp (runtimeAt p q h)
runtimeAt p (CtxSizeSubApp q _) h = RCoApp (runtimeAt p q h)
runtimeAt p (CtxForce _ _ q) h = RCoApp (RUnbox (RUnbox (runtimeAt p q h)))
runtimeAt p (Cast q _) h = runtimeAt p q h
runtimeAt p (CastR q _) h = runtimeAt p q h
runtimeAt p (SubMult q _) h = runtimeAt p q h
runtimeAt p (CoerceSize q _) h = runtimeAt p q h
runtimeAt p (Pack _ _ q) h = runtimeAt p q h
runtimeAt p (PrivateField _ _ q) h = runtimeAt p q h
runtimeAt p (ObservedField _ q _) h = runtimeAt p q h
runtimeAt p (ObservedCase _ orig q _ arms) h =
    RCase (runtimeAt p q h) (substRTerms Zero (eraseTerm p) (substRTerms (Succ Zero) RAbsurd (substRTerms Zero (eraseTerm orig) (substRTerms (Succ Zero) RAbsurd (eraseTerms arms)))))
runtimeAt p (UnpackNested _ q _ arms) h =
    RCase (runtimeAt p q h) (substRTerms Zero (eraseTerm p) (substRTerms (Succ Zero) RAbsurd (substRTerms Zero RAbsurd (substRTerms (Succ Zero) RAbsurd (eraseTerms arms)))))
runtimeAt p (UnpackCase _ q _ arms) h =
    RCase (runtimeAt p q h) (substRTerms Zero (eraseTerm p) (substRTerms (Succ Zero) RAbsurd (substRTerms Zero RAbsurd (eraseTerms arms))))
runtimeAt p (Match q _ m u) h =
    RCase (runtimeAt p q h) (substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd (eraseTerm m)) : substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd (eraseTerm u)) : [])
runtimeAt p (CaseLit q _ ks arms def) h =
    RCaseLit
        (runtimeAt p q h)
        ks
        (substRTerms (Succ Zero) (shiftRTerm Zero (eraseTerm p)) (substRTerms (Succ (Succ Zero)) RAbsurd (eraseTerms arms)))
        (substRTerm (Succ Zero) (shiftRTerm Zero (eraseTerm p)) (substRTerm (Succ (Succ Zero)) RAbsurd (eraseTerm def)))
runtimeAt p (Case _ q _ arms) h = RCase (runtimeAt p q h) (substRTerms Zero (eraseTerm p) (substRTerms (Succ Zero) RAbsurd (eraseTerms arms)))
runtimeAt p (CaseR _ _ q _ _ arms) h = RCaseR (runtimeAt p q h) (substRTerms Zero (eraseTerm p) (substRTerms (Succ Zero) RAbsurd (eraseTerms arms)))
runtimeAt p (ConField d j _ ord _ _ fp q) h = RCon (Succ d) j ord (runtimeFieldAt p fp (runtimeAt p q h))

-- | Lift a runtime step through a constructor field path.
runtimeFieldStep ::
    foreach (p :: Expr) (ord :: List SlotTag) (fp :: FieldPath) ->
    FieldReady ord fp ->
    RStep x y ->
    FieldStep RLit RStep ord (runtimeFieldAt p fp x) (runtimeFieldAt p fp y)
runtimeFieldStep _ _ (FHere _) FRHere st = FieldHere st
runtimeFieldStep p (_ : ord) (FAfterPrim _ fp) (FRAfterPrim Refl rest) st =
    FieldPastPrim (runtimeFieldStep p ord fp rest st)
runtimeFieldStep p (_ : ord) (FAfterLazy _ fp) (FRAfterLazy tag rest) st =
    FieldPastLazy tag (runtimeFieldStep p ord fp rest st)
runtimeFieldStep p (_ : ord) (FAfterErased fp) (FRAfterErased tag rest) st =
    FieldPastErased tag (runtimeFieldStep p ord fp rest st)

-- | Lift a real runtime step at the unique active focus of any 'Context'.
runtimeStep ::
    foreach (p :: Expr) (q :: Context) ->
    CtxReady q ->
    RStep x y ->
    RStep (runtimeAt p q x) (runtimeAt p q y)
runtimeStep _ Hole CRHole st = st
runtimeStep p (CtxIntAddLeft _ q _) (CRIntAddLeft rq) st = RSIntAddLeft (runtimeStep p q rq st)
runtimeStep p (CtxIntAddRight _ _ q) (CRIntAddRight _ Refl rq) st = RSIntAddRight (runtimeStep p q rq st)
runtimeStep p (Fun q _) (CRFun rq) st = RSAppL (runtimeStep p q rq st)
runtimeStep p (CtxTApp q _) (CRTApp rq) st = RSUnboxCong (runtimeStep p q rq st)
runtimeStep p (CtxCoApp q _) (CRCoApp rq) st = RSCoAppCong (runtimeStep p q rq st)
runtimeStep p (CtxCoAppR q _) (CRCoAppR rq) st = RSCoAppCong (runtimeStep p q rq st)
runtimeStep p (CtxSizeOrdApp q _) (CRSizeOrdApp rq) st = RSCoAppCong (runtimeStep p q rq st)
runtimeStep p (CtxSizeSubApp q _) (CRSizeSubApp rq) st = RSCoAppCong (runtimeStep p q rq st)
runtimeStep p (CtxForce _ _ q) (CRForce rq) st = RSCoAppCong (RSUnboxCong (RSUnboxCong (runtimeStep p q rq st)))
runtimeStep p (Cast q _) (CRCast rq) st = runtimeStep p q rq st
runtimeStep p (CastR q _) (CRCastR rq) st = runtimeStep p q rq st
runtimeStep p (SubMult q _) (CRSubMult rq) st = runtimeStep p q rq st
runtimeStep p (CoerceSize q _) (CRCoerceSize rq) st = runtimeStep p q rq st
runtimeStep p (Pack _ _ q) (CRPack rq) st = runtimeStep p q rq st
runtimeStep p (PrivateField _ _ q) (CRPrivateField rq) st = runtimeStep p q rq st
runtimeStep p (ObservedField _ q _) (CRObservedField rq) st = runtimeStep p q rq st
runtimeStep p (ObservedCase _ _ q _ _) (CRObservedCase rq) st = RSCaseScrut (runtimeStep p q rq st)
runtimeStep p (UnpackNested _ q _ _) (CRUnpackNested rq) st = RSCaseScrut (runtimeStep p q rq st)
runtimeStep p (UnpackCase _ q _ _) (CRUnpackCase rq) st = RSCaseScrut (runtimeStep p q rq st)
runtimeStep p (Match q _ _ _) (CRMatch rq) st = RSCaseScrut (runtimeStep p q rq st)
runtimeStep p (CaseLit q _ _ _ _) (CRCaseLit rq) st = RSCaseLitScrut (runtimeStep p q rq st)
runtimeStep p (Case _ q _ _) (CRCase rq) st = RSCaseScrut (runtimeStep p q rq st)
runtimeStep p (CaseR _ _ q _ _ _) (CRCaseR rq) st = RSCaseRScrut (runtimeStep p q rq st)
runtimeStep p (ConField _ _ _ ord _ _ fp q) (CRConField fr rq) st =
    RSConField (runtimeFieldStep p ord fp fr (runtimeStep p q rq st))

-- | Entering a field path matches the ordinary closed runtime list.
initialFieldRuntime ::
    foreach (p :: Expr) (fp :: FieldPath) (q :: Context) ->
    CloseSiblings p (eraseTerms (fillField fp (fill q (EVar Zero))))
        :~: runtimeFieldAt p fp (runtimeAt p q (eraseTerm p))
initialFieldRuntime p (FHere _) q = case initialRuntime p q of Refl -> Refl
initialFieldRuntime p (FAfterPrim _ fp) q = case initialFieldRuntime p fp q of Refl -> Refl
initialFieldRuntime p (FAfterLazy _ fp) q = case initialFieldRuntime p fp q of Refl -> Refl
initialFieldRuntime p (FAfterErased fp) q = initialFieldRuntime p fp q

-- | Entering any 'Context' preserves the exact closed runtime term.
initialRuntime ::
    foreach (p :: Expr) (q :: Context) ->
    CloseSibling p (eraseTerm (fill q (EVar Zero))) :~: runtimeAt p q (eraseTerm p)
initialRuntime _ Hole = Refl
initialRuntime p (CtxIntAddLeft _ q _) = case initialRuntime p q of Refl -> Refl
initialRuntime p (CtxIntAddRight _ _ q) = case initialRuntime p q of Refl -> Refl
initialRuntime p (Fun q _) = case initialRuntime p q of Refl -> Refl
initialRuntime p (CtxTApp q _) = case initialRuntime p q of Refl -> Refl
initialRuntime p (CtxCoApp q _) = case initialRuntime p q of Refl -> Refl
initialRuntime p (CtxCoAppR q _) = case initialRuntime p q of Refl -> Refl
initialRuntime p (CtxSizeOrdApp q _) = case initialRuntime p q of Refl -> Refl
initialRuntime p (CtxSizeSubApp q _) = case initialRuntime p q of Refl -> Refl
initialRuntime p (CtxForce _ _ q) = case initialRuntime p q of Refl -> Refl
initialRuntime p (Cast q _) = initialRuntime p q
initialRuntime p (CastR q _) = initialRuntime p q
initialRuntime p (SubMult q _) = initialRuntime p q
initialRuntime p (CoerceSize q _) = initialRuntime p q
initialRuntime p (Pack _ _ q) = initialRuntime p q
initialRuntime p (PrivateField _ _ q) = initialRuntime p q
initialRuntime p (ObservedField _ q _) = initialRuntime p q
initialRuntime p (ObservedCase _ _ q _ _) = case initialRuntime p q of Refl -> Refl
initialRuntime p (UnpackNested _ q _ _) = case initialRuntime p q of Refl -> Refl
initialRuntime p (UnpackCase _ q _ _) = case initialRuntime p q of Refl -> Refl
initialRuntime p (Match q _ _ _) = case initialRuntime p q of Refl -> Refl
initialRuntime p (CaseLit q _ _ _ _) = case initialRuntime p q of Refl -> Refl
initialRuntime p (Case _ q _ _) = case initialRuntime p q of Refl -> Refl
initialRuntime p (CaseR _ _ q _ _ _) = case initialRuntime p q of Refl -> Refl
initialRuntime p (ConField _ _ _ _ _ _ fp q) = case initialFieldRuntime p fp q of Refl -> Refl

-- | Substitute @(w, s)@ in a type or coercion at depth 0/1.
type OpenTy w s t = substTy Zero (termRepl s) (substTy (Succ Zero) (shiftRepl Zero (typeRepl w)) t)

type OpenTys w s ts = substTys Zero (termRepl s) (substTys (Succ Zero) (shiftRepl Zero (typeRepl w)) ts)
type OpenCo w s co = substCo Zero (termRepl s) (substCo (Succ Zero) (shiftRepl Zero (typeRepl w)) co)
type OpenRCo w s rco = substRCo Zero (termRepl s) (substRCo (Succ Zero) (shiftRepl Zero (typeRepl w)) rco)
type OpenRArgs w s kos = substRArgs Zero (termRepl s) (substRArgs (Succ Zero) (shiftRepl Zero (typeRepl w)) kos)

-- | Open inactive siblings in a 'FieldPath'.
openFieldPath :: Ty -> Expr -> FieldPath -> FieldPath
openFieldPath w s (FHere rest) = FHere (substEs Zero (termRepl s) (substEs (Succ Zero) (shiftRepl Zero (typeRepl w)) rest))
openFieldPath w s (FAfterPrim x fp) = FAfterPrim (openPackBody w s x) (openFieldPath w s fp)
openFieldPath w s (FAfterLazy x fp) = FAfterLazy (openPackBody w s x) (openFieldPath w s fp)
openFieldPath w s (FAfterErased fp) = FAfterErased (openFieldPath w s fp)

-- | Open all inactive annotations and siblings in a 'Context', keeping the unique focus open.
openContext :: Ty -> Expr -> Context -> Context
openContext _ _ Hole = Hole
openContext w s (CtxIntAddLeft n q b) = CtxIntAddLeft n (openContext w s q) (openPackBody w s b)
openContext w s (CtxIntAddRight n a q) = CtxIntAddRight n (openPackBody w s a) (openContext w s q)
openContext w s (Fun q a) = Fun (openContext w s q) (openPackBody w s a)
openContext w s (CtxTApp q t) = CtxTApp (openContext w s q) (substTy Zero (termRepl s) (substTy (Succ Zero) (shiftRepl Zero (typeRepl w)) t))
openContext w s (CtxCoApp q co) = CtxCoApp (openContext w s q) (substCo Zero (termRepl s) (substCo (Succ Zero) (shiftRepl Zero (typeRepl w)) co))
openContext w s (CtxCoAppR q rco) = CtxCoAppR (openContext w s q) (substRCo Zero (termRepl s) (substRCo (Succ Zero) (shiftRepl Zero (typeRepl w)) rco))
openContext w s (CtxSizeOrdApp q ev) = CtxSizeOrdApp (openContext w s q) (substSizeOrd Zero (termRepl s) (substSizeOrd (Succ Zero) (shiftRepl Zero (typeRepl w)) ev))
openContext w s (CtxSizeSubApp q ev) = CtxSizeSubApp (openContext w s q) (substSizeSub Zero (termRepl s) (substSizeSub (Succ Zero) (shiftRepl Zero (typeRepl w)) ev))
openContext w s (CtxForce j ev q) =
    CtxForce
        (substTy Zero (termRepl s) (substTy (Succ Zero) (shiftRepl Zero (typeRepl w)) j))
        (substSizeOrd Zero (termRepl s) (substSizeOrd (Succ Zero) (shiftRepl Zero (typeRepl w)) ev))
        (openContext w s q)
openContext w s (Cast q co) = Cast (openContext w s q) (substCo Zero (termRepl s) (substCo (Succ Zero) (shiftRepl Zero (typeRepl w)) co))
openContext w s (CastR q rco) = CastR (openContext w s q) (substRCo Zero (termRepl s) (substRCo (Succ Zero) (shiftRepl Zero (typeRepl w)) rco))
openContext w s (SubMult q sc) = SubMult (openContext w s q) (substSubMultCo Zero (termRepl s) (substSubMultCo (Succ Zero) (shiftRepl Zero (typeRepl w)) sc))
openContext w s (CoerceSize q sc) = CoerceSize (openContext w s q) (substSizeSub Zero (termRepl s) (substSizeSub (Succ Zero) (shiftRepl Zero (typeRepl w)) sc))
openContext w s (Pack ty tw q) =
    Pack
        (substTy Zero (termRepl s) (substTy (Succ Zero) (shiftRepl Zero (typeRepl w)) ty))
        (substTy Zero (termRepl s) (substTy (Succ Zero) (shiftRepl Zero (typeRepl w)) tw))
        (openContext w s q)
openContext w s (PrivateField ty orig q) =
    PrivateField
        (substTy Zero (termRepl s) (substTy (Succ Zero) (shiftRepl Zero (typeRepl w)) ty))
        (openPackBody w s orig)
        (openContext w s q)
openContext w s (ObservedField ty q end) =
    ObservedField
        (substTy Zero (termRepl s) (substTy (Succ Zero) (shiftRepl Zero (typeRepl w)) ty))
        (openContext w s q)
        (openPackBody w s end)
openContext w s (ObservedCase ty orig q r arms) =
    ObservedCase
        (substTy Zero (termRepl s) (substTy (Succ Zero) (shiftRepl Zero (typeRepl w)) ty))
        (openPackBody w s orig)
        (openContext w s q)
        (substTy Zero (termRepl s) (substTy (Succ Zero) (shiftRepl Zero (typeRepl w)) r))
        ( substEs
            (Succ (Succ Zero))
            (shiftRepl Zero (shiftRepl Zero (termRepl s)))
            (substEs (Succ (Succ (Succ Zero))) (shiftRepl Zero (shiftRepl Zero (shiftRepl Zero (typeRepl w)))) arms)
        )
openContext w s (UnpackNested ty q r arms) =
    UnpackNested
        (substTy Zero (termRepl s) (substTy (Succ Zero) (shiftRepl Zero (typeRepl w)) ty))
        (openContext w s q)
        (substTy Zero (termRepl s) (substTy (Succ Zero) (shiftRepl Zero (typeRepl w)) r))
        ( substEs
            (Succ (Succ Zero))
            (shiftRepl Zero (shiftRepl Zero (termRepl s)))
            (substEs (Succ (Succ (Succ Zero))) (shiftRepl Zero (shiftRepl Zero (shiftRepl Zero (typeRepl w)))) arms)
        )
openContext w s (UnpackCase ty q r arms) =
    UnpackCase
        (substTy Zero (termRepl s) (substTy (Succ Zero) (shiftRepl Zero (typeRepl w)) ty))
        (openContext w s q)
        (substTy Zero (termRepl s) (substTy (Succ Zero) (shiftRepl Zero (typeRepl w)) r))
        ( substEs
            (Succ Zero)
            (shiftRepl Zero (termRepl s))
            (substEs (Succ (Succ Zero)) (shiftRepl Zero (shiftRepl Zero (typeRepl w))) arms)
        )
openContext w s (Match q r m u) =
    Match
        (openContext w s q)
        (substTy Zero (termRepl s) (substTy (Succ Zero) (shiftRepl Zero (typeRepl w)) r))
        (openPackBody w s m)
        (openPackBody w s u)
openContext w s (CaseLit q r ks arms def) =
    CaseLit
        (openContext w s q)
        (substTy Zero (termRepl s) (substTy (Succ Zero) (shiftRepl Zero (typeRepl w)) r))
        ks
        ( substEs
            (Succ Zero)
            (shiftRepl Zero (termRepl s))
            (substEs (Succ (Succ Zero)) (shiftRepl Zero (shiftRepl Zero (typeRepl w))) arms)
        )
        ( substE
            (Succ Zero)
            (shiftRepl Zero (termRepl s))
            (substE (Succ (Succ Zero)) (shiftRepl Zero (shiftRepl Zero (typeRepl w))) def)
        )
openContext w s (Case qm q r arms) =
    Case
        (substTy Zero (termRepl s) (substTy (Succ Zero) (shiftRepl Zero (typeRepl w)) qm))
        (openContext w s q)
        (substTy Zero (termRepl s) (substTy (Succ Zero) (shiftRepl Zero (typeRepl w)) r))
        (substEs Zero (termRepl s) (substEs (Succ Zero) (shiftRepl Zero (typeRepl w)) arms))
openContext w s (CaseR qm i q co r arms) =
    CaseR
        (substTy Zero (termRepl s) (substTy (Succ Zero) (shiftRepl Zero (typeRepl w)) qm))
        (substTy Zero (termRepl s) (substTy (Succ Zero) (shiftRepl Zero (typeRepl w)) i))
        (openContext w s q)
        (substCo Zero (termRepl s) (substCo (Succ Zero) (shiftRepl Zero (typeRepl w)) co))
        (substTy Zero (termRepl s) (substTy (Succ Zero) (shiftRepl Zero (typeRepl w)) r))
        (substEs Zero (termRepl s) (substEs (Succ Zero) (shiftRepl Zero (typeRepl w)) arms))
openContext w s (ConField d j ts ord xs ks fp q) =
    ConField
        d
        j
        (substTys Zero (termRepl s) (substTys (Succ Zero) (shiftRepl Zero (typeRepl w)) ts))
        ord
        (substTys Zero (termRepl s) (substTys (Succ Zero) (shiftRepl Zero (typeRepl w)) xs))
        (substRArgs Zero (termRepl s) (substRArgs (Succ Zero) (shiftRepl Zero (typeRepl w)) ks))
        (openFieldPath w s fp)
        (openContext w s q)

-- | Opening commutes with 'fillField'.
openFieldFocus ::
    foreach (w :: Ty) (s :: Expr) (fp :: FieldPath) (q :: Context) ->
    substEs Zero (termRepl s) (substEs (Succ Zero) (shiftRepl Zero (typeRepl w)) (fillField fp (fill q (EVar Zero))))
        :~: fillField (openFieldPath w s fp) (fill (openContext w s q) s)
openFieldFocus w s (FHere _) q = case openFocus w s q of Refl -> Refl
openFieldFocus w s (FAfterPrim _ fp) q = case openFieldFocus w s fp q of Refl -> Refl
openFieldFocus w s (FAfterLazy _ fp) q = case openFieldFocus w s fp q of Refl -> Refl
openFieldFocus w s (FAfterErased fp) q = openFieldFocus w s fp q

-- | Opening the field variable in any 'Context' places @s@ directly in the opened focus.
openFocus ::
    foreach (w :: Ty) (s :: Expr) (q :: Context) ->
    openPackBody w s (fill q (EVar Zero)) :~: fill (openContext w s q) s
openFocus _ _ Hole = Refl
openFocus w s (CtxIntAddLeft _ q _) = case openFocus w s q of Refl -> Refl
openFocus w s (CtxIntAddRight _ _ q) = case openFocus w s q of Refl -> Refl
openFocus w s (Fun q _) = case openFocus w s q of Refl -> Refl
openFocus w s (CtxTApp q _) = case openFocus w s q of Refl -> Refl
openFocus w s (CtxCoApp q _) = case openFocus w s q of Refl -> Refl
openFocus w s (CtxCoAppR q _) = case openFocus w s q of Refl -> Refl
openFocus w s (CtxSizeOrdApp q _) = case openFocus w s q of Refl -> Refl
openFocus w s (CtxSizeSubApp q _) = case openFocus w s q of Refl -> Refl
openFocus w s (CtxForce _ _ q) = case openFocus w s q of Refl -> Refl
openFocus w s (Cast q _) = case openFocus w s q of Refl -> Refl
openFocus w s (CastR q _) = case openFocus w s q of Refl -> Refl
openFocus w s (SubMult q _) = case openFocus w s q of Refl -> Refl
openFocus w s (CoerceSize q _) = case openFocus w s q of Refl -> Refl
openFocus w s (Pack _ _ q) = case openFocus w s q of Refl -> Refl
openFocus w s (PrivateField _ _ q) = case openFocus w s q of Refl -> Refl
openFocus w s (ObservedField _ q _) = case openFocus w s q of Refl -> Refl
openFocus w s (ObservedCase _ _ q _ _) = case openFocus w s q of Refl -> Refl
openFocus w s (UnpackNested _ q _ _) = case openFocus w s q of Refl -> Refl
openFocus w s (UnpackCase _ q _ _) = case openFocus w s q of Refl -> Refl
openFocus w s (Match q _ _ _) = case openFocus w s q of Refl -> Refl
openFocus w s (CaseLit q _ _ _ _) = case openFocus w s q of Refl -> Refl
openFocus w s (Case _ q _ _) = case openFocus w s q of Refl -> Refl
openFocus w s (CaseR _ _ q _ _ _) = case openFocus w s q of Refl -> Refl
openFocus w s (ConField _ _ _ _ _ _ fp q) = case openFieldFocus w s fp q of Refl -> Refl

-- | Opening preserves 'FieldReady' by erasing each preceding literal-erasing field.
openFieldReady ::
    foreach (sig :: Sig) (w :: Ty) (s :: Expr) (slots :: List Slot) (fp :: FieldPath) (e0 :: Expr) ->
    FieldReady (slotOrder slots) fp ->
    SlotsOk sig [ETerm a, EType k] slots xs kos (fillField fp e0) env ->
    FieldReady (slotOrder slots) (openFieldPath w s fp)
openFieldReady _ _ _ [] _ _ fr _ = case fr of {}
openFieldReady sig w s (slot : slots) fp e0 fr ok = case slot of
    SPrimField _ -> case fp of
        FHere _ -> case fr of FRHere -> FRHere
        FAfterPrim x restFp -> case fr of
            FRAfterPrim eq restFr -> case ok of
                SlotsPrim dx srest -> case rStepUnique RSLet (eraseOpenPack w s x dx) of
                    eqOpen -> case eq of
                        Refl -> case eqOpen of
                            Refl -> FRAfterPrim Refl (openFieldReady sig w s slots restFp e0 restFr srest)
        FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> case l of {}
        FAfterErased _ -> case fr of FRAfterErased e _ -> case e of {}
    SField _ _ -> case fp of
        FHere _ -> case fr of {}
        FAfterPrim _ _ -> case fr of {}
        FAfterLazy _ restFp -> case fr of
            FRAfterLazy tag restFr -> case ok of
                SlotsField _ srest -> FRAfterLazy tag (openFieldReady sig w s slots restFp e0 restFr srest)
        FAfterErased _ -> case fr of FRAfterErased e _ -> disjointFields e LazyTm
    SEx k -> case k of
        KType -> case fp of
            FAfterErased restFp -> case fr of
                FRAfterErased tag restFr -> case ok of
                    SlotsEx _ srest -> FRAfterErased tag (openFieldReady sig w s slots restFp e0 restFr srest)
            FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseTy l
            FHere _ -> case fr of {}
            FAfterPrim _ _ -> case fr of {}
        KUnboxed _ -> case fp of
            FAfterErased restFp -> case fr of
                FRAfterErased tag restFr -> case ok of
                    SlotsEx _ srest -> FRAfterErased tag (openFieldReady sig w s slots restFp e0 restFr srest)
            FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseTy l
            FHere _ -> case fr of {}
            FAfterPrim _ _ -> case fr of {}
        KTy _ -> case fp of
            FAfterErased restFp -> case fr of
                FRAfterErased tag restFr -> case ok of
                    SlotsEx _ srest -> FRAfterErased tag (openFieldReady sig w s slots restFp e0 restFr srest)
            FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseTyK l
            FHere _ -> case fr of {}
            FAfterPrim _ _ -> case fr of {}
        KFun _ _ _ -> case fp of
            FAfterErased restFp -> case fr of
                FRAfterErased tag restFr -> case ok of
                    SlotsEx _ srest -> FRAfterErased tag (openFieldReady sig w s slots restFp e0 restFr srest)
            FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseTyArr l
            FHere _ -> case fr of {}
            FAfterPrim _ _ -> case fr of {}
        KCoFun _ _ _ -> case fp of
            FAfterErased restFp -> case fr of
                FRAfterErased tag restFr -> case ok of
                    SlotsEx _ srest -> FRAfterErased tag (openFieldReady sig w s slots restFp e0 restFr srest)
            FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseTyArr l
            FHere _ -> case fr of {}
            FAfterPrim _ _ -> case fr of {}
    SEq _ -> case fp of
        FAfterErased restFp -> case fr of
            FRAfterErased tag restFr -> case ok of
                SlotsEq _ srest -> FRAfterErased tag (openFieldReady sig w s slots restFp e0 restFr srest)
        FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseCo l
        FHere _ -> case fr of {}
        FAfterPrim _ _ -> case fr of {}
    SEqR _ -> case fp of
        FAfterErased restFp -> case fr of
            FRAfterErased tag restFr -> case ok of
                SlotsEqR _ srest -> FRAfterErased tag (openFieldReady sig w s slots restFp e0 restFr srest)
        FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseCo l
        FHere _ -> case fr of {}
        FAfterPrim _ _ -> case fr of {}
    SSizeOrd _ _ _ _ -> case fp of
        FAfterErased restFp -> case fr of
            FRAfterErased tag restFr -> case ok of
                SlotsSizeOrd _ srest -> FRAfterErased tag (openFieldReady sig w s slots restFp e0 restFr srest)
        FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseCo l
        FHere _ -> case fr of {}
        FAfterPrim _ _ -> case fr of {}

-- | Opening preserves 'CtxReady' for every well-typed context.
openCtxReady ::
    foreach (sig :: Sig) (w :: Ty) (s :: Expr) (q :: Context) ->
    CtxReady q ->
    HasType sig [ETerm a, EType k] (fill q (EVar Zero)) b ->
    CtxReady (openContext w s q)
openCtxReady _ _ _ Hole CRHole _ = CRHole
openCtxReady sig w s (CtxIntAddLeft _ q _) (CRIntAddLeft rq) (TyIntAdd da _) =
    CRIntAddLeft (openCtxReady sig w s q rq da)
openCtxReady sig w s (CtxIntAddRight _ a q) (CRIntAddRight n eq rq) (TyIntAdd da db) =
    case rStepUnique RSLet (eraseOpenPack w s a da) of
        eqOpen -> case eq of
            Refl -> case eqOpen of
                Refl -> CRIntAddRight n Refl (openCtxReady sig w s q rq db)
openCtxReady sig w s (Fun q _) (CRFun rq) (TyApp df _) = CRFun (openCtxReady sig w s q rq df)
openCtxReady sig w s (Fun q _) (CRFun rq) (TyAppR df _) = CRFun (openCtxReady sig w s q rq df)
openCtxReady sig w s (CtxTApp q _) (CRTApp rq) (TyTApp df _) = CRTApp (openCtxReady sig w s q rq df)
openCtxReady sig w s (CtxCoApp q _) (CRCoApp rq) (TyCoApp df _) = CRCoApp (openCtxReady sig w s q rq df)
openCtxReady sig w s (CtxCoAppR q _) (CRCoAppR rq) (TyCoAppR df _) = CRCoAppR (openCtxReady sig w s q rq df)
openCtxReady sig w s (CtxSizeOrdApp q _) (CRSizeOrdApp rq) (TySizeOrdApp df _) = CRSizeOrdApp (openCtxReady sig w s q rq df)
openCtxReady sig w s (CtxSizeSubApp q _) (CRSizeSubApp rq) (TySizeSubApp df _) = CRSizeSubApp (openCtxReady sig w s q rq df)
openCtxReady sig w s (CtxForce _ _ q) (CRForce rq) (TyForce df _ _) = CRForce (openCtxReady sig w s q rq df)
openCtxReady sig w s (Cast q _) (CRCast rq) (TyCast df _ _) = CRCast (openCtxReady sig w s q rq df)
openCtxReady sig w s (Cast q _) (CRCast rq) (TyCastPrim df _) = CRCast (openCtxReady sig w s q rq df)
openCtxReady sig w s (CastR q _) (CRCastR rq) (TyCastR df _ _) = CRCastR (openCtxReady sig w s q rq df)
openCtxReady sig w s (CastR q _) (CRCastR rq) (TyCastRPrim df _) = CRCastR (openCtxReady sig w s q rq df)
openCtxReady sig w s (SubMult q _) (CRSubMult rq) (TySubMult df _) = CRSubMult (openCtxReady sig w s q rq df)
openCtxReady sig w s (CoerceSize q _) (CRCoerceSize rq) (TyCoerceSize df _) = CRCoerceSize (openCtxReady sig w s q rq df)
openCtxReady sig w s (Pack _ _ q) (CRPack rq) (TyPack _ _ df) = CRPack (openCtxReady sig w s q rq df)
openCtxReady sig w s (PrivateField _ _ q) (CRPrivateField rq) (TyPrivateField _ _ _ df _) = CRPrivateField (openCtxReady sig w s q rq df)
openCtxReady sig w s (ObservedField _ q _) (CRObservedField rq) (TyObservedField _ df _ _) = CRObservedField (openCtxReady sig w s q rq df)
openCtxReady sig w s (ObservedCase _ _ q _ _) (CRObservedCase rq) (TyObservedCase _ _ _ _ df _ _ _ _ _) = CRObservedCase (openCtxReady sig w s q rq df)
openCtxReady sig w s (UnpackNested _ q _ _) (CRUnpackNested rq) (TyUnpackNested _ _ _ df _ _ _ _) = CRUnpackNested (openCtxReady sig w s q rq df)
openCtxReady sig w s (UnpackCase _ q _ _) (CRUnpackCase rq) (TyUnpackCase _ _ _ df _ _ _ _) = CRUnpackCase (openCtxReady sig w s q rq df)
openCtxReady sig w s (Match q _ _ _) (CRMatch rq) (TyCaseMatch df _ _ _) = CRMatch (openCtxReady sig w s q rq df)
openCtxReady sig w s (CaseLit q _ _ _ _) (CRCaseLit rq) (TyCaseLit df _ _ _ _) = CRCaseLit (openCtxReady sig w s q rq df)
openCtxReady sig w s (Case _ q _ _) (CRCase rq) (TyCase _ df _ _ _ _) = CRCase (openCtxReady sig w s q rq df)
openCtxReady sig w s (CaseR _ _ q _ _ _) (CRCaseR rq) (TyCaseR _ df _ _ _ _ _ _) = CRCaseR (openCtxReady sig w s q rq df)
openCtxReady sig w s (ConField _ _ _ _ _ _ fp q) (CRConField fr rq) (TyCon ld lc _ ok) =
    case algConsVal sig ld of
        Is cs -> case lookupVal cs lc of
            Is (MkCon slots) -> case fieldTyping sig slots fp (fill q (EVar Zero)) fr ok of
                FieldTyped dq ->
                    CRConField
                        (openFieldReady sig w s slots fp (fill q (EVar Zero)) fr ok)
                        (openCtxReady sig w s q rq dq)

-- | Typing derivation of the selected strict constructor field.
data FieldTyped sig g e where
    FieldTyped :: HasType sig g e (TPrim p) -> FieldTyped sig g e

-- | Extract the typing derivation of the selected strict field from 'SlotsOk'.
fieldTyping ::
    foreach (sig :: Sig) (slots :: List Slot) (fp :: FieldPath) (e0 :: Expr) ->
    FieldReady (slotOrder slots) fp ->
    SlotsOk sig g slots xs kos (fillField fp e0) env ->
    FieldTyped sig g e0
fieldTyping _ [] _ _ fr _ = case fr of {}
fieldTyping sig (slot : slots) fp e0 fr ok = case slot of
    SPrimField _ -> case fp of
        FHere _ -> case fr of
            FRHere -> case ok of SlotsPrim de _ -> FieldTyped de
        FAfterPrim _ restFp -> case fr of
            FRAfterPrim _ restFr -> case ok of SlotsPrim _ srest -> fieldTyping sig slots restFp e0 restFr srest
        FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> case l of {}
        FAfterErased _ -> case fr of FRAfterErased e _ -> case e of {}
    SField _ _ -> case fp of
        FAfterLazy _ restFp -> case fr of
            FRAfterLazy _ restFr -> case ok of SlotsField _ srest -> fieldTyping sig slots restFp e0 restFr srest
        FAfterErased _ -> case fr of FRAfterErased e _ -> disjointFields e LazyTm
        FHere _ -> case fr of {}
        FAfterPrim _ _ -> case fr of {}
    SEx k -> case k of
        KType -> case fp of
            FAfterErased restFp -> case fr of
                FRAfterErased _ restFr -> case ok of SlotsEx _ srest -> fieldTyping sig slots restFp e0 restFr srest
            FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseTy l
            FHere _ -> case fr of {}
            FAfterPrim _ _ -> case fr of {}
        KUnboxed _ -> case fp of
            FAfterErased restFp -> case fr of
                FRAfterErased _ restFr -> case ok of SlotsEx _ srest -> fieldTyping sig slots restFp e0 restFr srest
            FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseTy l
            FHere _ -> case fr of {}
            FAfterPrim _ _ -> case fr of {}
        KTy _ -> case fp of
            FAfterErased restFp -> case fr of
                FRAfterErased _ restFr -> case ok of SlotsEx _ srest -> fieldTyping sig slots restFp e0 restFr srest
            FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseTyK l
            FHere _ -> case fr of {}
            FAfterPrim _ _ -> case fr of {}
        KFun _ _ _ -> case fp of
            FAfterErased restFp -> case fr of
                FRAfterErased _ restFr -> case ok of SlotsEx _ srest -> fieldTyping sig slots restFp e0 restFr srest
            FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseTyArr l
            FHere _ -> case fr of {}
            FAfterPrim _ _ -> case fr of {}
        KCoFun _ _ _ -> case fp of
            FAfterErased restFp -> case fr of
                FRAfterErased _ restFr -> case ok of SlotsEx _ srest -> fieldTyping sig slots restFp e0 restFr srest
            FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseTyArr l
            FHere _ -> case fr of {}
            FAfterPrim _ _ -> case fr of {}
    SEq _ -> case fp of
        FAfterErased restFp -> case fr of
            FRAfterErased _ restFr -> case ok of SlotsEq _ srest -> fieldTyping sig slots restFp e0 restFr srest
        FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseCo l
        FHere _ -> case fr of {}
        FAfterPrim _ _ -> case fr of {}
    SEqR _ -> case fp of
        FAfterErased restFp -> case fr of
            FRAfterErased _ restFr -> case ok of SlotsEqR _ srest -> fieldTyping sig slots restFp e0 restFr srest
        FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseCo l
        FHere _ -> case fr of {}
        FAfterPrim _ _ -> case fr of {}
    SSizeOrd _ _ _ _ -> case fp of
        FAfterErased restFp -> case fr of
            FRAfterErased _ restFr -> case ok of SlotsSizeOrd _ srest -> fieldTyping sig slots restFp e0 restFr srest
        FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseCo l
        FHere _ -> case fr of {}
        FAfterPrim _ _ -> case fr of {}

-- | Runtime erasure of a constructor argument list parameterized by the focus slot.
eraseFieldCtx :: FieldPath -> RTerm -> List RTerm
eraseFieldCtx (FHere rest) h = h : eraseTerms rest
eraseFieldCtx (FAfterPrim x fp) h = eraseTerm x : eraseFieldCtx fp h
eraseFieldCtx (FAfterLazy x fp) h = eraseTerm x : eraseFieldCtx fp h
eraseFieldCtx (FAfterErased fp) h = eraseFieldCtx fp h

-- | Runtime erasure of a 'Context' parameterized by its active focus.
eraseCtx :: Context -> RTerm -> RTerm
eraseCtx Hole h = h
eraseCtx (CtxIntAddLeft w q b) h = RIntAdd w (eraseCtx q h) (eraseTerm b)
eraseCtx (CtxIntAddRight w a q) h = RIntAdd w (eraseTerm a) (eraseCtx q h)
eraseCtx (Fun q arg) h = RApp (eraseCtx q h) (eraseTerm arg)
eraseCtx (CtxTApp q _) h = RUnbox (eraseCtx q h)
eraseCtx (CtxCoApp q _) h = RCoApp (eraseCtx q h)
eraseCtx (CtxCoAppR q _) h = RCoApp (eraseCtx q h)
eraseCtx (CtxSizeOrdApp q _) h = RCoApp (eraseCtx q h)
eraseCtx (CtxSizeSubApp q _) h = RCoApp (eraseCtx q h)
eraseCtx (CtxForce _ _ q) h = RCoApp (RUnbox (RUnbox (eraseCtx q h)))
eraseCtx (Cast q _) h = eraseCtx q h
eraseCtx (CastR q _) h = eraseCtx q h
eraseCtx (SubMult q _) h = eraseCtx q h
eraseCtx (CoerceSize q _) h = eraseCtx q h
eraseCtx (Pack _ _ q) h = eraseCtx q h
eraseCtx (PrivateField _ _ q) h = eraseCtx q h
eraseCtx (ObservedField _ q _) h = eraseCtx q h
eraseCtx (ObservedCase _ orig q _ arms) h =
    RCase (eraseCtx q h) (substRTerms Zero (eraseTerm orig) (substRTerms (Succ Zero) RAbsurd (eraseTerms arms)))
eraseCtx (UnpackNested _ q _ arms) h =
    RCase (eraseCtx q h) (substRTerms Zero RAbsurd (substRTerms (Succ Zero) RAbsurd (eraseTerms arms)))
eraseCtx (UnpackCase _ q _ arms) h =
    RCase (eraseCtx q h) (substRTerms Zero RAbsurd (eraseTerms arms))
eraseCtx (Match q _ m u) h = RCase (eraseCtx q h) (eraseTerm m : eraseTerm u : [])
eraseCtx (CaseLit q _ ks arms def) h = RCaseLit (eraseCtx q h) ks (eraseTerms arms) (eraseTerm def)
eraseCtx (Case _ q _ arms) h = RCase (eraseCtx q h) (eraseTerms arms)
eraseCtx (CaseR _ _ q _ _ arms) h = RCaseR (eraseCtx q h) (eraseTerms arms)
eraseCtx (ConField d j _ ord _ _ fp q) h = RCon (Succ d) j ord (eraseFieldCtx fp (eraseCtx q h))

-- | 'eraseTerms' distributes over 'fillField'.
eraseFillField :: foreach (fp :: FieldPath) (e :: Expr) -> eraseTerms (fillField fp e) :~: eraseFieldCtx fp (eraseTerm e)
eraseFillField (FHere _) _ = Refl
eraseFillField (FAfterPrim _ fp) e = case eraseFillField fp e of Refl -> Refl
eraseFillField (FAfterLazy _ fp) e = case eraseFillField fp e of Refl -> Refl
eraseFillField (FAfterErased fp) e = eraseFillField fp e

-- | 'eraseTerm' distributes over 'fill'.
eraseFill :: foreach (q :: Context) (e :: Expr) -> eraseTerm (fill q e) :~: eraseCtx q (eraseTerm e)
eraseFill Hole _ = Refl
eraseFill (CtxIntAddLeft _ q _) e = case eraseFill q e of Refl -> Refl
eraseFill (CtxIntAddRight _ _ q) e = case eraseFill q e of Refl -> Refl
eraseFill (Fun q _) e = case eraseFill q e of Refl -> Refl
eraseFill (CtxTApp q _) e = case eraseFill q e of Refl -> Refl
eraseFill (CtxCoApp q _) e = case eraseFill q e of Refl -> Refl
eraseFill (CtxCoAppR q _) e = case eraseFill q e of Refl -> Refl
eraseFill (CtxSizeOrdApp q _) e = case eraseFill q e of Refl -> Refl
eraseFill (CtxSizeSubApp q _) e = case eraseFill q e of Refl -> Refl
eraseFill (CtxForce _ _ q) e = case eraseFill q e of Refl -> Refl
eraseFill (Cast q _) e = eraseFill q e
eraseFill (CastR q _) e = eraseFill q e
eraseFill (SubMult q _) e = eraseFill q e
eraseFill (CoerceSize q _) e = eraseFill q e
eraseFill (Pack _ _ q) e = eraseFill q e
eraseFill (PrivateField _ _ q) e = eraseFill q e
eraseFill (ObservedField _ q _) e = eraseFill q e
eraseFill (ObservedCase _ _ q _ _) e = case eraseFill q e of Refl -> Refl
eraseFill (UnpackNested _ q _ _) e = case eraseFill q e of Refl -> Refl
eraseFill (UnpackCase _ q _ _) e = case eraseFill q e of Refl -> Refl
eraseFill (Match q _ _ _) e = case eraseFill q e of Refl -> Refl
eraseFill (CaseLit q _ _ _ _) e = case eraseFill q e of Refl -> Refl
eraseFill (Case _ q _ _) e = case eraseFill q e of Refl -> Refl
eraseFill (CaseR _ _ q _ _ _) e = case eraseFill q e of Refl -> Refl
eraseFill (ConField _ _ _ _ _ _ fp q) e = case eraseFillField fp (fill q e) of
    Refl -> case eraseFill q e of Refl -> Refl

-- | Constructor injectivity transfers sibling equality from focus @r0@ to any focus @h@.
sameFieldSiblings ::
    foreach (p :: Expr) (w :: Ty) (s :: Expr) (fp :: FieldPath) (q :: Context) (r0 :: RTerm) (h :: RTerm) ->
    runtimeFieldAt p fp (runtimeAt p q r0) :~: eraseFieldCtx (openFieldPath w s fp) (eraseCtx (openContext w s q) r0) ->
    runtimeFieldAt p fp (runtimeAt p q h) :~: eraseFieldCtx (openFieldPath w s fp) (eraseCtx (openContext w s q) h)
sameFieldSiblings p w s (FHere _) q r0 h eq = case eq of
    Refl -> case sameSiblings p w s q r0 h Refl of Refl -> Refl
sameFieldSiblings p w s (FAfterPrim _ fp) q r0 h eq = case eq of
    Refl -> case sameFieldSiblings p w s fp q r0 h Refl of Refl -> Refl
sameFieldSiblings p w s (FAfterLazy _ fp) q r0 h eq = case eq of
    Refl -> case sameFieldSiblings p w s fp q r0 h Refl of Refl -> Refl
sameFieldSiblings p w s (FAfterErased fp) q r0 h eq = sameFieldSiblings p w s fp q r0 h eq

-- | Matching closed siblings at @r0@ implies matching siblings at any focus @h@.
sameSiblings ::
    foreach (p :: Expr) (w :: Ty) (s :: Expr) (q :: Context) (r0 :: RTerm) (h :: RTerm) ->
    runtimeAt p q r0 :~: eraseCtx (openContext w s q) r0 ->
    runtimeAt p q h :~: eraseCtx (openContext w s q) h
sameSiblings _ _ _ Hole _ _ _ = Refl
sameSiblings p w s (CtxIntAddLeft _ q _) r0 h eq = case eq of Refl -> case sameSiblings p w s q r0 h Refl of Refl -> Refl
sameSiblings p w s (CtxIntAddRight _ _ q) r0 h eq = case eq of Refl -> case sameSiblings p w s q r0 h Refl of Refl -> Refl
sameSiblings p w s (Fun q _) r0 h eq = case eq of Refl -> case sameSiblings p w s q r0 h Refl of Refl -> Refl
sameSiblings p w s (CtxTApp q _) r0 h eq = case eq of Refl -> case sameSiblings p w s q r0 h Refl of Refl -> Refl
sameSiblings p w s (CtxCoApp q _) r0 h eq = case eq of Refl -> case sameSiblings p w s q r0 h Refl of Refl -> Refl
sameSiblings p w s (CtxCoAppR q _) r0 h eq = case eq of Refl -> case sameSiblings p w s q r0 h Refl of Refl -> Refl
sameSiblings p w s (CtxSizeOrdApp q _) r0 h eq = case eq of Refl -> case sameSiblings p w s q r0 h Refl of Refl -> Refl
sameSiblings p w s (CtxSizeSubApp q _) r0 h eq = case eq of Refl -> case sameSiblings p w s q r0 h Refl of Refl -> Refl
sameSiblings p w s (CtxForce _ _ q) r0 h eq = case eq of Refl -> case sameSiblings p w s q r0 h Refl of Refl -> Refl
sameSiblings p w s (Cast q _) r0 h eq = sameSiblings p w s q r0 h eq
sameSiblings p w s (CastR q _) r0 h eq = sameSiblings p w s q r0 h eq
sameSiblings p w s (SubMult q _) r0 h eq = sameSiblings p w s q r0 h eq
sameSiblings p w s (CoerceSize q _) r0 h eq = sameSiblings p w s q r0 h eq
sameSiblings p w s (Pack _ _ q) r0 h eq = sameSiblings p w s q r0 h eq
sameSiblings p w s (PrivateField _ _ q) r0 h eq = sameSiblings p w s q r0 h eq
sameSiblings p w s (ObservedField _ q _) r0 h eq = sameSiblings p w s q r0 h eq
sameSiblings p w s (ObservedCase _ _ q _ _) r0 h eq = case eq of Refl -> case sameSiblings p w s q r0 h Refl of Refl -> Refl
sameSiblings p w s (UnpackNested _ q _ _) r0 h eq = case eq of Refl -> case sameSiblings p w s q r0 h Refl of Refl -> Refl
sameSiblings p w s (UnpackCase _ q _ _) r0 h eq = case eq of Refl -> case sameSiblings p w s q r0 h Refl of Refl -> Refl
sameSiblings p w s (Match q _ _ _) r0 h eq = case eq of Refl -> case sameSiblings p w s q r0 h Refl of Refl -> Refl
sameSiblings p w s (CaseLit q _ _ _ _) r0 h eq = case eq of Refl -> case sameSiblings p w s q r0 h Refl of Refl -> Refl
sameSiblings p w s (Case _ q _ _) r0 h eq = case eq of Refl -> case sameSiblings p w s q r0 h Refl of Refl -> Refl
sameSiblings p w s (CaseR _ _ q _ _ _) r0 h eq = case eq of Refl -> case sameSiblings p w s q r0 h Refl of Refl -> Refl
sameSiblings p w s (ConField _ _ _ _ _ _ fp q) r0 h eq = case eq of
    Refl -> case sameFieldSiblings p w s fp q r0 h Refl of Refl -> Refl

-- | Preservation across a multi-step typed trace in any context @g@.
preserveStepsOpen ::
    foreach (sig :: Sig) (g :: List Entry) (a :: Expr) (b :: Expr) ->
    WfSig sig ->
    HasType sig g a r ->
    StepsTo sig g a b ->
    HasType sig g b r
preserveStepsOpen _ _ _ _ _ da StarRefl = da
preserveStepsOpen sig g a b ws da (StarStep st rest) = case stepTarget sig g a st of
    Is mid -> preserveStepsOpen sig g mid b ws (preserveOpen sig g ws a da st) rest

-- | Preservation across a multi-step typed trace.
preserveSteps ::
    foreach (sig :: Sig) (a :: Expr) (b :: Expr) ->
    WfSig sig ->
    HasType sig [] a r ->
    StepsTo sig [] a b ->
    HasType sig [] b r
preserveSteps sig a b ws = preserveStepsOpen sig [] a b ws

-- | Convert a multi-step typed trace into parallel nominal steps.
stepsParNom ::
    foreach (sig :: Sig) (g :: List Entry) (a :: Expr) (b :: Expr) ->
    StepsTo sig g a b ->
    Star (ParNom sig) (eraseE a) (eraseE b)
stepsParNom _ _ _ _ StarRefl = StarRefl
stepsParNom sig g a b (StarStep st rest) = case stepTarget sig g a st of
    Is mid -> StarStep (stepParNom sig a st) (stepsParNom sig g mid b rest)

-- | A closed literal-erasing strict field reduced to a bare literal via 'PrimFieldReduction'.
data StrippedLit sig x l where
    StrippedLit ::
        Star (PrimFieldReduction sig []) x (ELit l) ->
        StrippedLit sig x l

-- | Strip silent casts from a closed primitive expression whose erasure is @RLit l@.
stripLitBound ::
    foreach (sig :: Sig) (n :: Nat) (x :: Expr) ->
    WfSig sig ->
    LE (headCastWeight x) n ->
    HasType sig [] x (TPrim p) ->
    eraseTerm x :~: RLit l ->
    StrippedLit sig x l
stripLitBound sig n x ws bound dx eq = case progress sig ws x dx of
    Done v -> case v of
        VLit -> case eq of Refl -> StrippedLit StarRefl
        VCastR CRVLit -> case x of
            ECastR (ELit _) rco -> case dx of
                TyCastR _ _ kt -> case kt of {}
                TyCastRPrim TyLit drco -> case eq of
                    Refl -> case inferLeastRoles sig ws of
                        HasLeastRoles rt lr -> case rClosedPrimEq sig rt rco ws lr drco of
                            Refl -> StrippedLit (StarStep (FieldDropsCast drco) StarRefl)
        VMatch -> case eq of {}
        VMultOne -> case eq of {}
        VMultMany -> case eq of {}
        VMultMul -> case eq of {}
        VSize0 -> case eq of {}
        VSizeUp -> case eq of {}
        VSizeMax -> case eq of {}
        VSizeFin -> case eq of {}
        VSizeInfty -> case eq of {}
        VLam -> case eq of {}
        VLamR -> case eq of {}
        VTLam -> case eq of {}
        VCoLam -> case eq of {}
        VCoLamR -> case eq of {}
        VSizeOrdLam -> case eq of {}
        VSizeSubLam -> case eq of {}
        VDelay -> case eq of {}
        VCoerceSize eq' _ -> case dx of
            TyCoerceSize _ dsc -> case dsc of
                SSubVarEv l -> case l of {}
                SSubCast{} -> case eq' of {}
                SSubRefl _ -> case eq' of {}
                SSubTrans _ _ -> case eq' of {}
        VCon _ -> case eq of {}
        VPack _ -> case dx of {}
        VSubMult eq' _ -> case dx of
            TySubMult _ dsc -> case dsc of
                SMRefl -> case eq' of {}
                SMTrans _ _ -> case eq' of {}
        VCastR (CRVLam lv) -> case lv of
            LVLam -> case eq of {}
            LVLamR -> case eq of {}
            LVTLam -> case eq of {}
            LVCoLam -> case eq of {}
            LVCoLamR -> case eq of {}
            LVSizeOrdLam -> case eq of {}
            LVSizeSubLam -> case eq of {}
        VCastR CRVMatch -> case eq of {}
        VCastR CRVMultOne -> case eq of {}
        VCastR CRVMultMany -> case eq of {}
        VCastR CRVMultMul -> case eq of {}
        VCastR CRVSize0 -> case eq of {}
        VCastR CRVSizeUp -> case eq of {}
        VCastR CRVSizeMax -> case eq of {}
        VCastR CRVSizeFin -> case eq of {}
        VCastR CRVSizeInfty -> case eq of {}
        VCastR CRVDelay -> case eq of {}
        VCastR (CRVCoerceSize eq' _) -> case dx of
            TyCastR _ _ kt -> case kt of {}
            TyCastRPrim dv dco -> case x of
                ECastR _ rco -> case dv of
                    TyCoerceSize _ dsc -> case inferLeastRoles sig ws of
                        HasLeastRoles rt lr -> case dsc of
                            SSubVarEv l -> case l of {}
                            SSubCast{} -> case eq' of {}
                            SSubRefl _ -> case eq' of {}
                            SSubTrans _ _ -> case eq' of {}
                            SSubFun{} -> rClosedPrimNotHead sig rt (RCoSym rco) ws lr (RCSym dco) NPArr
                            SSubDelay{} -> rClosedPrimNotHead sig rt (RCoSym rco) ws lr (RCSym dco) NPDelayed
        VCastR (CRVPack _) -> case dx of
            TyCastR _ _ kt -> case kt of {}
            TyCastRPrim dv dco -> case x of
                ECastR _ rco -> case dv of
                    TyPack{} -> case inferLeastRoles sig ws of
                        HasLeastRoles rt lr -> rClosedPrimNotHead sig rt (RCoSym rco) ws lr (RCSym dco) NPExists
        VCastR (CRVSubMult eq' _) -> case dx of
            TyCastR _ _ kt -> case kt of {}
            TyCastRPrim dv dco -> case x of
                ECastR _ rco -> case dv of
                    TySubMult _ dsc -> case inferLeastRoles sig ws of
                        HasLeastRoles rt lr -> case dsc of
                            SMRefl -> case eq' of {}
                            SMTrans _ _ -> case eq' of {}
                            SMOne{} -> rClosedPrimNotHead sig rt (RCoSym rco) ws lr (RCSym dco) NPArr
                            SMArr{} -> rClosedPrimNotHead sig rt (RCoSym rco) ws lr (RCSym dco) NPArr
                            SMAll{} -> rClosedPrimNotHead sig rt (RCoSym rco) ws lr (RCSym dco) NPAll
                            SMPi{} -> rClosedPrimNotHead sig rt (RCoSym rco) ws lr (RCSym dco) NPPi
        VCastR (CRVNew _ _ _ _) -> case eq of {}
        VCastR (CRVCast _ _ _) -> case eq of {}
    Next x' st -> case eraseStepW sig x dx st of
        SimOneW rs -> case eq of Refl -> case rValueNoStep RVLit rs of {}
        SimZeroW eq' lt -> case n of
            Zero -> case notLtZero (ltLeTrans lt bound) of {}
            Succ n' -> case eq' of
                Refl -> case stripLitBound sig n' x' ws (ltSuccToLe (ltLeTrans lt bound)) (preserve sig ws x dx st) eq of
                    StrippedLit rest -> StrippedLit (StarStep (FieldReduces st) rest)

-- | Every closed expression of primitive type erasing to @RLit l@ reduces to @ELit l@ in strict fields.
stripLitCasts ::
    foreach (sig :: Sig) (x :: Expr) ->
    WfSig sig ->
    HasType sig [] x (TPrim p) ->
    eraseTerm x :~: RLit l ->
    StrippedLit sig x l
stripLitCasts sig x ws = stripLitBound sig (headCastWeight x) x ws (leRefl (headCastWeight x))

-- | Proof that every preceding strict slot in a 'FieldPath' is already a bare 'ELit'.
data FieldBare (ord :: List SlotTag) (fp :: FieldPath) where
    FBHere :: FieldBare (TagPrim : ord) (FHere rest)
    FBAfterPrim :: FieldBare ord fp -> FieldBare (TagPrim : ord) (FAfterPrim (ELit l) fp)
    FBAfterLazy :: LazySlot t -> FieldBare ord fp -> FieldBare (t : ord) (FAfterLazy x fp)
    FBAfterErased :: ErasedSlot t -> FieldBare ord fp -> FieldBare (t : ord) (FAfterErased fp)

-- | Lift a 'FieldBare' witness back to 'FieldReady'.
bareToReady :: FieldBare ord fp -> FieldReady ord fp
bareToReady FBHere = FRHere
bareToReady (FBAfterPrim rest) = FRAfterPrim Refl (bareToReady rest)
bareToReady (FBAfterLazy tag rest) = FRAfterLazy tag (bareToReady rest)
bareToReady (FBAfterErased tag rest) = FRAfterErased tag (bareToReady rest)

-- | Lift a single 'Step' at the focus of a bare 'FieldPath' into a 'FieldStep'.
bareFieldStep ::
    FieldBare ord fp ->
    Step sig g e e' ->
    FieldStep ELit (PrimFieldReduction sig g) ord (fillField fp e) (fillField fp e')
bareFieldStep FBHere st = FieldHere (FieldReduces st)
bareFieldStep (FBAfterPrim rest) st = FieldPastPrim (bareFieldStep rest st)
bareFieldStep (FBAfterLazy tag rest) st = FieldPastLazy tag (bareFieldStep rest st)
bareFieldStep (FBAfterErased tag rest) st = FieldPastErased tag (bareFieldStep rest st)

-- | Result of stripping silent casts from preceding strict fields of a constructor.
data BarePrefix sig g d j ts ord xs kos fp e0 where
    BarePrefix ::
        Is fp' ->
        FieldBare ord fp' ->
        StepsTo sig g (ECon d j ts ord xs kos (fillField fp e0)) (ECon d j ts ord xs kos (fillField fp' e0)) ->
        (foreach (h :: RTerm) -> eraseFieldCtx fp h :~: eraseFieldCtx fp' h) ->
        BarePrefix sig g d j ts ord xs kos fp e0

-- | Apply a 'PrimFieldReduction' trace at the head of a 'TagPrim' field list.
liftHeadPrim ::
    foreach (sig :: Sig) (g :: List Entry) (d :: Nat) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (x :: Expr) (y :: Expr) (rest :: List Expr) ->
    Star (PrimFieldReduction sig g) x y ->
    StepsTo sig g (ECon d j ts (TagPrim : ord) xs kos (x : rest)) (ECon d j ts (TagPrim : ord) xs kos (y : rest))
liftHeadPrim _ _ _ _ _ _ _ _ _ _ _ StarRefl = StarRefl
liftHeadPrim sig g d j ts ord xs kos x y rest (StarStep red more) = case red of
    FieldReduces st -> case stepTarget sig g x st of
        Is mid -> StarStep (SConField (FieldHere (FieldReduces st))) (liftHeadPrim sig g d j ts ord xs kos mid y rest more)
    FieldDropsCast drco -> case x of
        ECastR (ELit l) _ -> StarStep (SConField (FieldHere (FieldDropsCast drco))) (liftHeadPrim sig g d j ts ord xs kos (ELit l) y rest more)

-- | Lift constructor field steps past one leading primitive literal slot.
liftConPastPrim ::
    StepsTo sig g (ECon d j ts ord xs kos es1) (ECon d j ts ord xs kos es2) ->
    StepsTo sig g (ECon d j ts (TagPrim : ord) xs kos (ELit l : es1)) (ECon d j ts (TagPrim : ord) xs kos (ELit l : es2))
liftConPastPrim StarRefl = StarRefl
liftConPastPrim (StarStep (SConField fs) more) = StarStep (SConField (FieldPastPrim fs)) (liftConPastPrim more)

-- | Lift constructor field steps past one leading lazy field slot.
liftConPastLazy ::
    LazySlot t ->
    StepsTo sig g (ECon d j ts ord xs kos es1) (ECon d j ts ord xs kos es2) ->
    StepsTo sig g (ECon d j ts (t : ord) xs kos (x : es1)) (ECon d j ts (t : ord) xs kos (x : es2))
liftConPastLazy _ StarRefl = StarRefl
liftConPastLazy tag (StarStep (SConField fs) more) = StarStep (SConField (FieldPastLazy tag fs)) (liftConPastLazy tag more)

-- | Lift constructor field steps past one leading erased type or coercion slot.
liftConPastErased ::
    ErasedSlot t ->
    StepsTo sig g (ECon d j ts ord xs1 kos1 es1) (ECon d j ts ord xs1 kos1 es2) ->
    StepsTo sig g (ECon d j ts (t : ord) xs2 kos2 es1) (ECon d j ts (t : ord) xs2 kos2 es2)
liftConPastErased _ StarRefl = StarRefl
liftConPastErased tag (StarStep (SConField fs) more) = StarStep (SConField (FieldPastErased tag fs)) (liftConPastErased tag more)

-- | Strip silent casts from every 'FAfterPrim' field preceding the active slot in any coercion-free context.
stripFieldPrefixOpen ::
    foreach (sig :: Sig) (g :: List Entry) (d :: Nat) (j :: Nat) (ts :: List Ty) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (fp :: FieldPath) (e0 :: Expr) ->
    WfSig sig ->
    NoCoer g ->
    FieldReady (slotOrder slots) fp ->
    SlotsOk sig g slots xs kos (fillField fp e0) env ->
    BarePrefix sig g d j ts (slotOrder slots) xs kos fp e0
stripFieldPrefixOpen _ _ _ _ _ [] _ _ _ _ _ _ fr _ = case fr of {}
stripFieldPrefixOpen sig g d j ts (slot : slots) xs kos fp e0 ws nc fr ok = case slot of
    SPrimField _ -> case fp of
        FHere rest -> case fr of
            FRHere -> BarePrefix (Is (FHere rest)) FBHere StarRefl (\_ -> Refl)
        FAfterPrim x restFp -> case fr of
            FRAfterPrim eq restFr -> case ok of
                SlotsPrim dx srest -> case litVal x eq of
                    Is l -> case stripLitCastsOpen sig g x ws nc dx eq of
                        OpenStrippedLit reds ->
                            let headSteps = liftHeadPrim sig g d j ts (slotOrder slots) xs kos x (ELit l) (fillField restFp e0) reds
                             in case stripFieldPrefixOpen sig g d j ts slots xs kos restFp e0 ws nc restFr srest of
                                    BarePrefix (Is fp') fb' tailSteps eqTail ->
                                        let allSteps = starTrans headSteps (liftConPastPrim tailSteps)
                                         in case eq of
                                                Refl ->
                                                    BarePrefix
                                                        (Is (FAfterPrim (ELit l) fp'))
                                                        (FBAfterPrim fb')
                                                        allSteps
                                                        (\h -> case eqTail h of Refl -> Refl)
        FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> case l of {}
        FAfterErased _ -> case fr of FRAfterErased e' _ -> case e' of {}
    SField _ _ -> case fp of
        FAfterLazy x restFp -> case fr of
            FRAfterLazy tag restFr -> case ok of
                SlotsField _ srest -> case stripFieldPrefixOpen sig g d j ts slots xs kos restFp e0 ws nc restFr srest of
                    BarePrefix (Is fp') fb' tailSteps eqTail ->
                        BarePrefix
                            (Is (FAfterLazy x fp'))
                            (FBAfterLazy tag fb')
                            (liftConPastLazy tag tailSteps)
                            (\h -> case eqTail h of Refl -> Refl)
        FAfterErased _ -> case fr of FRAfterErased e' _ -> disjointFields e' LazyTm
        FHere _ -> case fr of {}
        FAfterPrim _ _ -> case fr of {}
    SEx k -> case k of
        KType -> case fp of
            FAfterErased restFp -> case fr of
                FRAfterErased tag restFr -> case ok of
                    SlotsEx _ srest -> case xs of
                        _ : xs' -> case stripFieldPrefixOpen sig g d j ts slots xs' kos restFp e0 ws nc restFr srest of
                            BarePrefix (Is fp') fb' tailSteps eqTail ->
                                BarePrefix (Is (FAfterErased fp')) (FBAfterErased tag fb') (liftConPastErased tag tailSteps) eqTail
            FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseTy l
            FHere _ -> case fr of {}
            FAfterPrim _ _ -> case fr of {}
        KUnboxed _ -> case fp of
            FAfterErased restFp -> case fr of
                FRAfterErased tag restFr -> case ok of
                    SlotsEx _ srest -> case xs of
                        _ : xs' -> case stripFieldPrefixOpen sig g d j ts slots xs' kos restFp e0 ws nc restFr srest of
                            BarePrefix (Is fp') fb' tailSteps eqTail ->
                                BarePrefix (Is (FAfterErased fp')) (FBAfterErased tag fb') (liftConPastErased tag tailSteps) eqTail
            FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseTy l
            FHere _ -> case fr of {}
            FAfterPrim _ _ -> case fr of {}
        KTy _ -> case fp of
            FAfterErased restFp -> case fr of
                FRAfterErased tag restFr -> case ok of
                    SlotsEx _ srest -> case xs of
                        _ : xs' -> case stripFieldPrefixOpen sig g d j ts slots xs' kos restFp e0 ws nc restFr srest of
                            BarePrefix (Is fp') fb' tailSteps eqTail ->
                                BarePrefix (Is (FAfterErased fp')) (FBAfterErased tag fb') (liftConPastErased tag tailSteps) eqTail
            FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseTyK l
            FHere _ -> case fr of {}
            FAfterPrim _ _ -> case fr of {}
        KFun _ _ _ -> case fp of
            FAfterErased restFp -> case fr of
                FRAfterErased tag restFr -> case ok of
                    SlotsEx _ srest -> case xs of
                        _ : xs' -> case stripFieldPrefixOpen sig g d j ts slots xs' kos restFp e0 ws nc restFr srest of
                            BarePrefix (Is fp') fb' tailSteps eqTail ->
                                BarePrefix (Is (FAfterErased fp')) (FBAfterErased tag fb') (liftConPastErased tag tailSteps) eqTail
            FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseTyArr l
            FHere _ -> case fr of {}
            FAfterPrim _ _ -> case fr of {}
        KCoFun _ _ _ -> case fp of
            FAfterErased restFp -> case fr of
                FRAfterErased tag restFr -> case ok of
                    SlotsEx _ srest -> case xs of
                        _ : xs' -> case stripFieldPrefixOpen sig g d j ts slots xs' kos restFp e0 ws nc restFr srest of
                            BarePrefix (Is fp') fb' tailSteps eqTail ->
                                BarePrefix (Is (FAfterErased fp')) (FBAfterErased tag fb') (liftConPastErased tag tailSteps) eqTail
            FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseTyArr l
            FHere _ -> case fr of {}
            FAfterPrim _ _ -> case fr of {}
    SEq _ -> case fp of
        FAfterErased restFp -> case fr of
            FRAfterErased tag restFr -> case ok of
                SlotsEq _ srest -> case kos of
                    _ : kos' -> case stripFieldPrefixOpen sig g d j ts slots xs kos' restFp e0 ws nc restFr srest of
                        BarePrefix (Is fp') fb' tailSteps eqTail ->
                            BarePrefix (Is (FAfterErased fp')) (FBAfterErased tag fb') (liftConPastErased tag tailSteps) eqTail
        FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseCo l
        FHere _ -> case fr of {}
        FAfterPrim _ _ -> case fr of {}
    SEqR _ -> case fp of
        FAfterErased restFp -> case fr of
            FRAfterErased tag restFr -> case ok of
                SlotsEqR _ srest -> case kos of
                    _ : kos' -> case stripFieldPrefixOpen sig g d j ts slots xs kos' restFp e0 ws nc restFr srest of
                        BarePrefix (Is fp') fb' tailSteps eqTail ->
                            BarePrefix (Is (FAfterErased fp')) (FBAfterErased tag fb') (liftConPastErased tag tailSteps) eqTail
        FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseCo l
        FHere _ -> case fr of {}
        FAfterPrim _ _ -> case fr of {}
    SSizeOrd _ _ _ _ -> case fp of
        FAfterErased restFp -> case fr of
            FRAfterErased tag restFr -> case ok of
                SlotsSizeOrd _ srest -> case kos of
                    _ : kos' -> case stripFieldPrefixOpen sig g d j ts slots xs kos' restFp e0 ws nc restFr srest of
                        BarePrefix (Is fp') fb' tailSteps eqTail ->
                            BarePrefix (Is (FAfterErased fp')) (FBAfterErased tag fb') (liftConPastErased tag tailSteps) eqTail
        FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseCo l
        FHere _ -> case fr of {}
        FAfterPrim _ _ -> case fr of {}
  where
    litVal :: foreach (y :: Expr) -> eraseTerm y :~: RLit l -> Is l
    litVal y eq = goLit (eraseTerm y) eq

    goLit :: foreach (r :: RTerm) -> r :~: RLit l -> Is l
    goLit (RLit l) Refl = Is l
    goLit (RVar _) eq = case eq of {}
    goLit (RLam _) eq = case eq of {}
    goLit (RApp _ _) eq = case eq of {}
    goLit (RBox _) eq = case eq of {}
    goLit (RUnbox _) eq = case eq of {}
    goLit (RCoLam _) eq = case eq of {}
    goLit (RCoApp _) eq = case eq of {}
    goLit (RCon _ _ _ _) eq = case eq of {}
    goLit (RCase _ _) eq = case eq of {}
    goLit (RCaseR _ _) eq = case eq of {}
    goLit (RCaseLit _ _ _ _) eq = case eq of {}
    goLit (RLet _ _) eq = case eq of {}
    goLit (RFix _) eq = case eq of {}
    goLit RAbsurd eq = case eq of {}

-- | Result of lifting one or more focus steps through a 'Context'.
data LiftedStep sig g q e e' where
    LiftedStep ::
        Is q' ->
        CtxReady q' ->
        StepsTo sig g (fill q e) (fill q' e') ->
        (foreach (h :: RTerm) -> eraseCtx q h :~: eraseCtx q' h) ->
        LiftedStep sig g q e e'

-- | Result of lifting one or more focus steps through a non-cast 'Context'.
data LiftedNonCast sig g q e e' where
    LiftedNonCast ::
        Is q' ->
        CtxReady q' ->
        NonCastSteps sig g (fill q e) (fill q' e') ->
        (foreach (h :: RTerm) -> eraseCtx q h :~: eraseCtx q' h) ->
        LiftedNonCast sig g q e e'

-- | Convert a 'NonCastSteps' trace into a plain 'StepsTo' trace.
ncsToSteps :: NonCastSteps sig g a b -> StepsTo sig g a b
ncsToSteps NCSRefl = StarRefl
ncsToSteps (NCSStep _ st rest) = StarStep st (ncsToSteps rest)

-- | Concatenate two 'NonCastSteps' traces.
ncsTrans :: NonCastSteps sig g a b -> NonCastSteps sig g b c -> NonCastSteps sig g a c
ncsTrans NCSRefl rest = rest
ncsTrans (NCSStep eq st more) rest = NCSStep eq st (ncsTrans more rest)

-- | Wrap every non-cast step of a trace in a nominal cast via 'SCastCong'.
liftCastNonCast :: foreach (co :: Co) -> NonCastSteps sig g a b -> StepsTo sig g (ECast a co) (ECast b co)
liftCastNonCast _ NCSRefl = StarRefl
liftCastNonCast co (NCSStep eq st rest) = StarStep (SCastCong eq st) (liftCastNonCast co rest)

-- | Wrap every non-cast step of a trace in a representational cast via 'SCastRCong'.
liftCastRNonCast :: foreach (rco :: RCo) -> NonCastSteps sig g a b -> StepsTo sig g (ECastR a rco) (ECastR b rco)
liftCastRNonCast _ NCSRefl = StarRefl
liftCastRNonCast rco (NCSStep eq st rest) = StarStep (SCastRCong eq st) (liftCastRNonCast rco rest)

-- | Every step from a constructor expression stays a constructor expression ('SConField').
conStepsNonCast ::
    StepsTo sig g (ECon d j ts ord xs kos es1) (ECon d j ts ord xs kos es2) ->
    NonCastSteps sig g (ECon d j ts ord xs kos es1) (ECon d j ts ord xs kos es2)
conStepsNonCast StarRefl = NCSRefl
conStepsNonCast (StarStep st@(SConField _) rest) = NCSStep Refl st (conStepsNonCast rest)

-- | Apply a list of sub-multiplicity coercions from left to right.
applySubMults :: List SubMultCo -> Expr -> Expr
applySubMults [] x = x
applySubMults (c : cs) x = applySubMults cs (ESubMult x c)

-- | Outcome of normalizing the outer non-atomic sub-multiplicity wrappers of @ESubMult x sc@.
data TopSubMult sig g x sc r where
    TopSubMultNone ::
        HasType sig g x r ->
        NonCastSteps sig g (ESubMult x sc) x ->
        TopSubMult sig g x sc r
    TopSubMultAtom ::
        Is cs ->
        Is scAtom ->
        isAtomSubMult scAtom :~: True ->
        HasType sig g (ESubMult (applySubMults cs x) scAtom) r ->
        NonCastSteps sig g (ESubMult x sc) (ESubMult (applySubMults cs x) scAtom) ->
        TopSubMult sig g x sc r

-- | Reduce outer 'SMCoRefl'/'SMCoTrans' wrappers until none remain or an atomic coercion is outermost.
stripTopSubMult ::
    foreach (sig :: Sig) (g :: List Entry) (x :: Expr) (sc :: SubMultCo) ->
    HasType sig g (ESubMult x sc) r ->
    TopSubMult sig g x sc r
stripTopSubMult _ _ _ (SMCoRefl _) (TySubMult dx SMRefl) = TopSubMultNone dx (NCSStep Refl SSubMultRefl NCSRefl)
stripTopSubMult _ _ _ sc@(SMCoOne _ _ _ _ _) d = TopSubMultAtom (Is []) (Is sc) Refl d NCSRefl
stripTopSubMult _ _ _ sc@(SMCoArr _ _ _ _ _) d = TopSubMultAtom (Is []) (Is sc) Refl d NCSRefl
stripTopSubMult _ _ _ sc@(SMCoAll _ _ _ _) d = TopSubMultAtom (Is []) (Is sc) Refl d NCSRefl
stripTopSubMult _ _ _ sc@(SMCoPi _ _ _ _ _) d = TopSubMultAtom (Is []) (Is sc) Refl d NCSRefl
stripTopSubMult sig g x (SMCoTrans c1 c2) (TySubMult dx (SMTrans dc1 dc2)) =
    case stripTopSubMult sig g (ESubMult x c1) c2 (TySubMult (TySubMult dx dc1) dc2) of
        TopSubMultNone d1 ncs2 -> case stripTopSubMult sig g x c1 d1 of
            TopSubMultNone dx' ncs1 -> TopSubMultNone dx' (NCSStep Refl SSubMultTrans (ncsTrans ncs2 ncs1))
            TopSubMultAtom cs scAtom eqAtom dAtom ncs1 -> TopSubMultAtom cs scAtom eqAtom dAtom (NCSStep Refl SSubMultTrans (ncsTrans ncs2 ncs1))
        TopSubMultAtom (Is cs2) scAtom eqAtom dAtom ncs2 ->
            TopSubMultAtom (Is (c1 : cs2)) scAtom eqAtom dAtom (NCSStep Refl SSubMultTrans ncs2)

-- | Result of lifting focus steps starting from an arbitrary expression @a@ whose erasure matches @qStart@.
data LiftedExprSteps sig g qStart a e' where
    LiftedExprSteps ::
        Is q' ->
        CtxReady q' ->
        StepsTo sig g a (fill q' e') ->
        (foreach (h :: RTerm) -> eraseCtx qStart h :~: eraseCtx q' h) ->
        LiftedExprSteps sig g qStart a e'

-- | Wrap every step of a trace in an atomic sub-multiplicity cast via 'SSubMultCong'.
liftSubMultAtomSteps ::
    foreach (sc :: SubMultCo) ->
    isAtomSubMult sc :~: True ->
    StepsTo sig g a b ->
    NonCastSteps sig g (ESubMult a sc) (ESubMult b sc)
liftSubMultAtomSteps _ _ StarRefl = NCSRefl
liftSubMultAtomSteps sc eq (StarStep st rest) = NCSStep Refl (SSubMultCong eq st) (liftSubMultAtomSteps sc eq rest)

-- | Lift a focus-step trace through one arbitrary 'SubMultCo' wrapper.
liftStepsSubMult ::
    foreach (sc :: SubMultCo) ->
    LiftedExprSteps sig g qStart a e' ->
    LiftedExprSteps sig g qStart (ESubMult a sc) e'
liftStepsSubMult (SMCoRefl _) (LiftedExprSteps q' rq' ss eq) =
    LiftedExprSteps q' rq' (StarStep SSubMultRefl ss) eq
liftStepsSubMult (SMCoTrans c1 c2) l =
    case liftStepsSubMult c2 (liftStepsSubMult c1 l) of
        LiftedExprSteps q' rq' ss eq -> LiftedExprSteps q' rq' (StarStep SSubMultTrans ss) eq
liftStepsSubMult sc@(SMCoOne _ _ _ _ _) (LiftedExprSteps (Is q') rq' ss eq) =
    LiftedExprSteps (Is (SubMult q' sc)) (CRSubMult rq') (ncsToSteps (liftSubMultAtomSteps sc Refl ss)) eq
liftStepsSubMult sc@(SMCoArr _ _ _ _ _) (LiftedExprSteps (Is q') rq' ss eq) =
    LiftedExprSteps (Is (SubMult q' sc)) (CRSubMult rq') (ncsToSteps (liftSubMultAtomSteps sc Refl ss)) eq
liftStepsSubMult sc@(SMCoAll _ _ _ _) (LiftedExprSteps (Is q') rq' ss eq) =
    LiftedExprSteps (Is (SubMult q' sc)) (CRSubMult rq') (ncsToSteps (liftSubMultAtomSteps sc Refl ss)) eq
liftStepsSubMult sc@(SMCoPi _ _ _ _ _) (LiftedExprSteps (Is q') rq' ss eq) =
    LiftedExprSteps (Is (SubMult q' sc)) (CRSubMult rq') (ncsToSteps (liftSubMultAtomSteps sc Refl ss)) eq

-- | Lift a focus-step trace through a left-nested list of 'SubMultCo' wrappers.
liftStepsSubMults ::
    foreach (cs :: List SubMultCo) ->
    LiftedExprSteps sig g qStart a e' ->
    LiftedExprSteps sig g qStart (applySubMults cs a) e'
liftStepsSubMults [] l = l
liftStepsSubMults (c : cs) l = liftStepsSubMults cs (liftStepsSubMult c l)

-- | Wrap every step of a trace in an atomic size-subtyping cast via 'SCoerceSizeCong'.
liftCoerceSizeAtomSteps ::
    foreach (sc :: SizeSubEv) ->
    isAtomSizeSub sc :~: True ->
    StepsTo sig g a b ->
    NonCastSteps sig g (ECoerceSize a sc) (ECoerceSize b sc)
liftCoerceSizeAtomSteps _ _ StarRefl = NCSRefl
liftCoerceSizeAtomSteps sc eq (StarStep st rest) = NCSStep Refl (SCoerceSizeCong eq st) (liftCoerceSizeAtomSteps sc eq rest)

-- | Fuel bound for reducing a 'SizeSubEv' wrapper during step lifting.
sizeSubFuel :: SizeSubEv -> Nat
sizeSubFuel (SSubVar _) = Zero
sizeSubFuel (SubRefl _) = Succ Zero
sizeSubFuel (SubFun _ _ _ _ _) = Succ Zero
sizeSubFuel (SubDelay _ _ _ _ _ _ _) = Succ Zero
sizeSubFuel (SubCast sc _) = Succ (Succ (Succ (sizeSubFuel sc)))
sizeSubFuel (SubTrans s1 s2) = Succ (Succ (plus (sizeSubFuel s1) (sizeSubFuel s2)))

-- | Fuel bound for lifting a single focus step through any 'Context'.
ctxFuel :: Context -> Nat
ctxFuel Hole = Zero
ctxFuel (CtxIntAddLeft _ q _) = Succ (ctxFuel q)
ctxFuel (CtxIntAddRight _ _ q) = Succ (ctxFuel q)
ctxFuel (Fun q _) = Succ (ctxFuel q)
ctxFuel (CtxTApp q _) = Succ (ctxFuel q)
ctxFuel (CtxCoApp q _) = Succ (ctxFuel q)
ctxFuel (CtxCoAppR q _) = Succ (ctxFuel q)
ctxFuel (CtxSizeOrdApp q _) = Succ (ctxFuel q)
ctxFuel (CtxSizeSubApp q _) = Succ (ctxFuel q)
ctxFuel (CtxForce _ _ q) = Succ (ctxFuel q)
ctxFuel (Cast q _) = Succ (ctxFuel q)
ctxFuel (CastR q _) = Succ (ctxFuel q)
ctxFuel (SubMult q _) = Succ (ctxFuel q)
ctxFuel (CoerceSize q sc) = Succ (plus (sizeSubFuel sc) (ctxFuel q))
ctxFuel (Pack _ _ q) = Succ (ctxFuel q)
ctxFuel (PrivateField _ _ q) = Succ (ctxFuel q)
ctxFuel (ObservedField _ q _) = Succ (ctxFuel q)
ctxFuel (ObservedCase _ _ q _ _) = Succ (ctxFuel q)
ctxFuel (UnpackNested _ q _ _) = Succ (ctxFuel q)
ctxFuel (UnpackCase _ q _ _) = Succ (ctxFuel q)
ctxFuel (Match q _ _ _) = Succ (ctxFuel q)
ctxFuel (CaseLit q _ _ _ _) = Succ (ctxFuel q)
ctxFuel (Case _ q _ _) = Succ (ctxFuel q)
ctxFuel (CaseR _ _ q _ _ _) = Succ (ctxFuel q)
ctxFuel (ConField _ _ _ _ _ _ _ q) = Succ (ctxFuel q)

-- | Arithmetic rearrangement proving 'SCoerceSizeTrans' strictly decreases 'ctxFuel'.
transFuelEq ::
    foreach (a :: Nat) (b :: Nat) (c :: Nat) ->
    plus b (Succ (plus a c)) :~: Succ (plus (plus a b) c)
transFuelEq a b c = case plusSucc b (plus a c) of
    Refl -> case plusAssoc b a c of
        Refl -> case plusComm b a of
            Refl -> Refl

-- | Whether a 'Context' has an outer 'Cast', 'CastR', 'SubMult', or 'CoerceSize' frame.
isCastCtx :: Context -> Bool
isCastCtx (Cast _ _) = True
isCastCtx (CastR _ _) = True
isCastCtx (SubMult _ _) = True
isCastCtx (CoerceSize _ _) = True
isCastCtx _ = False

-- | View a 'Context' as an outer nominal cast, representational cast, sub-multiplicity cast, size-subtyping cast, or non-cast frame.
type CtxCastView :: Context -> Type
data CtxCastView q where
    CtxNomCast :: foreach (q0 :: Context) (c :: Co) -> CtxCastView (Cast q0 c)
    CtxRepCast :: foreach (q0 :: Context) (r :: RCo) -> CtxCastView (CastR q0 r)
    CtxSubMult :: foreach (q0 :: Context) (sc :: SubMultCo) -> CtxCastView (SubMult q0 sc)
    CtxCoerceSize :: foreach (q0 :: Context) (sc :: SizeSubEv) -> CtxCastView (CoerceSize q0 sc)
    CtxNotCast :: isCastCtx q :~: False -> CtxCastView q

-- | Classify the outer frame of a 'Context' as a cast or non-cast.
ctxCastView :: foreach (q :: Context) -> CtxCastView q
ctxCastView (Cast q0 c) = CtxNomCast q0 c
ctxCastView (CastR q0 r) = CtxRepCast q0 r
ctxCastView (SubMult q0 sc) = CtxSubMult q0 sc
ctxCastView (CoerceSize q0 sc) = CtxCoerceSize q0 sc
ctxCastView Hole = CtxNotCast Refl
ctxCastView (CtxIntAddLeft _ _ _) = CtxNotCast Refl
ctxCastView (CtxIntAddRight _ _ _) = CtxNotCast Refl
ctxCastView (Fun _ _) = CtxNotCast Refl
ctxCastView (CtxTApp _ _) = CtxNotCast Refl
ctxCastView (CtxCoApp _ _) = CtxNotCast Refl
ctxCastView (CtxCoAppR _ _) = CtxNotCast Refl
ctxCastView (CtxSizeOrdApp _ _) = CtxNotCast Refl
ctxCastView (CtxSizeSubApp _ _) = CtxNotCast Refl
ctxCastView (CtxForce _ _ _) = CtxNotCast Refl
ctxCastView (Pack _ _ _) = CtxNotCast Refl
ctxCastView (PrivateField _ _ _) = CtxNotCast Refl
ctxCastView (ObservedField _ _ _) = CtxNotCast Refl
ctxCastView (ObservedCase _ _ _ _ _) = CtxNotCast Refl
ctxCastView (UnpackNested _ _ _ _) = CtxNotCast Refl
ctxCastView (UnpackCase _ _ _ _) = CtxNotCast Refl
ctxCastView (Match _ _ _ _) = CtxNotCast Refl
ctxCastView (CaseLit _ _ _ _ _) = CtxNotCast Refl
ctxCastView (Case _ _ _ _) = CtxNotCast Refl
ctxCastView (CaseR _ _ _ _ _ _) = CtxNotCast Refl
ctxCastView (ConField _ _ _ _ _ _ _ _) = CtxNotCast Refl

-- | First-order congruence wrapper for the non-cast non-modifying evaluation frames.
data Wrap
    = WFun Expr
    | WIntAddLeft IntWidth Expr
    | WIntAddRight IntWidth Signed
    | WTApp Ty
    | WCoApp Co
    | WCoAppR RCo
    | WSizeOrdApp SizeOrdEv
    | WSizeSubApp SizeSubEv
    | WForce Ty SizeOrdEv
    | WPack Ty Ty
    | WPrivateField Ty Expr
    | WObservedField Ty Expr
    | WObservedCase Ty Expr Ty (List Expr)
    | WUnpackNested Ty Ty (List Expr)
    | WUnpackCase Ty Ty (List Expr)
    | WMatch Ty Expr Expr
    | WCaseLit Ty (List PrimLit) (List Expr) Expr
    | WCase Ty Ty (List Expr)

applyWrap :: Wrap -> Expr -> Expr
applyWrap (WIntAddLeft w b) e = EIntAdd w e b
applyWrap (WIntAddRight w n) e = EIntAdd w (ELit (LInt n)) e
applyWrap (WFun arg) x = EApp x arg
applyWrap (WTApp t) x = ETApp x t
applyWrap (WCoApp co) x = ECoApp x co
applyWrap (WCoAppR rco) x = ECoAppR x rco
applyWrap (WSizeOrdApp ev) x = ESizeOrdApp x ev
applyWrap (WSizeSubApp ev) x = ESizeSubApp x ev
applyWrap (WForce j ev) x = EForce j ev x
applyWrap (WPack s w) x = EPack s w x
applyWrap (WPrivateField s orig) x = EPrivateField s orig x
applyWrap (WObservedField s end) x = EObservedField s x end
applyWrap (WObservedCase s orig r arms) x = EObservedCase s orig x r arms
applyWrap (WUnpackNested s r arms) x = EUnpackNested s x r arms
applyWrap (WUnpackCase s r arms) x = EUnpackCase s x r arms
applyWrap (WMatch r m u) x = ECaseMatch x r m u
applyWrap (WCaseLit r ks arms def) x = ECaseLit x r ks arms def
applyWrap (WCase qm r arms) x = ECase qm x r arms

liftWrapNonCast ::
    forall sig g a b.
    foreach (w :: Wrap) ->
    StepsTo sig g a b ->
    NonCastSteps sig g (applyWrap w a) (applyWrap w b)
liftWrapNonCast _ StarRefl = NCSRefl
liftWrapNonCast w (StarStep st rest) = case liftWrapStep w st of
    WrappedStep eq st' -> NCSStep eq st' (liftWrapNonCast w rest)

data WrappedStep sig g w a b where
    WrappedStep :: isCast (applyWrap w a) :~: False -> Step sig g (applyWrap w a) (applyWrap w b) -> WrappedStep sig g w a b

liftWrapStep :: foreach (w :: Wrap) -> Step sig g a b -> WrappedStep sig g w a b
liftWrapStep (WIntAddLeft _ _) st = WrappedStep Refl (SIntAddLeft (FieldReduces st))
liftWrapStep (WIntAddRight _ _) st = WrappedStep Refl (SIntAddRight (FieldReduces st))
liftWrapStep (WFun _) st = WrappedStep Refl (SAppL st)
liftWrapStep (WTApp _) st = WrappedStep Refl (STAppL st)
liftWrapStep (WCoApp _) st = WrappedStep Refl (SCoAppL st)
liftWrapStep (WCoAppR _) st = WrappedStep Refl (SCoAppLR st)
liftWrapStep (WSizeOrdApp _) st = WrappedStep Refl (SSizeOrdAppL st)
liftWrapStep (WSizeSubApp _) st = WrappedStep Refl (SSizeSubAppL st)
liftWrapStep (WForce _ _) st = WrappedStep Refl (SForceCong st)
liftWrapStep (WPack _ _) st = WrappedStep Refl (SPackCong st)
liftWrapStep (WPrivateField _ _) st = WrappedStep Refl (SSuspendScrut st)
liftWrapStep (WObservedField _ _) st = WrappedStep Refl (SObservedFieldScrut st)
liftWrapStep (WObservedCase _ _ _ _) st = WrappedStep Refl (SObservedScrut st)
liftWrapStep (WUnpackNested _ _ _) st = WrappedStep Refl (SNestedScrut st)
liftWrapStep (WUnpackCase _ _ _) st = WrappedStep Refl (SOpenCaseScrut st)
liftWrapStep (WMatch _ _ _) st = WrappedStep Refl (SCaseMatchScrut st)
liftWrapStep (WCaseLit _ _ _ _) st = WrappedStep Refl (SCaseLitScrut st)
liftWrapStep (WCase _ _ _) st = WrappedStep Refl (SCaseScrut st)

-- | Expose the first literal before stepping the second addend.
liftIntAddPrefix ::
    Star (PrimFieldReduction sig g) a a' ->
    NonCastSteps sig g (EIntAdd w a b) (EIntAdd w a' b)
liftIntAddPrefix StarRefl = NCSRefl
liftIntAddPrefix (StarStep s rest) = NCSStep Refl (SIntAddLeft s) (liftIntAddPrefix rest)

-- | Lift a single non-cast focus step through a non-cast 'Context', preserving the non-cast invariant.
liftNonCastSingle ::
    foreach (sig :: Sig) (g :: List Entry) (fuel :: Nat) (q :: Context) (e :: Expr) (e' :: Expr) ->
    WfSig sig ->
    NoCoer g ->
    LE (ctxFuel q) fuel ->
    CtxReady q ->
    HasType sig g (fill q e) r ->
    isCastCtx q :~: False ->
    isCast e :~: False ->
    Step sig g e e' ->
    LiftedNonCast sig g q e e'
liftNonCastSingle _ _ _ Hole _ _ _ _ _ CRHole _ _ eqNotCast st = LiftedNonCast (Is Hole) CRHole (NCSStep eqNotCast st NCSRefl) (\_ -> Refl)
liftNonCastSingle sig g fuel (CtxIntAddLeft w q b) e e' ws nc bound (CRIntAddLeft rq) (TyIntAdd da _) _ eqNotCast st = case fuel of
    Zero -> case bound of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc bound) rq da eqNotCast st of
        LiftedStep (Is q') rq' ss eq ->
            LiftedNonCast (Is (CtxIntAddLeft w q' b)) (CRIntAddLeft rq') (liftWrapNonCast (WIntAddLeft w b) ss) (\h -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (CtxIntAddRight w a q) e e' ws nc bound (CRIntAddRight (Is n) eqA rq) (TyIntAdd da db) _ eqNotCast st = case fuel of
    Zero -> case bound of {}
    Succ fuel' -> case stripLitCastsOpen sig g a ws nc da eqA of
        OpenStrippedLit pre -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc bound) rq db eqNotCast st of
            LiftedStep (Is q') rq' ss eq ->
                LiftedNonCast
                    (Is (CtxIntAddRight w (ELit (LInt n)) q'))
                    (CRIntAddRight (Is n) Refl rq')
                    (ncsTrans (liftIntAddPrefix pre) (liftWrapNonCast (WIntAddRight w n) ss))
                    (\h -> case eqA of Refl -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (Fun q arg) e e' ws nc b (CRFun rq) d _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case d of
        TyApp df _ -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
            LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (Fun q' arg)) (CRFun rq') (liftWrapNonCast (WFun arg) ss) (\h -> case eq h of Refl -> Refl)
        TyAppR df _ -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
            LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (Fun q' arg)) (CRFun rq') (liftWrapNonCast (WFun arg) ss) (\h -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (CtxTApp q t) e e' ws nc b (CRTApp rq) (TyTApp df _) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
        LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (CtxTApp q' t)) (CRTApp rq') (liftWrapNonCast (WTApp t) ss) (\h -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (CtxCoApp q co) e e' ws nc b (CRCoApp rq) (TyCoApp df _) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
        LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (CtxCoApp q' co)) (CRCoApp rq') (liftWrapNonCast (WCoApp co) ss) (\h -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (CtxCoAppR q rco) e e' ws nc b (CRCoAppR rq) (TyCoAppR df _) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
        LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (CtxCoAppR q' rco)) (CRCoAppR rq') (liftWrapNonCast (WCoAppR rco) ss) (\h -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (CtxSizeOrdApp q ev) e e' ws nc b (CRSizeOrdApp rq) (TySizeOrdApp df _) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
        LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (CtxSizeOrdApp q' ev)) (CRSizeOrdApp rq') (liftWrapNonCast (WSizeOrdApp ev) ss) (\h -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (CtxSizeSubApp q ev) e e' ws nc b (CRSizeSubApp rq) (TySizeSubApp df _) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
        LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (CtxSizeSubApp q' ev)) (CRSizeSubApp rq') (liftWrapNonCast (WSizeSubApp ev) ss) (\h -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (CtxForce j ev q) e e' ws nc b (CRForce rq) (TyForce df _ _) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
        LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (CtxForce j ev q')) (CRForce rq') (liftWrapNonCast (WForce j ev) ss) (\h -> case eq h of Refl -> Refl)
liftNonCastSingle _ _ _ (Cast _ _) _ _ _ _ _ _ _ eqCtx _ _ = case eqCtx of {}
liftNonCastSingle _ _ _ (CastR _ _) _ _ _ _ _ _ _ eqCtx _ _ = case eqCtx of {}
liftNonCastSingle _ _ _ (SubMult _ _) _ _ _ _ _ _ _ eqCtx _ _ = case eqCtx of {}
liftNonCastSingle _ _ _ (CoerceSize _ _) _ _ _ _ _ _ _ eqCtx _ _ = case eqCtx of {}
liftNonCastSingle sig g fuel (Pack s w q) e e' ws nc b (CRPack rq) (TyPack _ _ df) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
        LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (Pack s w q')) (CRPack rq') (liftWrapNonCast (WPack s w) ss) eq
liftNonCastSingle sig g fuel (PrivateField s orig q) e e' ws nc b (CRPrivateField rq) (TyPrivateField _ _ _ df _) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
        LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (PrivateField s orig q')) (CRPrivateField rq') (liftWrapNonCast (WPrivateField s orig) ss) eq
liftNonCastSingle sig g fuel (ObservedField s q end) e e' ws nc b (CRObservedField rq) (TyObservedField _ df _ _) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
        LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (ObservedField s q' end)) (CRObservedField rq') (liftWrapNonCast (WObservedField s end) ss) eq
liftNonCastSingle sig g fuel (ObservedCase s orig q r arms) e e' ws nc b (CRObservedCase rq) (TyObservedCase _ _ _ _ df _ _ _ _ _) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
        LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (ObservedCase s orig q' r arms)) (CRObservedCase rq') (liftWrapNonCast (WObservedCase s orig r arms) ss) (\h -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (UnpackNested s q r arms) e e' ws nc b (CRUnpackNested rq) (TyUnpackNested _ _ _ df _ _ _ _) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
        LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (UnpackNested s q' r arms)) (CRUnpackNested rq') (liftWrapNonCast (WUnpackNested s r arms) ss) (\h -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (UnpackCase s q r arms) e e' ws nc b (CRUnpackCase rq) (TyUnpackCase _ _ _ df _ _ _ _) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
        LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (UnpackCase s q' r arms)) (CRUnpackCase rq') (liftWrapNonCast (WUnpackCase s r arms) ss) (\h -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (Match q r m u) e e' ws nc b (CRMatch rq) (TyCaseMatch df _ _ _) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
        LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (Match q' r m u)) (CRMatch rq') (liftWrapNonCast (WMatch r m u) ss) (\h -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (CaseLit q r ks arms def) e e' ws nc b (CRCaseLit rq) (TyCaseLit df _ _ _ _) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
        LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (CaseLit q' r ks arms def)) (CRCaseLit rq') (liftWrapNonCast (WCaseLit r ks arms def) ss) (\h -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (Case qm q r arms) e e' ws nc b (CRCase rq) (TyCase _ df _ _ _ _) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
        LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (Case qm q' r arms)) (CRCase rq') (liftWrapNonCast (WCase qm r arms) ss) (\h -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (CaseR qm i q co r arms) e e' ws nc b (CRCaseR rq) (TyCaseR _ df _ _ _ _ _ _) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
        LiftedStep (Is q') rq' ss eq -> case liftCaseRSteps sig g qm i (fill q e) (fill q' e') co r arms ss of
            CaseRSteps (Is co') css -> LiftedNonCast (Is (CaseR qm i q' co' r arms)) (CRCaseR rq') css (\h -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (ConField d j ts _ xs kos fp q) e e' ws nc b (CRConField fr rq) (TyCon ld lc _ ok) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case algConsVal sig ld of
        Is cs -> case lookupVal cs lc of
            Is (MkCon slots) -> case fieldTyping sig slots fp (fill q e) fr ok of
                FieldTyped dq -> case stripFieldPrefixOpen sig g d j ts slots xs kos fp (fill q e) ws nc fr ok of
                    BarePrefix (Is fp') fb' preSteps eqPre -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq dq eqNotCast st of
                        LiftedStep (Is q') rq' subSteps eqSub ->
                            let focusSteps = liftBareSteps d j ts (slotOrder slots) xs kos fp' fb' subSteps
                             in LiftedNonCast
                                    (Is (ConField d j ts (slotOrder slots) xs kos fp' q'))
                                    (CRConField (bareToReady fb') rq')
                                    (ncsTrans (conStepsNonCast preSteps) focusSteps)
                                    (\h -> case eqPre (eraseCtx q h) of Refl -> case eqSub h of Refl -> Refl)

-- | Fuse stacked cast frames under a nominal 'Cast' frame before lifting the focus step.
fuseCastBound ::
    foreach (sig :: Sig) (g :: List Entry) (fuel :: Nat) (q :: Context) (co :: Co) (e :: Expr) (e' :: Expr) ->
    WfSig sig ->
    NoCoer g ->
    LE (ctxFuel q) fuel ->
    CtxReady q ->
    HasType sig g (ECast (fill q e) co) r ->
    isCast e :~: False ->
    Step sig g e e' ->
    LiftedStep sig g (Cast q co) e e'
fuseCastBound sig g fuel q c2 e e' ws nc b rq d eqNotCast st = case ctxCastView q of
    CtxNotCast eqCtx -> case d of
        TyCast dq _ _ -> case liftNonCastSingle sig g fuel q e e' ws nc b rq dq eqCtx eqNotCast st of
            LiftedNonCast (Is q') rq' ncs eq -> LiftedStep (Is (Cast q' c2)) (CRCast rq') (liftCastNonCast c2 ncs) eq
        TyCastPrim dq _ -> case liftNonCastSingle sig g fuel q e e' ws nc b rq dq eqCtx eqNotCast st of
            LiftedNonCast (Is q') rq' ncs eq -> LiftedStep (Is (Cast q' c2)) (CRCast rq') (liftCastNonCast c2 ncs) eq
    CtxNomCast q0 c1 -> case fuel of
        Zero -> case b of {}
        Succ fuel' -> case rq of
            CRCast rq0 ->
                let dFused = case d of
                        TyCast (TyCast dq dc1 _) dc2 kt -> TyCast dq (CTrans dc1 dc2) kt
                        TyCast (TyCastPrim dq dc1) dc2 kt -> TyCast dq (CTrans dc1 dc2) kt
                        TyCastPrim (TyCast dq dc1 _) dc2 -> TyCastPrim dq (CTrans dc1 dc2)
                        TyCastPrim (TyCastPrim dq dc1) dc2 -> TyCastPrim dq (CTrans dc1 dc2)
                 in case fuseCastBound sig g fuel' q0 (CoTrans c1 c2) e e' ws nc (invLESucc b) rq0 dFused eqNotCast st of
                        LiftedStep (Is q') rq' ss eq -> LiftedStep (Is q') rq' (StarStep SCastTrans ss) eq
    CtxRepCast q0 r1 -> case fuel of
        Zero -> case b of {}
        Succ fuel' -> case rq of
            CRCastR rq0 ->
                let dFused = case d of
                        TyCast (TyCastR dq dr1 _) dc2 kt -> TyCastR dq (RCTrans dr1 (RCSub dc2)) kt
                        TyCast (TyCastRPrim dq dr1) dc2 kt -> TyCastR dq (RCTrans dr1 (RCSub dc2)) kt
                        TyCastPrim (TyCastR dq dr1 _) dc2 -> TyCastRPrim dq (RCTrans dr1 (RCSub dc2))
                        TyCastPrim (TyCastRPrim dq dr1) dc2 -> TyCastRPrim dq (RCTrans dr1 (RCSub dc2))
                 in case fuseCastRBound sig g fuel' q0 (RCoTrans r1 (RCoSub c2)) e e' ws nc (invLESucc b) rq0 dFused eqNotCast st of
                        LiftedStep (Is q') rq' ss eq -> LiftedStep (Is q') rq' (StarStep SCastNomR ss) eq
    CtxSubMult q0 sc -> case fuel of
        Zero -> case b of {}
        Succ fuel' -> case rq of
            CRSubMult rq0 -> case d of
                TyCast dsm@(TySubMult dq0 _) dc2 kt -> case stripTopSubMult sig g (fill q0 e) sc dsm of
                    TopSubMultNone dq0' ncs ->
                        case fuseCastBound sig g fuel' q0 c2 e e' ws nc (invLESucc b) rq0 (TyCast dq0' dc2 kt) eqNotCast st of
                            LiftedStep (Is q') rq' ss eq -> LiftedStep (Is q') rq' (starTrans (liftCastNonCast c2 ncs) ss) eq
                    TopSubMultAtom (Is cs) (Is scAtom) eqAtom _ ncs ->
                        case liftSingleStepBound sig g fuel' q0 e e' ws nc (invLESucc b) rq0 dq0 eqNotCast st of
                            LiftedStep q0' rq0' ss0 eq0 ->
                                case liftStepsSubMults cs (LiftedExprSteps q0' rq0' ss0 eq0) of
                                    LiftedExprSteps (Is q1) rq1 ss1 eq1 ->
                                        LiftedStep
                                            (Is (Cast (SubMult q1 scAtom) c2))
                                            (CRCast (CRSubMult rq1))
                                            (liftCastNonCast c2 (ncsTrans ncs (liftSubMultAtomSteps scAtom eqAtom ss1)))
                                            eq1
                TyCastPrim dsm@(TySubMult dq0 _) dc2 -> case stripTopSubMult sig g (fill q0 e) sc dsm of
                    TopSubMultNone dq0' ncs ->
                        case fuseCastBound sig g fuel' q0 c2 e e' ws nc (invLESucc b) rq0 (TyCastPrim dq0' dc2) eqNotCast st of
                            LiftedStep (Is q') rq' ss eq -> LiftedStep (Is q') rq' (starTrans (liftCastNonCast c2 ncs) ss) eq
                    TopSubMultAtom (Is cs) (Is scAtom) eqAtom _ ncs ->
                        case liftSingleStepBound sig g fuel' q0 e e' ws nc (invLESucc b) rq0 dq0 eqNotCast st of
                            LiftedStep q0' rq0' ss0 eq0 ->
                                case liftStepsSubMults cs (LiftedExprSteps q0' rq0' ss0 eq0) of
                                    LiftedExprSteps (Is q1) rq1 ss1 eq1 ->
                                        LiftedStep
                                            (Is (Cast (SubMult q1 scAtom) c2))
                                            (CRCast (CRSubMult rq1))
                                            (liftCastNonCast c2 (ncsTrans ncs (liftSubMultAtomSteps scAtom eqAtom ss1)))
                                            eq1
    CtxCoerceSize q0 sc -> case fuel of
        Zero -> case b of {}
        Succ fuel' -> case rq of
            CRCoerceSize rq0 ->
                let b0 = invLESucc b
                 in case sc of
                        SSubVar _ -> case d of
                            TyCast (TyCoerceSize _ (SSubVarEv l)) _ _ -> noSizeSubLookup g nc l
                            TyCastPrim (TyCoerceSize _ (SSubVarEv l)) _ -> noSizeSubLookup g nc l
                        SubRefl _ -> case d of
                            TyCast (TyCoerceSize dq0 (SSubRefl _)) dc2 kt ->
                                case fuseCastBound sig g fuel' q0 c2 e e' ws nc (leTrans (leSuccR (leRefl (ctxFuel q0))) b0) rq0 (TyCast dq0 dc2 kt) eqNotCast st of
                                    LiftedStep (Is q') rq' ss eq -> LiftedStep (Is q') rq' (StarStep (SCastCong Refl SCoerceSizeRefl) ss) eq
                            TyCastPrim (TyCoerceSize dq0 (SSubRefl _)) dc2 ->
                                case fuseCastBound sig g fuel' q0 c2 e e' ws nc (leTrans (leSuccR (leRefl (ctxFuel q0))) b0) rq0 (TyCastPrim dq0 dc2) eqNotCast st of
                                    LiftedStep (Is q') rq' ss eq -> LiftedStep (Is q') rq' (StarStep (SCastCong Refl SCoerceSizeRefl) ss) eq
                        SubFun _ _ _ _ _ -> case d of
                            TyCast (TyCoerceSize dq0 _) _ _ ->
                                case liftSingleStepBound sig g fuel' q0 e e' ws nc (leTrans (leSuccR (leRefl (ctxFuel q0))) b0) rq0 dq0 eqNotCast st of
                                    LiftedStep (Is q1) rq1 ss0 eq0 ->
                                        LiftedStep (Is (Cast (CoerceSize q1 sc) c2)) (CRCast (CRCoerceSize rq1)) (liftCastNonCast c2 (liftCoerceSizeAtomSteps sc Refl ss0)) eq0
                            TyCastPrim (TyCoerceSize dq0 _) _ ->
                                case liftSingleStepBound sig g fuel' q0 e e' ws nc (leTrans (leSuccR (leRefl (ctxFuel q0))) b0) rq0 dq0 eqNotCast st of
                                    LiftedStep (Is q1) rq1 ss0 eq0 ->
                                        LiftedStep (Is (Cast (CoerceSize q1 sc) c2)) (CRCast (CRCoerceSize rq1)) (liftCastNonCast c2 (liftCoerceSizeAtomSteps sc Refl ss0)) eq0
                        SubDelay _ _ _ _ _ _ _ -> case d of
                            TyCast (TyCoerceSize dq0 _) _ _ ->
                                case liftSingleStepBound sig g fuel' q0 e e' ws nc (leTrans (leSuccR (leRefl (ctxFuel q0))) b0) rq0 dq0 eqNotCast st of
                                    LiftedStep (Is q1) rq1 ss0 eq0 ->
                                        LiftedStep (Is (Cast (CoerceSize q1 sc) c2)) (CRCast (CRCoerceSize rq1)) (liftCastNonCast c2 (liftCoerceSizeAtomSteps sc Refl ss0)) eq0
                            TyCastPrim (TyCoerceSize dq0 _) _ ->
                                case liftSingleStepBound sig g fuel' q0 e e' ws nc (leTrans (leSuccR (leRefl (ctxFuel q0))) b0) rq0 dq0 eqNotCast st of
                                    LiftedStep (Is q1) rq1 ss0 eq0 ->
                                        LiftedStep (Is (Cast (CoerceSize q1 sc) c2)) (CRCast (CRCoerceSize rq1)) (liftCastNonCast c2 (liftCoerceSizeAtomSteps sc Refl ss0)) eq0
                        SubTrans s1 s2 -> case transFuelEq (sizeSubFuel s1) (sizeSubFuel s2) (ctxFuel q0) of
                            Refl -> case d of
                                TyCast (TyCoerceSize dq0 (SSubTrans ds1 ds2)) dc2 kt ->
                                    case fuseCastBound sig g fuel' (CoerceSize (CoerceSize q0 s1) s2) c2 e e' ws nc b0 (CRCoerceSize (CRCoerceSize rq0)) (TyCast (TyCoerceSize (TyCoerceSize dq0 ds1) ds2) dc2 kt) eqNotCast st of
                                        LiftedStep (Is q') rq' ss eq -> LiftedStep (Is q') rq' (StarStep (SCastCong Refl SCoerceSizeTrans) ss) eq
                                TyCastPrim (TyCoerceSize dq0 (SSubTrans ds1 ds2)) dc2 ->
                                    case fuseCastBound sig g fuel' (CoerceSize (CoerceSize q0 s1) s2) c2 e e' ws nc b0 (CRCoerceSize (CRCoerceSize rq0)) (TyCastPrim (TyCoerceSize (TyCoerceSize dq0 ds1) ds2) dc2) eqNotCast st of
                                        LiftedStep (Is q') rq' ss eq -> LiftedStep (Is q') rq' (StarStep (SCastCong Refl SCoerceSizeTrans) ss) eq
                        SubCast sc0 co ->
                            let c1 = CoSym (CoSizeSubL co)
                                cOut = CoSizeSubR co
                             in case plusSucc (sizeSubFuel sc0) (ctxFuel q0) of
                                    Refl ->
                                        let bInner = leTrans (leSuccR (leRefl (Succ (Succ (plus (sizeSubFuel sc0) (ctxFuel q0)))))) b0
                                         in case d of
                                                TyCast (TyCoerceSize dq0 (SSubCast dsc0 dco ka1 _ _)) dc2 kt ->
                                                    let d' = TyCast (TyCoerceSize (TyCast dq0 (CSym (CSizeSubL dco)) ka1) dsc0) (CTrans (CSizeSubR dco) dc2) kt
                                                     in case fuseCastBound sig g fuel' (CoerceSize (Cast q0 c1) sc0) (CoTrans cOut c2) e e' ws nc bInner (CRCoerceSize (CRCast rq0)) d' eqNotCast st of
                                                            LiftedStep (Is q') rq' ss eq ->
                                                                LiftedStep (Is q') rq' (StarStep (SCastCong Refl SCoerceSizeCast) (StarStep SCastTrans ss)) eq
                                                TyCastPrim (TyCoerceSize dq0 (SSubCast dsc0 dco ka1 _ _)) dc2 ->
                                                    let d' = TyCastPrim (TyCoerceSize (TyCast dq0 (CSym (CSizeSubL dco)) ka1) dsc0) (CTrans (CSizeSubR dco) dc2)
                                                     in case fuseCastBound sig g fuel' (CoerceSize (Cast q0 c1) sc0) (CoTrans cOut c2) e e' ws nc bInner (CRCoerceSize (CRCast rq0)) d' eqNotCast st of
                                                            LiftedStep (Is q') rq' ss eq ->
                                                                LiftedStep (Is q') rq' (StarStep (SCastCong Refl SCoerceSizeCast) (StarStep SCastTrans ss)) eq

-- | Fuse stacked cast frames under a representational 'CastR' frame before lifting the focus step.
fuseCastRBound ::
    foreach (sig :: Sig) (g :: List Entry) (fuel :: Nat) (q :: Context) (rco :: RCo) (e :: Expr) (e' :: Expr) ->
    WfSig sig ->
    NoCoer g ->
    LE (ctxFuel q) fuel ->
    CtxReady q ->
    HasType sig g (ECastR (fill q e) rco) r ->
    isCast e :~: False ->
    Step sig g e e' ->
    LiftedStep sig g (CastR q rco) e e'
fuseCastRBound sig g fuel q r2 e e' ws nc b rq d eqNotCast st = case ctxCastView q of
    CtxNotCast eqCtx -> case d of
        TyCastR dq _ _ -> case liftNonCastSingle sig g fuel q e e' ws nc b rq dq eqCtx eqNotCast st of
            LiftedNonCast (Is q') rq' ncs eq -> LiftedStep (Is (CastR q' r2)) (CRCastR rq') (liftCastRNonCast r2 ncs) eq
        TyCastRPrim dq _ -> case liftNonCastSingle sig g fuel q e e' ws nc b rq dq eqCtx eqNotCast st of
            LiftedNonCast (Is q') rq' ncs eq -> LiftedStep (Is (CastR q' r2)) (CRCastR rq') (liftCastRNonCast r2 ncs) eq
    CtxNomCast q0 c1 -> case fuel of
        Zero -> case b of {}
        Succ fuel' -> case rq of
            CRCast rq0 ->
                let dFused = case d of
                        TyCastR (TyCast dq dc1 _) dr2 kt -> TyCastR dq (RCTrans (RCSub dc1) dr2) kt
                        TyCastR (TyCastPrim dq dc1) dr2 kt -> TyCastR dq (RCTrans (RCSub dc1) dr2) kt
                        TyCastRPrim (TyCast dq dc1 _) dr2 -> TyCastRPrim dq (RCTrans (RCSub dc1) dr2)
                        TyCastRPrim (TyCastPrim dq dc1) dr2 -> TyCastRPrim dq (RCTrans (RCSub dc1) dr2)
                 in case fuseCastRBound sig g fuel' q0 (RCoTrans (RCoSub c1) r2) e e' ws nc (invLESucc b) rq0 dFused eqNotCast st of
                        LiftedStep (Is q') rq' ss eq -> LiftedStep (Is q') rq' (StarStep SCastRNom ss) eq
    CtxRepCast q0 r1 -> case fuel of
        Zero -> case b of {}
        Succ fuel' -> case rq of
            CRCastR rq0 ->
                let dFused = case d of
                        TyCastR (TyCastR dq dr1 _) dr2 kt -> TyCastR dq (RCTrans dr1 dr2) kt
                        TyCastR (TyCastRPrim dq dr1) dr2 kt -> TyCastR dq (RCTrans dr1 dr2) kt
                        TyCastRPrim (TyCastR dq dr1 _) dr2 -> TyCastRPrim dq (RCTrans dr1 dr2)
                        TyCastRPrim (TyCastRPrim dq dr1) dr2 -> TyCastRPrim dq (RCTrans dr1 dr2)
                 in case fuseCastRBound sig g fuel' q0 (RCoTrans r1 r2) e e' ws nc (invLESucc b) rq0 dFused eqNotCast st of
                        LiftedStep (Is q') rq' ss eq -> LiftedStep (Is q') rq' (StarStep SCastRTrans ss) eq
    CtxSubMult q0 sc -> case fuel of
        Zero -> case b of {}
        Succ fuel' -> case rq of
            CRSubMult rq0 -> case d of
                TyCastR dsm@(TySubMult dq0 _) dr2 kt -> case stripTopSubMult sig g (fill q0 e) sc dsm of
                    TopSubMultNone dq0' ncs ->
                        case fuseCastRBound sig g fuel' q0 r2 e e' ws nc (invLESucc b) rq0 (TyCastR dq0' dr2 kt) eqNotCast st of
                            LiftedStep (Is q') rq' ss eq -> LiftedStep (Is q') rq' (starTrans (liftCastRNonCast r2 ncs) ss) eq
                    TopSubMultAtom (Is cs) (Is scAtom) eqAtom _ ncs ->
                        case liftSingleStepBound sig g fuel' q0 e e' ws nc (invLESucc b) rq0 dq0 eqNotCast st of
                            LiftedStep q0' rq0' ss0 eq0 ->
                                case liftStepsSubMults cs (LiftedExprSteps q0' rq0' ss0 eq0) of
                                    LiftedExprSteps (Is q1) rq1 ss1 eq1 ->
                                        LiftedStep
                                            (Is (CastR (SubMult q1 scAtom) r2))
                                            (CRCastR (CRSubMult rq1))
                                            (liftCastRNonCast r2 (ncsTrans ncs (liftSubMultAtomSteps scAtom eqAtom ss1)))
                                            eq1
                TyCastRPrim dsm@(TySubMult dq0 _) dr2 -> case stripTopSubMult sig g (fill q0 e) sc dsm of
                    TopSubMultNone dq0' ncs ->
                        case fuseCastRBound sig g fuel' q0 r2 e e' ws nc (invLESucc b) rq0 (TyCastRPrim dq0' dr2) eqNotCast st of
                            LiftedStep (Is q') rq' ss eq -> LiftedStep (Is q') rq' (starTrans (liftCastRNonCast r2 ncs) ss) eq
                    TopSubMultAtom (Is cs) (Is scAtom) eqAtom _ ncs ->
                        case liftSingleStepBound sig g fuel' q0 e e' ws nc (invLESucc b) rq0 dq0 eqNotCast st of
                            LiftedStep q0' rq0' ss0 eq0 ->
                                case liftStepsSubMults cs (LiftedExprSteps q0' rq0' ss0 eq0) of
                                    LiftedExprSteps (Is q1) rq1 ss1 eq1 ->
                                        LiftedStep
                                            (Is (CastR (SubMult q1 scAtom) r2))
                                            (CRCastR (CRSubMult rq1))
                                            (liftCastRNonCast r2 (ncsTrans ncs (liftSubMultAtomSteps scAtom eqAtom ss1)))
                                            eq1
    CtxCoerceSize q0 sc -> case fuel of
        Zero -> case b of {}
        Succ fuel' -> case rq of
            CRCoerceSize rq0 ->
                let b0 = invLESucc b
                 in case sc of
                        SSubVar _ -> case d of
                            TyCastR (TyCoerceSize _ (SSubVarEv l)) _ _ -> noSizeSubLookup g nc l
                            TyCastRPrim (TyCoerceSize _ (SSubVarEv l)) _ -> noSizeSubLookup g nc l
                        SubRefl _ -> case d of
                            TyCastR (TyCoerceSize dq0 (SSubRefl _)) dr2 kt ->
                                case fuseCastRBound sig g fuel' q0 r2 e e' ws nc (leTrans (leSuccR (leRefl (ctxFuel q0))) b0) rq0 (TyCastR dq0 dr2 kt) eqNotCast st of
                                    LiftedStep (Is q') rq' ss eq -> LiftedStep (Is q') rq' (StarStep (SCastRCong Refl SCoerceSizeRefl) ss) eq
                            TyCastRPrim (TyCoerceSize dq0 (SSubRefl _)) dr2 ->
                                case fuseCastRBound sig g fuel' q0 r2 e e' ws nc (leTrans (leSuccR (leRefl (ctxFuel q0))) b0) rq0 (TyCastRPrim dq0 dr2) eqNotCast st of
                                    LiftedStep (Is q') rq' ss eq -> LiftedStep (Is q') rq' (StarStep (SCastRCong Refl SCoerceSizeRefl) ss) eq
                        SubFun _ _ _ _ _ -> case d of
                            TyCastR (TyCoerceSize dq0 _) _ _ ->
                                case liftSingleStepBound sig g fuel' q0 e e' ws nc (leTrans (leSuccR (leRefl (ctxFuel q0))) b0) rq0 dq0 eqNotCast st of
                                    LiftedStep (Is q1) rq1 ss0 eq0 ->
                                        LiftedStep (Is (CastR (CoerceSize q1 sc) r2)) (CRCastR (CRCoerceSize rq1)) (liftCastRNonCast r2 (liftCoerceSizeAtomSteps sc Refl ss0)) eq0
                            TyCastRPrim (TyCoerceSize dq0 _) _ ->
                                case liftSingleStepBound sig g fuel' q0 e e' ws nc (leTrans (leSuccR (leRefl (ctxFuel q0))) b0) rq0 dq0 eqNotCast st of
                                    LiftedStep (Is q1) rq1 ss0 eq0 ->
                                        LiftedStep (Is (CastR (CoerceSize q1 sc) r2)) (CRCastR (CRCoerceSize rq1)) (liftCastRNonCast r2 (liftCoerceSizeAtomSteps sc Refl ss0)) eq0
                        SubDelay _ _ _ _ _ _ _ -> case d of
                            TyCastR (TyCoerceSize dq0 _) _ _ ->
                                case liftSingleStepBound sig g fuel' q0 e e' ws nc (leTrans (leSuccR (leRefl (ctxFuel q0))) b0) rq0 dq0 eqNotCast st of
                                    LiftedStep (Is q1) rq1 ss0 eq0 ->
                                        LiftedStep (Is (CastR (CoerceSize q1 sc) r2)) (CRCastR (CRCoerceSize rq1)) (liftCastRNonCast r2 (liftCoerceSizeAtomSteps sc Refl ss0)) eq0
                            TyCastRPrim (TyCoerceSize dq0 _) _ ->
                                case liftSingleStepBound sig g fuel' q0 e e' ws nc (leTrans (leSuccR (leRefl (ctxFuel q0))) b0) rq0 dq0 eqNotCast st of
                                    LiftedStep (Is q1) rq1 ss0 eq0 ->
                                        LiftedStep (Is (CastR (CoerceSize q1 sc) r2)) (CRCastR (CRCoerceSize rq1)) (liftCastRNonCast r2 (liftCoerceSizeAtomSteps sc Refl ss0)) eq0
                        SubTrans s1 s2 -> case transFuelEq (sizeSubFuel s1) (sizeSubFuel s2) (ctxFuel q0) of
                            Refl -> case d of
                                TyCastR (TyCoerceSize dq0 (SSubTrans ds1 ds2)) dr2 kt ->
                                    case fuseCastRBound sig g fuel' (CoerceSize (CoerceSize q0 s1) s2) r2 e e' ws nc b0 (CRCoerceSize (CRCoerceSize rq0)) (TyCastR (TyCoerceSize (TyCoerceSize dq0 ds1) ds2) dr2 kt) eqNotCast st of
                                        LiftedStep (Is q') rq' ss eq -> LiftedStep (Is q') rq' (StarStep (SCastRCong Refl SCoerceSizeTrans) ss) eq
                                TyCastRPrim (TyCoerceSize dq0 (SSubTrans ds1 ds2)) dr2 ->
                                    case fuseCastRBound sig g fuel' (CoerceSize (CoerceSize q0 s1) s2) r2 e e' ws nc b0 (CRCoerceSize (CRCoerceSize rq0)) (TyCastRPrim (TyCoerceSize (TyCoerceSize dq0 ds1) ds2) dr2) eqNotCast st of
                                        LiftedStep (Is q') rq' ss eq -> LiftedStep (Is q') rq' (StarStep (SCastRCong Refl SCoerceSizeTrans) ss) eq
                        SubCast sc0 co ->
                            let c1 = CoSym (CoSizeSubL co)
                                cOut = CoSizeSubR co
                             in case plusSucc (sizeSubFuel sc0) (ctxFuel q0) of
                                    Refl ->
                                        let bInner = leTrans (leSuccR (leRefl (Succ (Succ (plus (sizeSubFuel sc0) (ctxFuel q0)))))) b0
                                         in case d of
                                                TyCastR (TyCoerceSize dq0 (SSubCast dsc0 dco ka1 _ _)) dr2 kt ->
                                                    let d' = TyCastR (TyCoerceSize (TyCast dq0 (CSym (CSizeSubL dco)) ka1) dsc0) (RCTrans (RCSub (CSizeSubR dco)) dr2) kt
                                                     in case fuseCastRBound sig g fuel' (CoerceSize (Cast q0 c1) sc0) (RCoTrans (RCoSub cOut) r2) e e' ws nc bInner (CRCoerceSize (CRCast rq0)) d' eqNotCast st of
                                                            LiftedStep (Is q') rq' ss eq ->
                                                                LiftedStep (Is q') rq' (StarStep (SCastRCong Refl SCoerceSizeCast) (StarStep SCastRNom ss)) eq
                                                TyCastRPrim (TyCoerceSize dq0 (SSubCast dsc0 dco ka1 _ _)) dr2 ->
                                                    let d' = TyCastRPrim (TyCoerceSize (TyCast dq0 (CSym (CSizeSubL dco)) ka1) dsc0) (RCTrans (RCSub (CSizeSubR dco)) dr2)
                                                     in case fuseCastRBound sig g fuel' (CoerceSize (Cast q0 c1) sc0) (RCoTrans (RCoSub cOut) r2) e e' ws nc bInner (CRCoerceSize (CRCast rq0)) d' eqNotCast st of
                                                            LiftedStep (Is q') rq' ss eq ->
                                                                LiftedStep (Is q') rq' (StarStep (SCastRCong Refl SCoerceSizeCast) (StarStep SCastRNom ss)) eq

-- | Fuel-bounded single-step lifter across any 'Context' in a coercion-free context.
liftSingleStepBound ::
    foreach (sig :: Sig) (g :: List Entry) (fuel :: Nat) (q :: Context) (e :: Expr) (e' :: Expr) ->
    WfSig sig ->
    NoCoer g ->
    LE (ctxFuel q) fuel ->
    CtxReady q ->
    HasType sig g (fill q e) r ->
    isCast e :~: False ->
    Step sig g e e' ->
    LiftedStep sig g q e e'
liftSingleStepBound sig g fuel q e e' ws nc b rq d eqNotCast st = case ctxCastView q of
    CtxNotCast eqCtx -> case liftNonCastSingle sig g fuel q e e' ws nc b rq d eqCtx eqNotCast st of
        LiftedNonCast (Is q') rq' ncs eq -> LiftedStep (Is q') rq' (ncsToSteps ncs) eq
    CtxNomCast q0 co -> case fuel of
        Zero -> case b of {}
        Succ fuel' -> case rq of CRCast rq0 -> fuseCastBound sig g fuel' q0 co e e' ws nc (invLESucc b) rq0 d eqNotCast st
    CtxRepCast q0 rco -> case fuel of
        Zero -> case b of {}
        Succ fuel' -> case rq of CRCastR rq0 -> fuseCastRBound sig g fuel' q0 rco e e' ws nc (invLESucc b) rq0 d eqNotCast st
    CtxSubMult q0 sc -> case fuel of
        Zero -> case b of {}
        Succ fuel' -> case rq of
            CRSubMult rq0 -> case d of
                TySubMult dq0 _ -> case liftSingleStepBound sig g fuel' q0 e e' ws nc (invLESucc b) rq0 dq0 eqNotCast st of
                    LiftedStep q0' rq0' ss0 eq0 ->
                        case liftStepsSubMult sc (LiftedExprSteps q0' rq0' ss0 eq0) of
                            LiftedExprSteps q1 rq1 ss1 eq1 -> LiftedStep q1 rq1 ss1 eq1
    CtxCoerceSize q0 sc -> case fuel of
        Zero -> case b of {}
        Succ fuel' -> case rq of
            CRCoerceSize rq0 ->
                let b0 = invLESucc b
                 in case sc of
                        SSubVar _ -> case d of
                            TyCoerceSize _ (SSubVarEv l) -> noSizeSubLookup g nc l
                        SubRefl _ -> case d of
                            TyCoerceSize dq0 (SSubRefl _) ->
                                case liftSingleStepBound sig g fuel' q0 e e' ws nc (leTrans (leSuccR (leRefl (ctxFuel q0))) b0) rq0 dq0 eqNotCast st of
                                    LiftedStep (Is q') rq' ss eq -> LiftedStep (Is q') rq' (StarStep SCoerceSizeRefl ss) eq
                        SubFun _ _ _ _ _ -> case d of
                            TyCoerceSize dq0 _ ->
                                case liftSingleStepBound sig g fuel' q0 e e' ws nc (leTrans (leSuccR (leRefl (ctxFuel q0))) b0) rq0 dq0 eqNotCast st of
                                    LiftedStep (Is q1) rq1 ss0 eq0 ->
                                        LiftedStep
                                            (Is (CoerceSize q1 sc))
                                            (CRCoerceSize rq1)
                                            (ncsToSteps (liftCoerceSizeAtomSteps sc Refl ss0))
                                            eq0
                        SubDelay _ _ _ _ _ _ _ -> case d of
                            TyCoerceSize dq0 _ ->
                                case liftSingleStepBound sig g fuel' q0 e e' ws nc (leTrans (leSuccR (leRefl (ctxFuel q0))) b0) rq0 dq0 eqNotCast st of
                                    LiftedStep (Is q1) rq1 ss0 eq0 ->
                                        LiftedStep
                                            (Is (CoerceSize q1 sc))
                                            (CRCoerceSize rq1)
                                            (ncsToSteps (liftCoerceSizeAtomSteps sc Refl ss0))
                                            eq0
                        SubTrans s1 s2 -> case d of
                            TyCoerceSize dq0 (SSubTrans ds1 ds2) -> case transFuelEq (sizeSubFuel s1) (sizeSubFuel s2) (ctxFuel q0) of
                                Refl ->
                                    case liftSingleStepBound sig g fuel' (CoerceSize (CoerceSize q0 s1) s2) e e' ws nc b0 (CRCoerceSize (CRCoerceSize rq0)) (TyCoerceSize (TyCoerceSize dq0 ds1) ds2) eqNotCast st of
                                        LiftedStep (Is q') rq' ss eq -> LiftedStep (Is q') rq' (StarStep SCoerceSizeTrans ss) eq
                        SubCast sc0 co -> case d of
                            TyCoerceSize dq0 (SSubCast dsc0 dco ka1 _ kb2) ->
                                let c1 = CoSym (CoSizeSubL co)
                                    cOut = CoSizeSubR co
                                    d' = TyCast (TyCoerceSize (TyCast dq0 (CSym (CSizeSubL dco)) ka1) dsc0) (CSizeSubR dco) kb2
                                 in case plusSucc (sizeSubFuel sc0) (ctxFuel q0) of
                                        Refl ->
                                            let bInner = leTrans (leSuccR (leRefl (Succ (Succ (plus (sizeSubFuel sc0) (ctxFuel q0)))))) b0
                                             in case fuseCastBound sig g fuel' (CoerceSize (Cast q0 c1) sc0) cOut e e' ws nc bInner (CRCoerceSize (CRCast rq0)) d' eqNotCast st of
                                                    LiftedStep (Is q') rq' ss eq -> LiftedStep (Is q') rq' (StarStep SCoerceSizeCast ss) eq

-- | Lift a single non-cast focus step through any 'Context' in a coercion-free context, fusing stacked casts and stripping strict-field casts as needed.
liftSingleStepOpen ::
    foreach (sig :: Sig) (g :: List Entry) (q :: Context) (e :: Expr) (e' :: Expr) ->
    WfSig sig ->
    NoCoer g ->
    CtxReady q ->
    HasType sig g (fill q e) r ->
    isCast e :~: False ->
    Step sig g e e' ->
    LiftedStep sig g q e e'
liftSingleStepOpen sig g q e e' ws nc = liftSingleStepBound sig g (ctxFuel q) q e e' ws nc (leRefl (ctxFuel q))

-- | Result of lifting 'StepsTo' through 'SCaseRScrut', updating the nominal scrutinee coercion.
data CaseRSteps sig g qm i a b co r arms where
    CaseRSteps ::
        Is co' ->
        NonCastSteps sig g (ECaseR qm i a co r arms) (ECaseR qm i b co' r arms) ->
        CaseRSteps sig g qm i a b co r arms

liftCaseRSteps ::
    foreach (sig :: Sig) (g :: List Entry) (qm :: Ty) (i :: Ty) (a :: Expr) (b :: Expr) (co :: Co) (r :: Ty) (arms :: List Expr) ->
    StepsTo sig g a b ->
    CaseRSteps sig g qm i a b co r arms
liftCaseRSteps _ _ _ _ _ _ co _ _ StarRefl = CaseRSteps (Is co) NCSRefl
liftCaseRSteps sig g qm i a b co r arms (StarStep st rest) = case stepTarget sig g a st of
    Is mid -> case liftCaseRSteps sig g qm i mid b (CoTrans co (CoStep a mid)) r arms rest of
        CaseRSteps (Is co') more -> CaseRSteps (Is co') (NCSStep Refl (SCaseRScrut st) more)

-- | Lift 'StepsTo' inside the focus of a bare 'FieldPath' via 'SConField'.
liftBareSteps ::
    foreach (d :: Nat) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (fp :: FieldPath) ->
    FieldBare ord fp ->
    StepsTo sig g a b ->
    NonCastSteps sig g (ECon d j ts ord xs kos (fillField fp a)) (ECon d j ts ord xs kos (fillField fp b))
liftBareSteps _ _ _ _ _ _ _ _ StarRefl = NCSRefl
liftBareSteps d j ts ord xs kos fp fb (StarStep st rest) =
    NCSStep Refl (SConField (bareFieldStep fb st)) (liftBareSteps d j ts ord xs kos fp fb rest)

-- | Lift an entire non-cast 'NonCastSteps' trace through any 'Context' in a coercion-free context.
liftStepsOpen ::
    foreach (sig :: Sig) (g :: List Entry) (q :: Context) (e :: Expr) (e' :: Expr) ->
    WfSig sig ->
    NoCoer g ->
    CtxReady q ->
    HasType sig g (fill q e) r ->
    NonCastSteps sig g e e' ->
    LiftedStep sig g q e e'
liftStepsOpen _ _ q _ _ _ _ rq _ NCSRefl = LiftedStep (Is q) rq StarRefl (\_ -> Refl)
liftStepsOpen sig g q e e' ws nc rq d (NCSStep eqNotCast st rest) = case stepTarget sig g e st of
    Is mid -> case liftSingleStepOpen sig g q e mid ws nc rq d eqNotCast st of
        LiftedStep (Is q1) rq1 ss1 eq1 ->
            let d1 = preserveStepsOpen sig g (fill q e) (fill q1 mid) ws d ss1
             in case liftStepsOpen sig g q1 mid e' ws nc rq1 d1 rest of
                    LiftedStep (Is q2) rq2 ss2 eq2 ->
                        LiftedStep (Is q2) rq2 (starTrans ss1 ss2) (\h -> case eq1 h of Refl -> eq2 h)

-- | Lift an entire non-cast 'NonCastSteps' trace through any closed 'Context'.
liftSteps ::
    foreach (sig :: Sig) (q :: Context) (e :: Expr) (e' :: Expr) ->
    WfSig sig ->
    CtxReady q ->
    HasType sig [] (fill q e) r ->
    NonCastSteps sig [] e e' ->
    LiftedStep sig [] q e e'
liftSteps sig q e e' ws = liftStepsOpen sig [] q e e' ws NCNil

-- | Convert an 'Occurrence.Field' into a first-order 'FieldPath' and 'FieldReady'.
data FromField ord es e where
    FromField :: Is fp -> FieldReady ord fp -> fillField fp e :~: es -> FromField ord es e

fromField ::
    foreach (ord :: List SlotTag) (es :: List Expr) (e :: Expr) ->
    Field sig g ord es e ->
    FromField ord es e
fromField (_ : _) (_ : rest) _ Selected = FromField (Is (FHere rest)) FRHere Refl
fromField (_ : ord) (x : es) e (AfterLiteral _ _ eq rest) = case fromField ord es e rest of
    FromField (Is fp) fr Refl -> FromField (Is (FAfterPrim x fp)) (FRAfterPrim eq fr) Refl
fromField (_ : ord) (x : es) e (AfterLazy tag rest) = case fromField ord es e rest of
    FromField (Is fp) fr Refl -> FromField (Is (FAfterLazy x fp)) (FRAfterLazy tag fr) Refl
fromField (_ : ord) es e (AfterErased tag rest) = case fromField ord es e rest of
    FromField (Is fp) fr Refl -> FromField (Is (FAfterErased fp)) (FRAfterErased tag fr) Refl

-- | Convert any 'Occurrence.Active' witness into a first-order 'Context' and 'CtxReady'.
data FromActive e i where
    FromActive :: Is q -> CtxReady q -> fill q (EVar i) :~: e -> FromActive e i

fromActiveContext ::
    foreach (e :: Expr) (i :: Nat) ->
    Active sig g e a i ->
    FromActive e i
fromActiveContext _ _ (At _) = FromActive (Is Hole) CRHole Refl
fromActiveContext e i (Through _ edge sub) = case edge of
    IntAddLeft -> case e of
        EIntAdd w a b -> case fromActiveContext a i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (CtxIntAddLeft w q b)) (CRIntAddLeft rq) Refl
    IntAddRight n eq -> case e of
        EIntAdd w a b -> case fromActiveContext b i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (CtxIntAddRight w a q)) (CRIntAddRight n eq rq) Refl
    Function -> case e of
        EApp f arg -> case fromActiveContext f i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (Fun q arg)) (CRFun rq) Refl
    TypeFunction -> case e of
        ETApp f t -> case fromActiveContext f i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (CtxTApp q t)) (CRTApp rq) Refl
    CoFunction -> case e of
        ECoApp f co -> case fromActiveContext f i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (CtxCoApp q co)) (CRCoApp rq) Refl
    RepCoFunction -> case e of
        ECoAppR f rco -> case fromActiveContext f i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (CtxCoAppR q rco)) (CRCoAppR rq) Refl
    SizeOrdFunction -> case e of
        ESizeOrdApp f ev -> case fromActiveContext f i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (CtxSizeOrdApp q ev)) (CRSizeOrdApp rq) Refl
    SizeSubFunction -> case e of
        ESizeSubApp f ev -> case fromActiveContext f i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (CtxSizeSubApp q ev)) (CRSizeSubApp rq) Refl
    ForceScrut -> case e of
        EForce j ev inner -> case fromActiveContext inner i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (CtxForce j ev q)) (CRForce rq) Refl
    NomCast -> case e of
        ECast inner co -> case fromActiveContext inner i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (Cast q co)) (CRCast rq) Refl
    RepCast -> case e of
        ECastR inner rco -> case fromActiveContext inner i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (CastR q rco)) (CRCastR rq) Refl
    SubMultCast -> case e of
        ESubMult inner sc -> case fromActiveContext inner i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (SubMult q sc)) (CRSubMult rq) Refl
    SizeSubCast -> case e of
        ECoerceSize inner sc -> case fromActiveContext inner i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (CoerceSize q sc)) (CRCoerceSize rq) Refl
    Payload -> case e of
        EPack s w inner -> case fromActiveContext inner i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (Pack s w q)) (CRPack rq) Refl
    PrivateCursor -> case e of
        EPrivateField s orig cur -> case fromActiveContext cur i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (PrivateField s orig q)) (CRPrivateField rq) Refl
    ObservedCursor -> case e of
        EObservedField s cur end -> case fromActiveContext cur i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (ObservedField s q end)) (CRObservedField rq) Refl
    ObservedScrut -> case e of
        EObservedCase s orig cur r arms -> case fromActiveContext cur i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (ObservedCase s orig q r arms)) (CRObservedCase rq) Refl
    NestedScrut -> case e of
        EUnpackNested s cur r arms -> case fromActiveContext cur i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (UnpackNested s q r arms)) (CRUnpackNested rq) Refl
    PackageScrut -> case e of
        EUnpackCase s cur r arms -> case fromActiveContext cur i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (UnpackCase s q r arms)) (CRUnpackCase rq) Refl
    MatchScrut -> case e of
        ECaseMatch inner r m u -> case fromActiveContext inner i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (Match q r m u)) (CRMatch rq) Refl
    LiteralScrut -> case e of
        ECaseLit inner r ks arms def -> case fromActiveContext inner i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (CaseLit q r ks arms def)) (CRCaseLit rq) Refl
    CaseScrut -> case e of
        ECase qm inner r arms -> case fromActiveContext inner i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (Case qm q r arms)) (CRCase rq) Refl
    RetainedScrut -> case e of
        ECaseR qm t inner co r arms -> case fromActiveContext inner i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (CaseR qm t q co r arms)) (CRCaseR rq) Refl
    PrimitiveField fld -> case e of
        ECon d j ts ord xs kos es -> case fieldTarget es fld of
            Is subExpr -> case fromField ord es subExpr fld of
                FromField (Is fp) fr Refl -> case fromActiveContext subExpr i sub of
                    FromActive (Is q) rq Refl -> FromActive (Is (ConField d j ts ord xs kos fp q)) (CRConField fr rq) Refl
  where
    fieldTarget :: foreach (es :: List Expr) -> Field sig g ord es subE -> Is subE
    fieldTarget es fld = case fld of
        Selected -> case es of x : _ -> Is x
        AfterLiteral _ _ _ rest -> case es of _ : xs -> fieldTarget xs rest
        AfterLazy _ rest -> case es of _ : xs -> fieldTarget xs rest
        AfterErased _ rest -> fieldTarget es rest

-- | Cursor tracking one demanded package occurrence across any of the 17 contexts.
data FocusCursor sig f k a r orig cur q where
    FocusCursor ::
        HasType sig [] orig (TExists f k a) ->
        HasType sig [] cur (TExists f k a) ->
        StepsTo sig [] orig cur ->
        HasType sig [ETerm a, EType k] (fill q (EVar Zero)) (shiftTy Zero (shiftTy Zero r)) ->
        CtxReady q ->
        FocusCursor sig f k a r orig cur q

-- | Result of entering a 'FocusCursor' directly from 'Occurrence.Active'.
data EnteredFocus sig f k a r p e where
    EnteredFocus ::
        Is q ->
        FocusCursor sig f k a r p p q ->
        fill q (EVar Zero) :~: e ->
        EnteredFocus sig f k a r p e

-- | Enter a 'FocusCursor' from an exhaustive 'Occurrence.Active' witness.
fromActive ::
    foreach (sig :: Sig) (e :: Expr) ->
    HasType sig [] p (TExists f k a) ->
    HasType sig [ETerm a, EType k] e (shiftTy Zero (shiftTy Zero r)) ->
    Active sig [ETerm a, EType k] e (shiftTy Zero (shiftTy Zero r)) Zero ->
    EnteredFocus sig f k a r p e
fromActive _ e dp de act = case fromActiveContext e Zero act of
    FromActive (Is q) rq Refl -> EnteredFocus (Is q) (FocusCursor dp dp StarRefl de rq) Refl

-- | Forward simulation for one source step of the focused package.
data AdvancedFocus sig f k a r p c n q where
    AdvancedFocus ::
        FocusCursor sig f k a r p n q ->
        OptStep RStep (runtimeAt p q (eraseTerm c)) (runtimeAt p q (eraseTerm n)) ->
        AdvancedFocus sig f k a r p c n q

-- | Advance the active package by one typed step; inactive siblings stay at @orig@.
advance ::
    foreach (sig :: Sig) (p :: Expr) (c :: Expr) (n :: Expr) (q :: Context) ->
    WfSig sig ->
    FocusCursor sig f k a r p c q ->
    Step sig [] c n ->
    AdvancedFocus sig f k a r p c n q
advance sig p c n q ws (FocusCursor dp dc trace db rq) st =
    let next = FocusCursor dp (preserve sig ws c dc st) (starSnoc trace st) db rq
     in case eraseStep sig c dc st of
            OptZero -> AdvancedFocus next OptZero
            OptOne runtime -> AdvancedFocus next (OptOne (runtimeStep p q rq runtime))

-- | Multi-step forward simulation for the focused package.
data AdvancedFocusSteps sig f k a r p c n q where
    AdvancedFocusSteps ::
        FocusCursor sig f k a r p n q ->
        RStepsTo (runtimeAt p q (eraseTerm c)) (runtimeAt p q (eraseTerm n)) ->
        AdvancedFocusSteps sig f k a r p c n q

-- | Advance the active package along a multi-step typed trace.
advanceSteps ::
    foreach (sig :: Sig) (p :: Expr) (c :: Expr) (n :: Expr) (q :: Context) ->
    WfSig sig ->
    FocusCursor sig f k a r p c q ->
    StepsTo sig [] c n ->
    AdvancedFocusSteps sig f k a r p c n q
advanceSteps _ _ _ _ _ _ cur StarRefl = AdvancedFocusSteps cur StarRefl
advanceSteps sig p c n q ws cur (StarStep st rest) = case stepTarget sig [] c st of
    Is mid -> case advance sig p c mid q ws cur st of
        AdvancedFocus cur1 opt -> case advanceSteps sig p mid n q ws cur1 rest of
            AdvancedFocusSteps cur2 rs -> case opt of
                OptZero -> AdvancedFocusSteps cur2 rs
                OptOne r1 -> AdvancedFocusSteps cur2 (StarStep r1 rs)

-- | Lift @StepsTo sig g p t@ into @NonCastSteps sig g (EObservedField schema p t) (EObservedField schema t t)@.
observedSteps ::
    foreach (sig :: Sig) (g :: List Entry) (schema :: Ty) (p :: Expr) (t :: Expr) ->
    StepsTo sig g p t ->
    NonCastSteps sig g (EObservedField schema p t) (EObservedField schema t t)
observedSteps _ _ _ _ _ StarRefl = NCSRefl
observedSteps sig g schema p t (StarStep st rest) = case stepTarget sig g p st of
    Is mid -> NCSStep Refl (SObservedFieldScrut st) (observedSteps sig g schema mid t rest)

-- | Extract the authenticated witness and kind from a closed 'PackedWitness'.
data CheckedWitness sig k w where
    CheckedWitness :: Is w -> HasKind sig [] w k -> CheckedWitness sig k w

checkedWitness ::
    foreach (sig :: Sig) (f :: ExistsFlag) (k :: Kind) (a :: Ty) (t :: Expr) ->
    WfSig sig ->
    HasType sig [] t (TExists f k a) ->
    PackedWitness sig [] t (TExists f k a) w ->
    CheckedWitness sig k w
checkedWitness _ _ _ _ (EPack _ w _) _ (TyPack _ kw _) (BareWitness _) = CheckedWitness (Is w) kw
checkedWitness sig _ k a (ECastR (EPack (TExists f1 k1 b1) w x) co) ws (TyCastR dp@TyPack{} dc kt) (CastWitness v _) =
    let marker = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k TMatchability) (EPack (TExists f1 k1 b1) w x) co
     in case pushedPackageTyping sig f1 k1 b1 k a w x co ws v dp kt dc of
            (kw, _) -> CheckedWitness (Is (adjustPackWitness k w marker)) kw

-- | Closed result after releasing an authenticated witness across any of the 17 contexts.
data ReleasedFocus sig f k a r p t q where
    ReleasedFocus ::
        Is out ->
        Is w ->
        HasType sig [] out r ->
        runtimeAt p q (eraseTerm t) :~: eraseTerm out ->
        Star (ParNom sig) (eraseE (openPackBody w (EObservedField (TExists f k a) p t) (fill q (EVar Zero)))) (eraseE out) ->
        ReleasedFocus sig f k a r p t q

{- | Release the authenticated witness across all 17 evaluation contexts,
keeping inactive siblings at @p@ and lifting @p ->* t@ at the active focus.
See Note [Exhaustive lexical focus via typed step lifting].
-}
finish ::
    foreach (sig :: Sig) (f :: ExistsFlag) (k :: Kind) (a :: Ty) (r :: Ty) (p :: Expr) (t :: Expr) (q :: Context) ->
    WfSig sig ->
    FocusCursor sig f k a r p t q ->
    PackedWitness sig [] t (TExists f k a) w ->
    ReleasedFocus sig f k a r p t q
finish sig f k a r p t q ws (FocusCursor dp dt trace db rq) witness =
    case checkedWitness sig f k a t ws dt witness of
        CheckedWitness (Is w) kw ->
            let schema = TExists f k a
                old = EObservedField schema p t
                active = EObservedField schema t t
                qOpen = openContext w old q
                rqOpen = openCtxReady sig w old q rq db
                dOpen = openVisible sig [] k a w old (fill q (EVar Zero)) r kw (TyObservedField witness dp dt trace) db
                eqInit = rStepUnique RSLet (eraseOpenPack w old (fill q (EVar Zero)) db)
             in case openFocus w old q of
                    Refl -> case initialRuntime p q of
                        Refl -> case eraseFill qOpen old of
                            Refl -> case liftSteps sig qOpen old active ws rqOpen dOpen (observedSteps sig [] schema p t trace) of
                                LiftedStep (Is qFinal) _ lifted eqCtx ->
                                    let out = fill qFinal active
                                        dOut = preserveSteps sig (fill qOpen old) out ws dOpen lifted
                                     in case sameSiblings p w old q (eraseTerm p) (eraseTerm t) eqInit of
                                            Refl -> case eqCtx (eraseTerm t) of
                                                Refl -> case eraseFill qFinal active of
                                                    Refl -> ReleasedFocus (Is out) (Is w) dOut Refl (stepsParNom sig [] (fill qOpen old) out lifted)
