{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | The first package required by a single runtime step of a closed body.
module DHCore.Dep.ScopedSelector.Demand (
    PackageAt (..),
    Path (..),
    InField (..),
    ObservedPackage (..),
    Search (..),
    Images (..),
    Shape (..),
    shape,
    First (..),
    first,
    pathBlocked,
) where

import DHCore.Dep.EraseThm.Step
import DHCore.Dep.ScopedSelector.Closing (closeFrames (..), reflectClose)
import DHCore.Dep.Sig (Lookup (..))
import DHCore.Dep.StrictFields
import DHCore.Dep.Prim (PrimLit (LInt))
import DHCore.Dep.Syntax (Expr, SlotTag (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (..))
import GHC.List (List)

-- | A term variable denotes the original package closed under its enclosing frames.
data PackageAt (ps :: List Expr) (i :: Nat) (r :: RTerm) where
    Innermost :: PackageAt (p : ps) Zero (closeFrames ps (eraseTerm p))
    Enclosing :: PackageAt ps i r -> PackageAt (p : ps) (Succ (Succ i)) r

-- | The path to a demanded occurrence in the open evaluation context.
data Path (body :: RTerm) (i :: Nat) where
    Variable :: Path (RVar i) i
    InApp :: Path f i -> Path (RApp f x) i
    InUnbox :: Path f i -> Path (RUnbox f) i
    InCoApp :: Path f i -> Path (RCoApp f) i
    InCase :: Path f i -> Path (RCase f as) i
    InCaseR :: Path f i -> Path (RCaseR f as) i
    InIntAddLeft :: Path a i -> Path (RIntAdd w a b) i
    InIntAddRight :: Path b i -> Path (RIntAdd w (RLit (LInt n)) b) i
    InCaseLit :: Path f i -> Path (RCaseLit f keys as def) i
    InConstructor :: InField ord es i -> Path (RCon d k ord es) i

-- | Earlier strict fields on the path must already be literals in the open body.
data InField (ord :: List SlotTag) (es :: List RTerm) (i :: Nat) where
    StrictHere :: Path e i -> InField (TagPrim : ord) (e : es) i
    PastLiteral :: InField ord es i -> InField (TagPrim : ord) (RLit l : es) i
    PastLazy :: LazySlot t -> InField ord es i -> InField (t : ord) (e : es) i
    PastErased :: ErasedSlot t -> InField ord es i -> InField (t : ord) es i

-- | A package either takes the selected step or supplies an observed head.
data ObservedPackage ps i where
    Cursor :: PackageAt ps i p -> RStep p p' -> ObservedPackage ps i
    Head :: PackageAt ps i p -> RValue p -> ObservedPackage ps i

-- | The traversal finds a local rule or the first package needed to enable the rule.
data Search (ps :: List Expr) (path :: Nat -> Type) (local :: Type) where
    Local :: local -> Search ps path local
    Demand :: path i -> ObservedPackage ps i -> Search ps path local

under :: (a -> b) -> (forall i. p i -> q i) -> Search ps p a -> Search ps q b
under loc _ (Local a) = Local (loc a)
under _ ctx (Demand p h) = Demand (ctx p) h

-- | The reduct is existential until determinism identifies it with an observed step.
data Steps (e :: RTerm) where
    Steps :: RStep e e' -> Steps e

data FieldsStep ord es where
    FieldsStep :: FieldStep RLit RStep ord es fs -> FieldsStep ord es

data Images (ps :: List Expr) (xs :: List RTerm) (ys :: List RTerm) where
    ImageNil :: Images ps [] []
    ImageCons :: Images ps xs ys -> Images ps (x : xs) (closeFrames ps x : ys)

-- Only the demanded children and the constructor order are needed to invert a step.
data Shape (ps :: List Expr) (e :: RTerm) (z :: RTerm) where
    Free :: Shape ps (RVar i) (RVar j)
    Witness :: Shape ps (RVar i) RAbsurd
    Package :: PackageAt ps i z -> Shape ps (RVar i) z
    Lam :: Shape ps (RLam b) (RLam b')
    App :: Shape ps (RApp f a) (RApp (closeFrames ps f) a')
    Box :: Shape ps (RBox b) (RBox b')
    Unbox :: Shape ps (RUnbox f) (RUnbox (closeFrames ps f))
    CoLam :: Shape ps (RCoLam b) (RCoLam b')
    CoApp :: Shape ps (RCoApp f) (RCoApp (closeFrames ps f))
    Con :: Images ps xs ys -> Shape ps (RCon d k ord xs) (RCon d k ord ys)
    Case :: Images ps xs ys -> Shape ps (RCase f xs) (RCase (closeFrames ps f) ys)
    CaseR :: Images ps xs ys -> Shape ps (RCaseR f xs) (RCaseR (closeFrames ps f) ys)
    Let :: Shape ps (RLet a b) (RLet a' b')
    Fix :: Shape ps (RFix b) (RFix b')
    IntAdd :: Shape ps (RIntAdd w a b) (RIntAdd w (closeFrames ps a) (closeFrames ps b))
    CaseLit :: Shape ps (RCaseLit f ks as d) (RCaseLit (closeFrames ps f) ks as' d')
    Lit :: Shape ps (RLit l) (RLit l)
    Absurd :: Shape ps RAbsurd RAbsurd

identityImages :: foreach (xs :: List RTerm) -> Images [] xs xs
identityImages [] = ImageNil
identityImages (_ : xs) = ImageCons (identityImages xs)

type CloseList p xs = substRTerms Zero (eraseTerm p) (substRTerms (Succ Zero) RAbsurd xs)

extendImages :: foreach (p :: Expr) (ps :: List Expr) (xs :: List RTerm) -> Images ps (CloseList p xs) ys -> Images (p : ps) xs ys
extendImages _ _ [] ImageNil = ImageNil
extendImages p ps (_ : xs) (ImageCons rest) = ImageCons (extendImages p ps xs rest)

shape :: foreach (ps :: List Expr) (e :: RTerm) -> Shape ps e (closeFrames ps e)
shape [] e = case e of
    RVar _ -> Free
    RLam _ -> Lam
    RApp _ _ -> App
    RBox _ -> Box
    RUnbox _ -> Unbox
    RCoLam _ -> CoLam
    RCoApp _ -> CoApp
    RCon _ _ _ xs -> Con (identityImages xs)
    RCase _ xs -> Case (identityImages xs)
    RCaseR _ xs -> CaseR (identityImages xs)
    RLet _ _ -> Let
    RFix _ -> Fix
    RIntAdd _ _ _ -> IntAdd
    RCaseLit _ _ _ _ -> CaseLit
    RLit _ -> Lit
    RAbsurd -> Absurd
shape (p : ps) e = extend p ps e (shape ps (substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd e)))

type One p e = substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd e)

extend :: foreach (p :: Expr) (ps :: List Expr) (e :: RTerm) -> Shape ps (One p e) (closeFrames ps (One p e)) -> Shape (p : ps) e (closeFrames (p : ps) e)
extend _ _ (RVar Zero) _ = Package Innermost
extend _ _ (RVar (Succ Zero)) Absurd = Witness
extend _ _ (RVar (Succ (Succ _))) Free = Free
extend _ _ (RVar (Succ (Succ _))) Witness = Witness
extend _ _ (RVar (Succ (Succ _))) (Package at) = Package (Enclosing at)
extend _ _ (RLam _) Lam = Lam
extend _ _ (RApp _ _) App = App
extend _ _ (RBox _) Box = Box
extend _ _ (RUnbox _) Unbox = Unbox
extend _ _ (RCoLam _) CoLam = CoLam
extend _ _ (RCoApp _) CoApp = CoApp
extend p ps (RCon _ _ _ xs) (Con m) = Con (extendImages p ps xs m)
extend p ps (RCase _ xs) (Case m) = Case (extendImages p ps xs m)
extend p ps (RCaseR _ xs) (CaseR m) = CaseR (extendImages p ps xs m)
extend _ _ (RLet _ _) Let = Let
extend _ _ (RFix _) Fix = Fix
extend _ _ (RIntAdd _ _ _) IntAdd = IntAdd
extend _ _ (RCaseLit _ _ _ _) CaseLit = CaseLit
extend _ _ (RLit _) Lit = Lit
extend _ _ RAbsurd Absurd = Absurd

-- The closed alternative index always has an alternative at the same open index.
data At xs i where
    At :: Lookup xs i x -> At xs i

originalArm :: Images ps xs ys -> Lookup ys i a -> At xs i
originalArm ImageNil l = case l of {}
originalArm (ImageCons _) LHere = At LHere
originalArm (ImageCons xs) (LThere l) = case originalArm xs l of At hit -> At (LThere hit)

literal :: Shape ps e (RLit l) -> Search ps (Path e) (e :~: RLit l)
literal Lit = Local Refl
literal (Package at) = Demand Variable (Head at RVLit)

ready :: foreach (ps :: List Expr) (xs :: List RTerm) -> Images ps xs ys -> FieldsReady RLit ord ys -> Search ps (InField ord xs) (FieldsReady RLit ord xs)
ready _ _ _ ReadyEnd = Local ReadyEnd
ready ps xs image (ReadyErased t rest) = under (ReadyErased t) (PastErased t) (ready ps xs image rest)
ready ps (_ : xs) (ImageCons image) (ReadyLazy t rest) = under (ReadyLazy t) (PastLazy t) (ready ps xs image rest)
ready ps (x : xs) (ImageCons image) (ReadyPrim rest) = case literal (shape ps x) of
    Local Refl -> under ReadyPrim PastLiteral (ready ps xs image rest)
    Demand path h -> Demand (StrictHere path) h

liftStep :: (forall a. RStep e a -> Steps f) -> (forall i. Path e i -> Path f i) -> Search ps (Path e) (Steps e) -> Search ps (Path f) (Steps f)
liftStep f = under (\(Steps st) -> f st)

inspect :: foreach (ps :: List Expr) (e :: RTerm) -> Shape ps e z -> RStep z out -> Search ps (Path e) (Steps e)
inspect _ _ (Package at) st = Demand Variable (Cursor at st)
inspect _ _ Free st = case st of {}
inspect _ _ Witness st = case st of {}
inspect _ _ Lam st = case st of {}
inspect _ _ Box st = case st of {}
inspect _ _ CoLam st = case st of {}
inspect _ _ Lit st = case st of {}
inspect _ _ Absurd st = case st of {}
inspect _ _ Let RSLet = Local (Steps RSLet)
inspect _ _ Fix RSFix = Local (Steps RSFix)
inspect ps (RApp f _) App RSBeta = case shape ps f of
    Lam -> Local (Steps RSBeta)
    Package at -> Demand (InApp Variable) (Head at RVLam)
inspect ps (RUnbox f) Unbox RSUnbox = case shape ps f of
    Box -> Local (Steps RSUnbox)
    Package at -> Demand (InUnbox Variable) (Head at RVBox)
inspect ps (RCoApp f) CoApp RSCoBeta = case shape ps f of
    CoLam -> Local (Steps RSCoBeta)
    Package at -> Demand (InCoApp Variable) (Head at RVCoLam)
inspect ps (RIntAdd _ a _) IntAdd (RSIntAddLeft st) =
    liftStep (Steps . RSIntAddLeft) InIntAddLeft (inspect ps a (shape ps a) st)
inspect ps (RIntAdd _ a b) IntAdd (RSIntAddRight st) = case literal (shape ps a) of
    Local Refl -> liftStep (Steps . RSIntAddRight) InIntAddRight (inspect ps b (shape ps b) st)
    Demand path h -> Demand (InIntAddLeft path) h
inspect ps (RIntAdd _ a b) IntAdd RSIntAddValues = case literal (shape ps a) of
    Demand path h -> Demand (InIntAddLeft path) h
    Local Refl -> case literal (shape ps b) of
        Demand path h -> Demand (InIntAddRight path) h
        Local Refl -> Local (Steps RSIntAddValues)
inspect ps (RCaseLit f _ _ _) CaseLit RSLitCase = case literal (shape ps f) of
    Local Refl -> Local (Steps RSLitCase)
    Demand path h -> Demand (InCaseLit path) h
inspect ps (RCase f _) (Case arms) (RSCase closed hit) = case shape ps f of
    Package at -> Demand (InCase Variable) (Head at (RVCon closed))
    Con fields -> case f of
        RCon _ _ _ xs -> case originalArm arms hit of
            At alt -> under (\r -> Steps (RSCase r alt)) (InCase . InConstructor) (ready ps xs fields closed)
inspect ps (RCaseR f _) (CaseR arms) (RSCaseR closed hit) = case shape ps f of
    Package at -> Demand (InCaseR Variable) (Head at (RVCon closed))
    Con fields -> case f of
        RCon _ _ _ xs -> case originalArm arms hit of
            At alt -> under (\r -> Steps (RSCaseR r alt)) (InCaseR . InConstructor) (ready ps xs fields closed)
inspect ps (RApp f _) App (RSAppL st) = liftStep (Steps . RSAppL) InApp (inspect ps f (shape ps f) st)
inspect ps (RUnbox f) Unbox (RSUnboxCong st) = liftStep (Steps . RSUnboxCong) InUnbox (inspect ps f (shape ps f) st)
inspect ps (RCoApp f) CoApp (RSCoAppCong st) = liftStep (Steps . RSCoAppCong) InCoApp (inspect ps f (shape ps f) st)
inspect ps (RCase f _) (Case _) (RSCaseScrut st) = liftStep (Steps . RSCaseScrut) InCase (inspect ps f (shape ps f) st)
inspect ps (RCaseR f _) (CaseR _) (RSCaseRScrut st) = liftStep (Steps . RSCaseRScrut) InCaseR (inspect ps f (shape ps f) st)
inspect ps (RCaseLit f _ _ _) CaseLit (RSCaseLitScrut st) = liftStep (Steps . RSCaseLitScrut) InCaseLit (inspect ps f (shape ps f) st)
inspect ps (RCon _ _ _ es) (Con image) (RSConField st) = under (\(FieldsStep r) -> Steps (RSConField r)) InConstructor (fields ps es image st)

fields :: foreach (ps :: List Expr) (es :: List RTerm) -> Images ps es xs -> FieldStep RLit RStep ord xs ys -> Search ps (InField ord es) (FieldsStep ord es)
fields ps (e : _) (ImageCons _) (FieldHere st) = under (\(Steps s) -> FieldsStep (FieldHere s)) StrictHere (inspect ps e (shape ps e) st)
fields ps (e : es) (ImageCons image) (FieldPastPrim st) = case literal (shape ps e) of
    Local Refl -> under (\(FieldsStep s) -> FieldsStep (FieldPastPrim s)) PastLiteral (fields ps es image st)
    Demand path h -> Demand (StrictHere path) h
fields ps (_ : es) (ImageCons image) (FieldPastLazy t st) = under (\(FieldsStep s) -> FieldsStep (FieldPastLazy t s)) (PastLazy t) (fields ps es image st)
fields ps es image (FieldPastErased t st) = under (\(FieldsStep s) -> FieldsStep (FieldPastErased t s)) (PastErased t) (fields ps es image st)

-- | Which open rule gave the observed target, or which suspended package the rule needed.
data First ps e out where
    BodyStep :: RStep e next -> out :~: closeFrames ps next -> First ps e out
    FirstDemand :: Path e i -> ObservedPackage ps i -> First ps e out

-- | Decompose a closed step through any finite stack of suspended existential openings.
first :: foreach (ps :: List Expr) (e :: RTerm) -> RStep (closeFrames ps e) out -> First ps e out
first ps e st = case inspect ps e (shape ps e) st of
    Local (Steps local) -> BodyStep local (reflectClose ps e local st)
    Demand path h -> FirstDemand path h

-- | A term with a demanded free occurrence has no open head value.
pathNotValue :: Path e i -> RValue e -> Absurd
pathNotValue Variable v = case v of {}
pathNotValue (InApp _) v = case v of {}
pathNotValue (InUnbox _) v = case v of {}
pathNotValue (InCoApp _) v = case v of {}
pathNotValue (InCase _) v = case v of {}
pathNotValue (InCaseR _) v = case v of {}
pathNotValue (InIntAddLeft _) v = case v of {}
pathNotValue (InIntAddRight _) v = case v of {}
pathNotValue (InCaseLit _) v = case v of {}
pathNotValue (InConstructor p) (RVCon r) = fieldNotReady p r

fieldNotReady :: InField ord es i -> FieldsReady RLit ord es -> Absurd
fieldNotReady (StrictHere p) (ReadyPrim _) = pathNotValue p RVLit
fieldNotReady (PastLiteral p) (ReadyPrim r) = fieldNotReady p r
fieldNotReady (PastLazy _ p) (ReadyLazy _ r) = fieldNotReady p r
fieldNotReady (PastErased _ p) (ReadyErased _ r) = fieldNotReady p r
fieldNotReady (PastLazy l _) (ReadyErased e _) = disjointFields e l
fieldNotReady (PastErased e _) (ReadyLazy l _) = disjointFields e l
fieldNotReady (StrictHere _) (ReadyLazy l _) = case l of {}
fieldNotReady (StrictHere _) (ReadyErased e _) = case e of {}
fieldNotReady (PastLiteral _) (ReadyLazy l _) = case l of {}
fieldNotReady (PastLiteral _) (ReadyErased e _) = case e of {}
fieldNotReady (PastLazy l _) (ReadyPrim _) = case l of {}
fieldNotReady (PastErased e _) (ReadyPrim _) = case e of {}

-- | A demand path excludes the local-step branch of 'first'.
pathBlocked :: Path e i -> RStep e out -> Absurd
pathBlocked Variable st = case st of {}
pathBlocked (InApp p) RSBeta = pathNotValue p RVLam
pathBlocked (InApp p) (RSAppL st) = pathBlocked p st
pathBlocked (InUnbox p) RSUnbox = pathNotValue p RVBox
pathBlocked (InUnbox p) (RSUnboxCong st) = pathBlocked p st
pathBlocked (InCoApp p) RSCoBeta = pathNotValue p RVCoLam
pathBlocked (InCoApp p) (RSCoAppCong st) = pathBlocked p st
pathBlocked (InCase p) (RSCase r _) = pathNotValue p (RVCon r)
pathBlocked (InCase p) (RSCaseScrut st) = pathBlocked p st
pathBlocked (InCaseR p) (RSCaseR r _) = pathNotValue p (RVCon r)
pathBlocked (InCaseR p) (RSCaseRScrut st) = pathBlocked p st
pathBlocked (InIntAddLeft p) (RSIntAddLeft st) = pathBlocked p st
pathBlocked (InIntAddLeft p) (RSIntAddRight _) = pathNotValue p RVLit
pathBlocked (InIntAddLeft p) RSIntAddValues = pathNotValue p RVLit
pathBlocked (InIntAddRight _) (RSIntAddLeft st) = case st of {}
pathBlocked (InIntAddRight p) (RSIntAddRight st) = pathBlocked p st
pathBlocked (InIntAddRight p) RSIntAddValues = pathNotValue p RVLit
pathBlocked (InCaseLit p) RSLitCase = pathNotValue p RVLit
pathBlocked (InCaseLit p) (RSCaseLitScrut st) = pathBlocked p st
pathBlocked (InConstructor p) (RSConField st) = fieldBlocked p st

fieldBlocked :: InField ord es i -> FieldStep RLit RStep ord es out -> Absurd
fieldBlocked (StrictHere p) (FieldHere st) = pathBlocked p st
fieldBlocked (StrictHere p) (FieldPastPrim _) = pathNotValue p RVLit
fieldBlocked (PastLiteral _) (FieldHere st) = rValueNoStep RVLit st
fieldBlocked (PastLiteral p) (FieldPastPrim st) = fieldBlocked p st
fieldBlocked (PastLazy _ p) (FieldPastLazy _ st) = fieldBlocked p st
fieldBlocked (PastErased _ p) (FieldPastErased _ st) = fieldBlocked p st
fieldBlocked (PastLazy l _) (FieldPastErased e _) = disjointFields e l
fieldBlocked (PastErased e _) (FieldPastLazy l _) = disjointFields e l
fieldBlocked (StrictHere _) (FieldPastLazy l _) = case l of {}
fieldBlocked (StrictHere _) (FieldPastErased e _) = case e of {}
fieldBlocked (PastLiteral _) (FieldPastLazy l _) = case l of {}
fieldBlocked (PastLiteral _) (FieldPastErased e _) = case e of {}
fieldBlocked (PastLazy l _) (FieldHere _) = case l of {}
fieldBlocked (PastLazy l _) (FieldPastPrim _) = case l of {}
fieldBlocked (PastErased e _) (FieldHere _) = case e of {}
fieldBlocked (PastErased e _) (FieldPastPrim _) = case e of {}
