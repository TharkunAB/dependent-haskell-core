{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The kernel type checker. It decides the judgment of "DHCore.Typing".

'synth' is sound and complete by construction: a success carries a typing
derivation, and a failure carries a refutation of every derivation.
-}
module DHCore.Check (
    decLt (..),
    LookupDec (..),
    lookupDec (..),
    lookupUnique,
    decWfTy (..),
    decWfArgs (..),
    typeUnique (..),
    SynthDec (..),
    synth (..),
    check (..),
    checkArgs (..),
    checkAlts (..),
    synthClosed (..),
    decWfSig (..),
    Checked (..),
    checkClosed (..),
    accepts (..),
    forceDeriv (..),
    forceWfDecls (..),
    derivSize (..),
    wfDeclsSize (..),
) where

import DHCore.Expr (Expr (..))
import DHCore.Type (Ty (..), decEqTy, instTy, shiftTys, substParamsList)
import DHCore.Typing
import Data.Decision (Dec (..), Not)
import Data.List.Dependent.All (lookupUnique)
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (decLT)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Decide @x < n@.
decLt :: foreach (x :: Nat) (n :: Nat) -> Dec (LTNat x n)
decLt = decLT

{- | The result of a list lookup: an element with evidence, or a refutation
for every element.
-}
data LookupDec (xs :: List a) (i :: Nat) where
    Found :: foreach (x :: a) -> Lookup xs i x -> LookupDec xs i
    Missing :: (forall (x :: a). Not (Lookup xs i x)) -> LookupDec xs i

-- | Look up a position in a list.
lookupDec :: forall a. foreach (xs :: List a) (i :: Nat) -> LookupDec xs i
lookupDec [] _ = Missing (\case {})
lookupDec (x : _) Zero = Found x LHere
lookupDec (_ : xs) (Succ i) = case lookupDec xs i of
    Found x p -> Found x (LThere p)
    Missing np -> Missing (\case LThere p -> np p)

-- | Decide whether a type is well formed.
decWfTy :: foreach (sig :: Sig) (n :: Nat) (t :: Ty) -> Dec (WfTy sig n t)
decWfTy _ n (TVar x) = case decLt x n of
    Yes p -> Yes (WfVar p)
    No np -> No (\case WfVar p -> np p)
decWfTy sig n (TArr a b) = case decWfTy sig n a of
    No na -> No (\case WfArr pa _ -> na pa)
    Yes pa -> case decWfTy sig n b of
        No nb -> No (\case WfArr _ pb -> nb pb)
        Yes pb -> Yes (WfArr pa pb)
decWfTy sig n (TAll b) = case decWfTy sig (Succ n) b of
    No nb -> No (\case WfAll pb -> nb pb)
    Yes pb -> Yes (WfAll pb)
decWfTy sig n (TCon d ts) = case lookupDec sig d of
    Missing nd -> No (\case WfCon l _ -> nd l)
    Found decl l -> case decl of
        MkDecl k _ -> case decWfArgs sig n ts k of
            Yes wa -> Yes (WfCon l wa)
            No na -> No (\case WfCon l' wa -> case lookupUnique l l' of Refl -> na wa)

-- | Decide whether a list has @k@ well-formed types.
decWfArgs :: foreach (sig :: Sig) (n :: Nat) (ts :: List Ty) (k :: Nat) -> Dec (WfArgs sig n ts k)
decWfArgs _ _ [] Zero = Yes WfNil
decWfArgs _ _ [] (Succ _) = No (\case {})
decWfArgs _ _ (_ : _) Zero = No (\case {})
decWfArgs sig n (t : ts) (Succ k) = case decWfTy sig n t of
    No nt -> No (\case WfCons wt _ -> nt wt)
    Yes wt -> case decWfArgs sig n ts k of
        No nts -> No (\case WfCons _ wts -> nts wts)
        Yes wts -> Yes (WfCons wt wts)

{- | An expression has at most one type. The completeness of 'synth' uses
this lemma. Retaining the expression avoids incomplete-pattern fallbacks in
@-O0@ Core.
-}
typeUnique :: foreach (e :: Expr) -> HasType sig n g e a -> HasType sig n g e b -> a :~: b
typeUnique (EVar _) (TyVar p) (TyVar q) = lookupUnique p q
typeUnique (ELam _ body) (TyLam _ d) (TyLam _ d') = case typeUnique body d d' of Refl -> Refl
typeUnique (EApp f _) (TyApp df _) (TyApp df' _) = case typeUnique f df df' of Refl -> Refl
typeUnique (ETLam body) (TyTLam d) (TyTLam d') = case typeUnique body d d' of Refl -> Refl
typeUnique (ETApp e _) (TyTApp _ d) (TyTApp _ d') = case typeUnique e d d' of Refl -> Refl
typeUnique (ECon _ _ _ _) TyCon{} TyCon{} = Refl
typeUnique (ECase _ _ _) TyCase{} TyCase{} = Refl
typeUnique (ELet _ _ b) (TyLet _ _ d) (TyLet _ _ d') = typeUnique b d d'
typeUnique (EFix _ _) TyFix{} TyFix{} = Refl

{- | The result of type synthesis: a type with a derivation, or a refutation
for every type.
-}
data SynthDec (sig :: Sig) (n :: Nat) (g :: List Ty) (e :: Expr) where
    Typed :: foreach (a :: Ty) -> HasType sig n g e a -> SynthDec sig n g e
    Untypable :: (forall (a :: Ty). Not (HasType sig n g e a)) -> SynthDec sig n g e

-- | Synthesize the type of an expression.
synth :: foreach (sig :: Sig) (n :: Nat) (g :: List Ty) (e :: Expr) -> SynthDec sig n g e
synth _ _ g (EVar x) = case lookupDec g x of
    Found a p -> Typed a (TyVar p)
    Missing np -> Untypable (\case TyVar p -> np p)
synth sig n g (ELam a body) = case decWfTy sig n a of
    No na -> Untypable (\case TyLam wa _ -> na wa)
    Yes wa -> case synth sig n (a : g) body of
        Typed b d -> Typed (TArr a b) (TyLam wa d)
        Untypable nd -> Untypable (\case TyLam _ d -> nd d)
synth sig n g (EApp f e) = case synth sig n g f of
    Untypable nf -> Untypable (\case TyApp df _ -> nf df)
    Typed tf df -> case tf of
        TVar _ -> Untypable (\case TyApp df' _ -> case typeUnique f df df' of {})
        TAll _ -> Untypable (\case TyApp df' _ -> case typeUnique f df df' of {})
        TCon _ _ -> Untypable (\case TyApp df' _ -> case typeUnique f df df' of {})
        TArr a b -> case check sig n g e a of
            Yes de -> Typed b (TyApp df de)
            No ne -> Untypable (\case TyApp df' de' -> case typeUnique f df df' of Refl -> ne de')
synth sig n g (ETLam body) = case synth sig (Succ n) (shiftTys Zero g) body of
    Typed b d -> Typed (TAll b) (TyTLam d)
    Untypable nd -> Untypable (\case TyTLam d -> nd d)
synth sig n g (ETApp e t) = case decWfTy sig n t of
    No nt -> Untypable (\case TyTApp wt _ -> nt wt)
    Yes wt -> case synth sig n g e of
        Untypable ne -> Untypable (\case TyTApp _ d -> ne d)
        Typed te de -> case te of
            TAll b -> Typed (instTy b t) (TyTApp wt de)
            TVar _ -> Untypable (\case TyTApp _ d -> case typeUnique e de d of {})
            TArr _ _ -> Untypable (\case TyTApp _ d -> case typeUnique e de d of {})
            TCon _ _ -> Untypable (\case TyTApp _ d -> case typeUnique e de d of {})
synth sig n g (ECon d i ts es) = case lookupDec sig d of
    Missing nd -> Untypable (\case TyCon l _ _ _ -> nd l)
    Found decl l -> case decl of
        MkDecl k cs -> case lookupDec cs i of
            Missing nc ->
                Untypable (\case TyCon l' lc _ _ -> case lookupUnique l l' of Refl -> nc lc)
            Found fs lc -> case decWfArgs sig n ts k of
                No na ->
                    Untypable (\case TyCon l' _ wa _ -> case lookupUnique l l' of Refl -> na wa)
                Yes wa -> case checkArgs sig n g es (substParamsList ts fs) of
                    Yes args -> Typed (TCon d ts) (TyCon l lc wa args)
                    No nargs ->
                        Untypable
                            ( \case
                                TyCon l' lc' _ args -> case lookupUnique l l' of
                                    Refl -> case lookupUnique lc lc' of
                                        Refl -> nargs args
                            )
synth sig n g (ECase e r alts) = case decWfTy sig n r of
    No nr -> Untypable (\case TyCase _ _ _ wr _ -> nr wr)
    Yes wr -> case synth sig n g e of
        Untypable ne -> Untypable (\case TyCase de _ _ _ _ -> ne de)
        Typed te de -> case te of
            TVar _ -> Untypable (\case TyCase de' _ _ _ _ -> case typeUnique e de de' of {})
            TArr _ _ -> Untypable (\case TyCase de' _ _ _ _ -> case typeUnique e de de' of {})
            TAll _ -> Untypable (\case TyCase de' _ _ _ _ -> case typeUnique e de de' of {})
            TCon d ts -> case lookupDec sig d of
                Missing nd ->
                    Untypable (\case TyCase de' l _ _ _ -> case typeUnique e de de' of Refl -> nd l)
                Found decl l -> case decl of
                    MkDecl k cs -> case decWfArgs sig n ts k of
                        No na ->
                            Untypable
                                ( \case
                                    TyCase de' l' wa _ _ -> case typeUnique e de de' of
                                        Refl -> case lookupUnique l l' of
                                            Refl -> na wa
                                )
                        Yes wa -> case checkAlts sig n g alts cs ts r of
                            Yes ok -> Typed r (TyCase de l wa wr ok)
                            No nok ->
                                Untypable
                                    ( \case
                                        TyCase de' l' _ _ ok -> case typeUnique e de de' of
                                            Refl -> case lookupUnique l l' of
                                                Refl -> nok ok
                                    )
synth sig n g (ELet a e b) = case decWfTy sig n a of
    No na -> Untypable (\case TyLet wa _ _ -> na wa)
    Yes wa -> case check sig n g e a of
        No ne -> Untypable (\case TyLet _ de _ -> ne de)
        Yes de -> case synth sig n (a : g) b of
            Untypable nb -> Untypable (\case TyLet _ _ db -> nb db)
            Typed r db -> Typed r (TyLet wa de db)
synth sig n g (EFix a e) = case decWfTy sig n a of
    No na -> Untypable (\case TyFix wa _ -> na wa)
    Yes wa -> case check sig n (a : g) e a of
        No ne -> Untypable (\case TyFix _ de -> ne de)
        Yes de -> Typed a (TyFix wa de)

-- | Check an expression against a type.
check :: foreach (sig :: Sig) (n :: Nat) (g :: List Ty) (e :: Expr) (a :: Ty) -> Dec (HasType sig n g e a)
check sig n g e a = case synth sig n g e of
    Untypable ne -> No ne
    Typed a' d -> case decEqTy a a' of
        Yes Refl -> Yes d
        No neq -> No (\d' -> neq (typeUnique e d' d))

-- | Check a list of expressions against a list of types.
checkArgs ::
    foreach (sig :: Sig) (n :: Nat) (g :: List Ty) (es :: List Expr) (ts :: List Ty) ->
    Dec (ArgsOk sig n g es ts)
checkArgs _ _ _ [] [] = Yes ArgsNil
checkArgs _ _ _ [] (_ : _) = No (\case {})
checkArgs _ _ _ (_ : _) [] = No (\case {})
checkArgs sig n g (e : es) (t : ts) = case check sig n g e t of
    No ne -> No (\case ArgsCons d _ -> ne d)
    Yes d -> case checkArgs sig n g es ts of
        No nds -> No (\case ArgsCons _ ds -> nds ds)
        Yes ds -> Yes (ArgsCons d ds)

{- | Check the alternatives of a case expression against the constructors of
the scrutinee type.
-}
checkAlts ::
    foreach
        (sig :: Sig)
        (n :: Nat)
        (g :: List Ty)
        (alts :: List Expr)
        (cs :: List (List Ty))
        (ts :: List Ty)
        (r :: Ty) ->
    Dec (AltsOk sig n g alts cs ts r)
checkAlts _ _ _ [] [] _ _ = Yes AltsNil
checkAlts _ _ _ [] (_ : _) _ _ = No (\case {})
checkAlts _ _ _ (_ : _) [] _ _ = No (\case {})
checkAlts sig n g (alt : alts) (fs : cs) ts r =
    case check sig n g alt (arrows (substParamsList ts fs) r) of
        No na -> No (\case AltsCons d _ -> na d)
        Yes d -> case checkAlts sig n g alts cs ts r of
            No nds -> No (\case AltsCons _ ds -> nds ds)
            Yes ds -> Yes (AltsCons d ds)

{- | Synthesize the type of a closed expression. The signature must be well
formed; 'checkClosed' also checks it. See Note [Well-formed signatures] in
"DHCore.Typing".
-}
synthClosed :: foreach (sig :: Sig) (e :: Expr) -> SynthDec sig Zero [] e
synthClosed sig e = synth sig Zero [] e

-- | Decide whether field types are well formed with @k@ type variables.
decWfFields :: foreach (sig :: Sig) (k :: Nat) (fs :: List Ty) -> Dec (WfFields sig k fs)
decWfFields _ _ [] = Yes WfFieldsNil
decWfFields sig k (f : fs) = case decWfTy sig k f of
    No nf -> No (\case WfFieldsCons wf _ -> nf wf)
    Yes wf -> case decWfFields sig k fs of
        No nfs -> No (\case WfFieldsCons _ wfs -> nfs wfs)
        Yes wfs -> Yes (WfFieldsCons wf wfs)

-- | Decide whether the constructors of a declaration are well formed.
decWfCons :: foreach (sig :: Sig) (k :: Nat) (cs :: List (List Ty)) -> Dec (WfCons sig k cs)
decWfCons _ _ [] = Yes WfConsNil
decWfCons sig k (fs : cs) = case decWfFields sig k fs of
    No nfs -> No (\case WfConsCons wfs _ -> nfs wfs)
    Yes wfs -> case decWfCons sig k cs of
        No ncs -> No (\case WfConsCons _ wcs -> ncs wcs)
        Yes wcs -> Yes (WfConsCons wfs wcs)

-- | Decide whether declarations are well formed in a signature.
decWfDecls :: foreach (sig :: Sig) (ds :: List Decl) -> Dec (WfDecls sig ds)
decWfDecls _ [] = Yes WfDeclsNil
decWfDecls sig (MkDecl k cs : ds) = case decWfCons sig k cs of
    No ncs -> No (\case WfDeclsCons wcs _ -> ncs wcs)
    Yes wcs -> case decWfDecls sig ds of
        No nds -> No (\case WfDeclsCons _ wds -> nds wds)
        Yes wds -> Yes (WfDeclsCons wcs wds)

-- | Decide whether a signature is well formed.
decWfSig :: foreach (sig :: Sig) -> Dec (WfSig sig)
decWfSig sig = decWfDecls sig sig

{- | The result of the kernel on a closed program: a refutation that the
signature is well formed, or a well-formed signature and the result of
type synthesis.
-}
data Checked (sig :: Sig) (e :: Expr) where
    IllFormedSig :: Not (WfSig sig) -> Checked sig e
    WellFormed :: WfSig sig -> SynthDec sig Zero [] e -> Checked sig e

{- | The entry point of the kernel: check the signature, then synthesize the
type of a closed expression.
-}
checkClosed :: foreach (sig :: Sig) (e :: Expr) -> Checked sig e
checkClosed sig e = case decWfSig sig of
    No nsig -> IllFormedSig nsig
    Yes wsig -> WellFormed wsig (synthClosed sig e)

{- | Whether the kernel accepts a closed program. Forces the derivations with
purely algebraic 'Bool' operations (avoiding primitive 'Int' operations so
exported @.ohs@ closures carry zero assumed bindings). A type can call this
function: GHC then runs the kernel at compile time. See test/CompileTime.hs
and Note [Forcing derivations].
-}
accepts :: Sig -> Expr -> Bool
accepts sig e = case checkClosed sig e of
    WellFormed w (Typed _ d) -> andB (forceWfDecls w) (forceDeriv d)
    _ -> False

-- | Strict conjunction on 'Bool'.
andB :: Bool -> Bool -> Bool
andB False _ = False
andB True b = b

-- | Force a typing derivation without primitive 'Int' operations.
forceDeriv :: HasType sig n g e a -> Bool
forceDeriv (TyVar p) = forceLookup p
forceDeriv (TyLam w d) = andB (forceWfTy w) (forceDeriv d)
forceDeriv (TyApp f e) = andB (forceDeriv f) (forceDeriv e)
forceDeriv (TyTLam d) = forceDeriv d
forceDeriv (TyTApp w d) = andB (forceWfTy w) (forceDeriv d)
forceDeriv (TyCon l lc wa args) =
    andB (forceLookup l) (andB (forceLookup lc) (andB (forceWfArgs wa) (forceArgs args)))
forceDeriv (TyCase d l wa w ok) =
    andB (forceDeriv d) (andB (forceLookup l) (andB (forceWfArgs wa) (andB (forceWfTy w) (forceAlts ok))))
forceDeriv (TyLet w d b) = andB (forceWfTy w) (andB (forceDeriv d) (forceDeriv b))
forceDeriv (TyFix w d) = andB (forceWfTy w) (forceDeriv d)

-- | Force a signature derivation without primitive 'Int' operations.
forceWfDecls :: WfDecls sig ds -> Bool
forceWfDecls WfDeclsNil = True
forceWfDecls (WfDeclsCons cs ds) = andB (forceWfCons cs) (forceWfDecls ds)

-- | Force constructor derivations for a declaration.
forceWfCons :: WfCons sig k cs -> Bool
forceWfCons WfConsNil = True
forceWfCons (WfConsCons fs cs) = andB (forceWfFields fs) (forceWfCons cs)

-- | Force field type derivations.
forceWfFields :: WfFields sig k fs -> Bool
forceWfFields WfFieldsNil = True
forceWfFields (WfFieldsCons f fs) = andB (forceWfTy f) (forceWfFields fs)

-- | Force constructor argument derivations.
forceArgs :: ArgsOk sig n g es ts -> Bool
forceArgs ArgsNil = True
forceArgs (ArgsCons d ds) = andB (forceDeriv d) (forceArgs ds)

-- | Force case alternative derivations.
forceAlts :: AltsOk sig n g alts cs ts r -> Bool
forceAlts AltsNil = True
forceAlts (AltsCons d ds) = andB (forceDeriv d) (forceAlts ds)

-- | Force a type well-formedness derivation.
forceWfTy :: WfTy sig n t -> Bool
forceWfTy (WfVar p) = forceLE p
forceWfTy (WfArr a b) = andB (forceWfTy a) (forceWfTy b)
forceWfTy (WfAll b) = forceWfTy b
forceWfTy (WfCon l wa) = andB (forceLookup l) (forceWfArgs wa)

-- | Force type argument well-formedness derivations.
forceWfArgs :: WfArgs sig n ts k -> Bool
forceWfArgs WfNil = True
forceWfArgs (WfCons w ws) = andB (forceWfTy w) (forceWfArgs ws)

-- | Force a list lookup derivation.
forceLookup :: Lookup xs i x -> Bool
forceLookup LHere = True
forceLookup (LThere p) = forceLookup p

-- | Force an order derivation.
forceLE :: LE x n -> Bool
forceLE LEZero = True
forceLE (LESucc p) = forceLE p

{- Note [Forcing derivations]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Haskell is lazy and partial. The expression @Typed a undefined@ has the type
@SynthDec sig n g e@, so the type of 'synth' alone does not prove that a
typing derivation exists. A derivation is evidence only when it is a total
value. A client that trusts a result of 'synth' must force the whole
derivation, for example with 'derivSize'. A refutation in 'Untypable' is a
function, and a client cannot force it in the same way.
-}

{- | The number of rule applications in a derivation. The result forces the
whole derivation. See Note [Forcing derivations].
-}
derivSize :: HasType sig n g e a -> Int
derivSize (TyVar p) = 1 + lookupSize p
derivSize (TyLam w d) = 1 + wfSize w + derivSize d
derivSize (TyApp f e) = 1 + derivSize f + derivSize e
derivSize (TyTLam d) = 1 + derivSize d
derivSize (TyTApp w d) = 1 + wfSize w + derivSize d
derivSize (TyCon l lc wa args) = 1 + lookupSize l + lookupSize lc + wfArgsSize wa + argsSize args
derivSize (TyCase d l wa w ok) = 1 + derivSize d + lookupSize l + wfArgsSize wa + wfSize w + altsSize ok
derivSize (TyLet w d b) = 1 + wfSize w + derivSize d + derivSize b
derivSize (TyFix w d) = 1 + wfSize w + derivSize d

{- | The size of a signature derivation. The result forces the whole
derivation.
-}
wfDeclsSize :: WfDecls sig ds -> Int
wfDeclsSize WfDeclsNil = 1
wfDeclsSize (WfDeclsCons cs ds) = 1 + wfConsSize cs + wfDeclsSize ds

-- | The size of the derivations for the constructors of a declaration.
wfConsSize :: WfCons sig k cs -> Int
wfConsSize WfConsNil = 1
wfConsSize (WfConsCons fs cs) = 1 + wfFieldsSize fs + wfConsSize cs

-- | The size of the derivations for field types.
wfFieldsSize :: WfFields sig k fs -> Int
wfFieldsSize WfFieldsNil = 1
wfFieldsSize (WfFieldsCons f fs) = 1 + wfSize f + wfFieldsSize fs

-- | The size of the derivations for constructor arguments.
argsSize :: ArgsOk sig n g es ts -> Int
argsSize ArgsNil = 1
argsSize (ArgsCons d ds) = 1 + derivSize d + argsSize ds

-- | The size of the derivations for case alternatives.
altsSize :: AltsOk sig n g alts cs ts r -> Int
altsSize AltsNil = 1
altsSize (AltsCons d ds) = 1 + derivSize d + altsSize ds

-- | The size of a well-formedness derivation.
wfSize :: WfTy sig n t -> Int
wfSize (WfVar p) = 1 + leSize p
wfSize (WfArr a b) = 1 + wfSize a + wfSize b
wfSize (WfAll b) = 1 + wfSize b
wfSize (WfCon l wa) = 1 + lookupSize l + wfArgsSize wa

-- | The size of a well-formedness derivation for type arguments.
wfArgsSize :: WfArgs sig n ts k -> Int
wfArgsSize WfNil = 1
wfArgsSize (WfCons w ws) = 1 + wfSize w + wfArgsSize ws

-- | The size of a lookup derivation.
lookupSize :: Lookup xs i x -> Int
lookupSize LHere = 1
lookupSize (LThere p) = 1 + lookupSize p

-- | The size of an order derivation.
leSize :: LE x n -> Int
leSize LEZero = 1
leSize (LESucc p) = 1 + leSize p
