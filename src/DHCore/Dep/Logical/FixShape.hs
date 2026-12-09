{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Recognize the recursor-shaped fixed points of PLAN Slice 15 D1 in
imported terms.

See Note [Recognizing recursor-shaped fixed points].
-}
module DHCore.Dep.Logical.FixShape (
    NatFixParts (..),
    natFixOf,
    natFixParts,
    FixArrow (..),
    fixArrow,
) where

import DHCore.Dep.Desc (Arg4 (..), Tm4 (..), VarSort (..))
import DHCore.Dep.Eq (eqE)
import DHCore.Dep.Logical.FixNatSyntax (LamB (..), natFixN)
import DHCore.Dep.Syntax (Co (..), Expr (..), RArg (..), Repl (..), TermMode, Ty (..), substE, substTy, unitBody)
import DHCore.Dep.Syntax.Desc (SynTag (..), fromDescE, toDescE)
import Data.Nat.Dependent (Nat (..), plus)
import GHC.List (List)

{- Note [Recognizing recursor-shaped fixed points]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
PLAN Slice 15 D1, step 2. The D1 rule types a fixed point of the form
'natFixN' from the arguments of 'natFixN'. In the step argument @s@, the
induction hypothesis @ih@ is at index 0. The kernel computes the step
branch as @s[rec pred / ih]@ with its own substitution. An imported term
contains the branch, not @s@. 'natFixParts' finds the arguments. It
proves nothing: it rebuilds the term with 'natFixN' and compares the
result with the input. The D1 rule checks the arguments again.

The search has three parts:

* The leading lambdas give the binders. The annotations of the binders
  after @x@ must not mention @rec@.
* The zero branch must not mention @rec@.
* 'abstractRec' finds @s@ in the step branch. It replaces each call
  @rec pred@ by @ih@, and it moves the other variables to make room for
  @ih@. A call in a term position becomes @EVar ih@. A call in a type
  position, @TTm (rec pred)@, becomes @TVar ih@. The kernel substitutes
  @reflect (rec pred)@ for @TVar ih@, and 'KTm' accepts only the form
  that 'reflect' gives ('reflect' of @EVar ih@ is @TVar ih@). Any other
  occurrence of @rec@, in a variable of any sort, makes the search fail.

To remove @rec@ from the zero branch and from the binder annotations,
the search substitutes a closed term for @rec@. If @rec@ occurs, the
closed term stays in the rebuilt term, and the comparison fails.

'abstractRec' works on the generic spine of "DHCore.Dep.Desc", so it
counts every binder of every sort. A coercion binder also moves the
indices (funext review 7a, R7-6). Review 7a also defines the negative
controls of PLAN: @rec x@ in a coercion, in a type, or in the 'ECaseR'
index fails, and @rec pred@ under a term, a coercion or a type binder
passes.

'natFixN' takes the multiplicity and the annotation of @x@, the case
multiplicity, the return type, and the multiplicity and the annotation
of @pred@ without a change. So the comparison does not show that these
do not mention @rec@. The D1 rule decides that (step 3).

Coverage gaps. The search fails on these shapes for now:

* a leading retained lambda ('ELamR'), and the retained forms of the
  case ('ECaseR', and an equation 'ECoLam' at the head of each
  alternative). The fork's Core of a proof such as @plusZ@ has these
  forms (D1 step 4);
* a recursion argument @x@ that is not the first binder;
* a call @rec \@t pred@ with a type argument.

A rejected shape is a gap in coverage, not a soundness problem: the D1
rule does not trust the search.

'fixArrow' reads the parts of the type that 'LTyFixNat' needs: the flags
of the first arrow, the binder types @cbs@ of the next arrows (one for each
binder of the telescope), and the result type @rB@. The recognizer in
"DHCore.Dep.Hilbert.SystemTCompile" checks with 'eqE' that the term is
'natFixN' with the telescope @telLift 1 cbs@, and with 'eqTy' that the type
is the arrow type of the rule.
-}

-- | The arguments of 'natFixN', in its order.
data NatFixParts = MkNatFixParts Nat Ty TermMode Ty (List LamB) Ty Ty Expr TermMode Ty Ty Expr

-- | The fixed point that the arguments describe.
natFixOf :: NatFixParts -> Expr
natFixOf (MkNatFixParts d a tm mp bs q r z tm2 mp2 a2 s) = natFixN d a tm mp bs q r z tm2 mp2 a2 s

{- | The arguments of a recursor-shaped fixed point, if the term has that
shape. 'natFixOf' of the result gives the term back. See
Note [Recognizing recursor-shaped fixed points].
-}
natFixParts :: Expr -> Maybe NatFixParts
natFixParts e = case e of
    EFix a (ELam tm mp (TCon d) body) -> case lamsBody body of
        ECase q (EVar n) r [z0, ELam tm2 mp2 a2 t] -> case abstractRec (Succ (Succ n)) Zero (toDescE t) of
            Just s ->
                checkParts
                    e
                    (MkNatFixParts d a tm mp (unshiftLamBs (Succ Zero) (lamsBinders body)) q r (substE (Succ n) closedRepl z0) tm2 mp2 a2 (fromDescE s))
            Nothing -> Nothing
        _ -> Nothing
    _ -> Nothing

{- | The arguments, if they rebuild the term. The check uses 'eqE', because
the derived equality of 'Expr' is not total for the totality checker.
-}
checkParts :: Expr -> NatFixParts -> Maybe NatFixParts
checkParts e p = case eqE (natFixOf p) e of
    Just _ -> Just p
    Nothing -> Nothing

-- | The parts of the type of a fixed point, in the order of 'LTyFixNat': @tmA@, @mfA@, @mpA@, @cbs@ and @rB@.
data FixArrow = MkFixArrow TermMode Ty Ty (List LamB) Ty

{- | The parts of an arrow type with one more arrow after the first for each
binder of @bs@. See Note [Recognizing recursor-shaped fixed points].
-}
fixArrow :: List LamB -> Ty -> Maybe FixArrow
fixArrow bs (TArr tmA mfA mpA _ t) = case arrowsAfter bs t of
    Just (MkArrows cbs rB) -> Just (MkFixArrow tmA mfA mpA cbs rB)
    Nothing -> Nothing
fixArrow _ _ = Nothing

-- | Binder types and a result type.
data Arrows = MkArrows (List LamB) Ty

-- | The binder types of the next arrows, one for each binder of @bs@, and the result type.
arrowsAfter :: List LamB -> Ty -> Maybe Arrows
arrowsAfter [] t = Just (MkArrows [] t)
arrowsAfter (_ : bs) (TArr tm _ mp a t) = case arrowsAfter bs t of
    Just (MkArrows cbs r) -> Just (MkArrows (MkLamB tm mp a : cbs) r)
    Nothing -> Nothing
arrowsAfter (_ : _) _ = Nothing

-- | The binders of the leading lambdas.
lamsBinders :: Expr -> List LamB
lamsBinders (ELam tm mp a b) = MkLamB tm mp a : lamsBinders b
lamsBinders _ = []

-- | The body under the leading lambdas.
lamsBody :: Expr -> Expr
lamsBody (ELam _ _ _ b) = lamsBody b
lamsBody e = e

-- | Remove @rec@ from the binder annotations. The first binder has @rec@ at index @c@.
unshiftLamBs :: Nat -> List LamB -> List LamB
unshiftLamBs _ [] = []
unshiftLamBs c (MkLamB tm mp a : bs) = MkLamB tm (substTy c closedRepl mp) (substTy c closedRepl a) : unshiftLamBs (Succ c) bs

-- | A closed replacement. If the removed variable occurs, the rebuilt term differs.
closedRepl :: Repl
closedRepl = Repl unitBody (RANom (CoRefl unitBody)) (ETy unitBody)

{- | Replace each call @rec pred@ by @ih@. @pred@ is at index @d@, @rec@ is
at index @d + k@, and @d@ counts the binders crossed in the branch. The
result has @ih@ at index @d@. Nothing if @rec@ occurs in another form.
-}
abstractRec :: Nat -> Nat -> Tm4 SynTag -> Maybe (Tm4 SynTag)
abstractRec k d (DCon STTm [AOne (DCon SEApp [AOne (DVar VEx f), AOne (DVar VEx p)])])
    | isRecCall k d f p = Just (DVar VTy d)
abstractRec k d (DCon SEApp [AOne (DVar VEx f), AOne (DVar VEx p)])
    | isRecCall k d f p = Just (DVar VEx d)
abstractRec k d (DVar v x) = fmap (DVar v) (abstractVar k d x)
abstractRec k d (DCon tag args) = fmap (DCon tag) (abstractArgs k d args)

-- | Whether @f p@ is the call @rec pred@ under @d@ binders.
isRecCall :: Nat -> Nat -> Nat -> Nat -> Bool
isRecCall k d f p = f == plus d k && p == d

-- | 'abstractRec' on each constructor field.
abstractArgs :: Nat -> Nat -> List (Arg4 SynTag) -> Maybe (List (Arg4 SynTag))
abstractArgs _ _ [] = Just []
abstractArgs k d (a : as) = case abstractArg k d a of
    Just a' -> fmap (a' :) (abstractArgs k d as)
    Nothing -> Nothing

-- | 'abstractRec' on one constructor field.
abstractArg :: Nat -> Nat -> Arg4 SynTag -> Maybe (Arg4 SynTag)
abstractArg k d (AOne t) = fmap AOne (abstractRec k d t)
abstractArg k d (AMany ts) = fmap AMany (abstractTms k d ts)
abstractArg k d (AUnder a) = fmap AUnder (abstractArg k (Succ d) a)

-- | 'abstractRec' on each term of a list.
abstractTms :: Nat -> Nat -> List (Tm4 SynTag) -> Maybe (List (Tm4 SynTag))
abstractTms _ _ [] = Just []
abstractTms k d (t : ts) = case abstractRec k d t of
    Just t' -> fmap (t' :) (abstractTms k d ts)
    Nothing -> Nothing

{- | The new index of a variable under @d@ binders. A bound variable keeps
its index. Outside the branch, see 'abstractFree'.
-}
abstractVar :: Nat -> Nat -> Nat -> Maybe Nat
abstractVar k Zero x = abstractFree k x
abstractVar _ (Succ _) Zero = Just Zero
abstractVar k (Succ d) (Succ x) = fmap Succ (abstractVar k d x)

{- | The new index of a variable outside the branch. @rec@ is at @k@ and
fails. A variable below @k@ moves up by one for @ih@. A variable above
@k@ keeps its index, because @rec@ goes away.
-}
abstractFree :: Nat -> Nat -> Maybe Nat
abstractFree Zero Zero = Nothing
abstractFree Zero (Succ x) = Just (Succ x)
abstractFree (Succ _) Zero = Just (Succ Zero)
abstractFree (Succ k) (Succ x) = fmap Succ (abstractFree k x)
