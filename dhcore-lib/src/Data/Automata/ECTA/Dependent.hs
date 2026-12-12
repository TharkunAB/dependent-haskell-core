{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ListTuplePuns #-}

{- | A finite equality-constrained tree automaton.

The automaton below builds pairs of leaves labelled zero or one and requires
the two children to be equal. Its two results are @(0, 0)@ and @(1, 1)@.

@
import Data.Automata.ECTA.Dependent

leaves = Union (Transition 0 [] []) (Transition 1 [] [])
pairs = Transition 2 [leaves, leaves] (equalClass [[0], [1]])
results = terms pairs
@

A transition can contain any number of child automata. This model has finite
syntax. Its union and intersection constructors combine languages as sets.
-}
module Data.Automata.ECTA.Dependent (
    Tree (..),
    Path,
    PathEquality (..),
    equalClass,
    ECTA (..),
    AtPath (..),
    Subtree (..),
    subtreeAt,
    decideTree,
    EqualAt (..),
    decideEquality,
    Accepts (..),
    decideAccepts,
    accepts,
    Distinct (..),
    Enumeration (..),
    enumerationSound,
    enumerate,
    terms,
) where

import Data.Decision (Dec (..), decToBool)
import Data.Kind (Type)
import Data.List.Dependent ((++) (..))
import Data.List.Dependent.All (
    All (..),
    All2 (..),
    Any (..),
    Elem,
    Lookup (..),
    decAll,
    decAll2,
    lookupAll,
    lookupUnique,
 )
import Data.Nat.Dependent (Nat (..), eqNat)
import Data.Nat.Dependent.Properties (decEqNat)
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void, absurd)
import Prelude hiding ((++))

-- | An ordered tree over natural-number labels.
data Tree = Node Nat [Tree]

-- | Child positions from the root, with the first child at zero.
type Path = [Nat]

{- | Require two paths in a transition's result tree to reach equal subtrees.
A reflexive pair requires that its path exists.
-}
data PathEquality = EqualPaths Path Path

{- | Build the equality requirements of a class as in CFTA.
A class with fewer than two distinct paths adds no requirements. For any
other class, compare its first path with each different member.
-}
equalClass :: [Path] -> [PathEquality]
equalClass [] = []
equalClass (first : paths) = pairs paths
  where
    pairs [] = []
    pairs (p : ps)
        | samePath first p = pairs ps
        | otherwise = EqualPaths first p : pairs ps

-- | Compare two ordered paths by their child positions.
samePath :: Path -> Path -> Bool
samePath [] [] = True
samePath (i : is) (j : js) = eqNat i j && samePath is js
samePath _ _ = False

{- | An expression for a finite tree language.
A transition supplies the root label, its ordered child languages, and its
path equalities. Its arity is the number of child languages.
-}
data ECTA
    = Empty
    | Transition Nat [ECTA] [PathEquality]
    | Union ECTA ECTA
    | Intersect ECTA ECTA

-- | Evidence that a path reaches a particular subtree.
data AtPath (t :: Tree) (p :: Path) (u :: Tree) where
    AtRoot :: forall {t :: Tree}. AtPath t '[] t
    AtChild ::
        forall {label :: Nat} {children :: [Tree]} {i :: Nat} {child :: Tree} {p :: Path} {u :: Tree}.
        Lookup children i child ->
        AtPath child p u ->
        AtPath (Node label children) (i : p) u

-- | The result of following a path, with evidence of success or absence.
data Subtree (t :: Tree) (p :: Path) where
    Subtree :: forall {t :: Tree} {p :: Path}. foreach (u :: Tree) -> AtPath t p u -> Subtree t p
    NoSubtree :: forall {t :: Tree} {p :: Path}. (forall {u :: Tree}. AtPath t p u -> Void) -> Subtree t p

-- | The result of looking up a child position.
data Child (ts :: [Tree]) (i :: Nat) where
    Child :: forall {ts :: [Tree]} {i :: Nat}. foreach (t :: Tree) -> Lookup ts i t -> Child ts i
    NoChild :: forall {ts :: [Tree]} {i :: Nat}. (forall {t :: Tree}. Lookup ts i t -> Void) -> Child ts i

-- | Decide whether an ordered child position exists.
decideChild :: foreach (ts :: [Tree]) -> foreach (i :: Nat) -> Child ts i
decideChild [] _ = NoChild (\p -> case p of {})
decideChild (t : _) Zero = Child t LHere
decideChild (_ : ts) (Succ i) =
    case decideChild ts i of
        Child t p -> Child t (LThere p)
        NoChild missing -> NoChild (\(LThere p) -> missing p)

-- | Find an existing subtree, or refute that the path reaches one.
subtreeAt :: foreach (t :: Tree) -> foreach (p :: Path) -> Subtree t p
subtreeAt t [] = Subtree t AtRoot
subtreeAt (Node _ children) (i : path) =
    case decideChild children i of
        NoChild missing -> NoSubtree (\(AtChild ix _) -> missing ix)
        Child child ix ->
            case subtreeAt child path of
                Subtree u at -> Subtree u (AtChild ix at)
                NoSubtree missing ->
                    NoSubtree
                        ( \(AtChild ix' at) ->
                            case lookupUnique ix ix' of
                                Refl -> missing at
                        )

-- | A shared subtree witnesses both paths. A missing path has no witness.
data EqualAt (t :: Tree) (eq :: PathEquality) where
    EqualAt ::
        forall {t :: Tree} {p :: Path} {q :: Path} {u :: Tree}.
        AtPath t p u ->
        AtPath t q u ->
        EqualAt t (EqualPaths p q)

-- | A path determines its subtree uniquely.
uniquePath ::
    forall {t :: Tree} {p :: Path} {u :: Tree} {v :: Tree}.
    AtPath t p u ->
    AtPath t p v ->
    u :~: v
uniquePath AtRoot AtRoot = Refl
uniquePath (AtChild i p) (AtChild j q) =
    case lookupUnique i j of
        Refl -> uniquePath p q

-- | Decide nominal equality of two finite trees.
decideTree :: foreach (l :: Tree) -> foreach (r :: Tree) -> Dec (l :~: r)
decideTree (Node a as) (Node b bs) =
    case decEqNat a b of
        No different -> No (\Refl -> different Refl)
        Yes Refl ->
            case decideForest as bs of
                No different -> No (\Refl -> different Refl)
                Yes Refl -> Yes Refl

-- | Decide nominal equality of two ordered forests.
decideForest :: foreach (ls :: [Tree]) -> foreach (rs :: [Tree]) -> Dec (ls :~: rs)
decideForest [] [] = Yes Refl
decideForest [] (_ : _) = No (\eq -> case eq of {})
decideForest (_ : _) [] = No (\eq -> case eq of {})
decideForest (l : ls) (r : rs) =
    case decideTree l r of
        No different -> No (\Refl -> different Refl)
        Yes Refl ->
            case decideForest ls rs of
                No different -> No (\Refl -> different Refl)
                Yes Refl -> Yes Refl

-- | Decide path equality by looking up both paths and comparing the trees.
decideEquality :: foreach (t :: Tree) -> foreach (eq :: PathEquality) -> Dec (EqualAt t eq)
decideEquality t (EqualPaths p q) =
    case (subtreeAt t p, subtreeAt t q) of
        (NoSubtree missing, _) -> No (\(EqualAt at _) -> missing at)
        (_, NoSubtree missing) -> No (\(EqualAt _ at) -> missing at)
        (Subtree l left, Subtree r right) ->
            case decideTree l r of
                Yes Refl -> Yes (EqualAt left right)
                No different ->
                    No
                        ( \(EqualAt p' q') ->
                            case uniquePath left p' of
                                Refl -> different (uniquePath q' right)
                        )

-- | A finite accepting run. An empty automaton has no run.
data Accepts (a :: ECTA) (t :: Tree) where
    ByTransition ::
        forall {label :: Nat} {states :: [ECTA]} {guards :: [PathEquality]} {children :: [Tree]}.
        All2 Accepts states children ->
        All (EqualAt (Node label children)) guards ->
        Accepts (Transition label states guards) (Node label children)
    InLeft :: forall {a :: ECTA} {b :: ECTA} {t :: Tree}. Accepts a t -> Accepts (Union a b) t
    InRight :: forall {a :: ECTA} {b :: ECTA} {t :: Tree}. Accepts b t -> Accepts (Union a b) t
    InBoth ::
        forall {a :: ECTA} {b :: ECTA} {t :: Tree}.
        Accepts a t ->
        Accepts b t ->
        Accepts (Intersect a b) t

-- | Decide whether a tree has a finite accepting run.
decideAccepts :: foreach (a :: ECTA) -> foreach (t :: Tree) -> Dec (Accepts a t)
decideAccepts Empty _ = No (\p -> case p of {})
decideAccepts (Transition label states guards) (Node root children) =
    case decEqNat label root of
        No different -> No (\(ByTransition _ _) -> different Refl)
        Yes Refl ->
            case decAll2 decideAccepts states children of
                No failed -> No (\(ByTransition runs _) -> failed runs)
                Yes runs ->
                    case decAll (decideEquality (Node root children)) guards of
                        No failed -> No (\(ByTransition _ proof) -> failed proof)
                        Yes proof -> Yes (ByTransition runs proof)
decideAccepts (Union a b) t =
    case decideAccepts a t of
        Yes run -> Yes (InLeft run)
        No noLeft ->
            case decideAccepts b t of
                Yes run -> Yes (InRight run)
                No noRight ->
                    No
                        ( \case
                            InLeft run -> noLeft run
                            InRight run -> noRight run
                        )
decideAccepts (Intersect a b) t =
    case (decideAccepts a t, decideAccepts b t) of
        (No failed, _) -> No (\(InBoth run _) -> failed run)
        (_, No failed) -> No (\(InBoth _ run) -> failed run)
        (Yes left, Yes right) -> Yes (InBoth left right)

-- | Check whether a tree is accepted.
accepts :: ECTA -> Tree -> Bool
accepts a t = decToBool (decideAccepts a t)

-- | No term appears at two positions in the list.
data Distinct (ts :: [Tree]) where
    DistinctNil :: Distinct '[]
    DistinctCons ::
        forall {t :: Tree} {ts :: [Tree]}.
        (Elem t ts -> Void) ->
        Distinct ts ->
        Distinct (t : ts)

-- | The finite enumeration with no duplicates and exact membership.
data Enumeration (a :: ECTA) where
    Enumerated ::
        forall {a :: ECTA}.
        foreach (ts :: [Tree]) ->
        All (Accepts a) ts ->
        Distinct ts ->
        (forall {t :: Tree}. Accepts a t -> Elem t ts) ->
        Enumeration a

-- | Retrieve the run at a position in the enumerated list.
enumerationSound ::
    forall {a :: ECTA} {ts :: [Tree]} {t :: Tree}.
    All (Accepts a) ts ->
    Elem t ts ->
    Accepts a t
enumerationSound = lookupAll

-- | Enumerate the language of an automaton with an exact membership certificate.
enumerate :: foreach (a :: ECTA) -> Enumeration a
enumerate a =
    case cover a of
        Cover xs covers ->
            case filterCandidates a xs of
                Filtered ts sound distinct complete ->
                    Enumerated ts sound distinct (\run -> complete (covers run) run)

-- | Return the accepted trees. Repeated accepting runs yield one tree.
terms :: ECTA -> [Tree]
terms a =
    case enumerate a of
        Enumerated ts _ _ _ -> ts

{- Note [Enumeration and finite acceptance]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
First build a finite list containing every accepted tree. For a transition,
take the Cartesian product of the child lists. A constraint can only remove
results, so it need not run during this step. For an intersection, the left
list covers every common tree.

Then check each candidate with decideAccepts. Each accepted tree appears in
the final list. Each final list entry carries an accepting run. The filter
keeps one occurrence per tree by testing membership in the output tail.
-}

-- | A finite list that covers a predicate.
data Cover (p :: a -> Type) where
    Cover ::
        forall {a :: Type} {p :: a -> Type}.
        foreach (xs :: [a]) ->
        (forall {x :: a}. p x -> Elem x xs) ->
        Cover p

-- | Construct a structural candidate cover for a state.
cover :: foreach (a :: ECTA) -> Cover (Accepts a)
cover Empty = Cover [] (\run -> case run of {})
cover (Transition label states _) =
    case coverChildren states of
        Cover forests covers ->
            Cover
                (buildTrees label forests)
                (\(ByTransition runs _) -> buildTreeMember label forests (covers runs))
cover (Union a b) =
    case (cover a, cover b) of
        (Cover left fromLeft, Cover right fromRight) ->
            Cover
                (left ++ right)
                ( \case
                    InLeft run -> appendLeft left right (fromLeft run)
                    InRight run -> appendRight left right (fromRight run)
                )
cover (Intersect a _) =
    case cover a of
        Cover ts covers -> Cover ts (\(InBoth left _) -> covers left)

-- | Construct an ordered product cover for the children of a transition.
coverChildren :: foreach (states :: [ECTA]) -> Cover (All2 Accepts states)
coverChildren [] = Cover [[]] (\ANil2 -> Here Refl)
coverChildren (state : states) =
    case (cover state, coverChildren states) of
        (Cover trees fromHead, Cover forests fromTail) ->
            Cover
                (forestProduct trees forests)
                (\(ACons2 run runs) -> productMember trees forests (fromHead run) (fromTail runs))

-- | Pair each head tree with every forest of remaining children.
forestProduct :: [Tree] -> [[Tree]] -> [[Tree]]
forestProduct [] _ = []
forestProduct (t : ts) forests = prependTrees t forests ++ forestProduct ts forests

-- | Add one fixed head tree to each forest.
prependTrees :: Tree -> [[Tree]] -> [[Tree]]
prependTrees _ [] = []
prependTrees t (ts : forests) = (t : ts) : prependTrees t forests

-- | Add the transition label above each forest of children.
buildTrees :: Nat -> [[Tree]] -> [Tree]
buildTrees _ [] = []
buildTrees label (ts : forests) = Node label ts : buildTrees label forests

-- | Retain a selected position from the left operand of append.
appendLeft ::
    forall {a :: Type} {x :: a}.
    foreach (xs :: [a]) ->
    foreach (ys :: [a]) ->
    Elem x xs ->
    Elem x (xs ++ ys)
appendLeft [] _ ix = case ix of {}
appendLeft (_ : _) _ (Here eq) = Here eq
appendLeft (_ : xs) ys (There ix) = There (appendLeft xs ys ix)

-- | Shift a selected right position past the left operand of append.
appendRight ::
    forall {a :: Type} {x :: a}.
    foreach (xs :: [a]) ->
    foreach (ys :: [a]) ->
    Elem x ys ->
    Elem x (xs ++ ys)
appendRight [] _ ix = ix
appendRight (_ : xs) ys ix = There (appendRight xs ys ix)

-- | Retain a selected forest position after adding a fixed head.
prependMember ::
    forall {children :: [Tree]}.
    foreach (t :: Tree) ->
    foreach (forests :: [[Tree]]) ->
    Elem children forests ->
    Elem (t : children) (prependTrees t forests)
prependMember _ [] ix = case ix of {}
prependMember _ (_ : _) (Here Refl) = Here Refl
prependMember t (_ : forests) (There ix) = There (prependMember t forests ix)

-- | The product covers every choice of an accepted head and tail.
productMember ::
    forall {t :: Tree} {children :: [Tree]}.
    foreach (trees :: [Tree]) ->
    foreach (forests :: [[Tree]]) ->
    Elem t trees ->
    Elem children forests ->
    Elem (t : children) (forestProduct trees forests)
productMember [] _ bad _ = case bad of {}
productMember (t : ts) forests (Here Refl) iy =
    appendLeft (prependTrees t forests) (forestProduct ts forests) (prependMember t forests iy)
productMember (t : ts) forests (There ix) iy =
    appendRight (prependTrees t forests) (forestProduct ts forests) (productMember ts forests ix iy)

-- | Retain a chosen forest as the children below the fixed root label.
buildTreeMember ::
    forall {children :: [Tree]}.
    foreach (label :: Nat) ->
    foreach (forests :: [[Tree]]) ->
    Elem children forests ->
    Elem (Node label children) (buildTrees label forests)
buildTreeMember _ [] ix = case ix of {}
buildTreeMember _ (_ : _) (Here Refl) = Here Refl
buildTreeMember label (_ : forests) (There ix) = There (buildTreeMember label forests ix)

-- | The selected output accepts, and every accepted input is selected.
data Filtered (a :: ECTA) (xs :: [Tree]) where
    Filtered ::
        forall {a :: ECTA} {xs :: [Tree]}.
        foreach (ys :: [Tree]) ->
        All (Accepts a) ys ->
        Distinct ys ->
        (forall {t :: Tree}. Elem t xs -> Accepts a t -> Elem t ys) ->
        Filtered a xs

-- | Remove rejected trees and repeated entries from the candidate list.
filterCandidates :: foreach (a :: ECTA) -> foreach (xs :: [Tree]) -> Filtered a xs
filterCandidates _ [] = Filtered [] AllNil DistinctNil (\ix -> case ix of {})
filterCandidates a (t : ts) =
    case filterCandidates a ts of
        Filtered rest sound distinct complete ->
            case decideAccepts a t of
                No rejected ->
                    Filtered
                        rest
                        sound
                        distinct
                        ( \ix run -> case ix of
                            Here Refl -> absurd (rejected run)
                            There later -> complete later run
                        )
                Yes run ->
                    case decideMember t rest of
                        Yes present ->
                            Filtered
                                rest
                                sound
                                distinct
                                ( \ix evidence -> case ix of
                                    Here Refl -> present
                                    There later -> complete later evidence
                                )
                        No absent ->
                            Filtered
                                (t : rest)
                                (AllCons run sound)
                                (DistinctCons absent distinct)
                                ( \ix evidence -> case ix of
                                    Here Refl -> Here Refl
                                    There later -> There (complete later evidence)
                                )

-- | Decide whether a concrete tree occurs in a list.
decideMember :: foreach (t :: Tree) -> foreach (ts :: [Tree]) -> Dec (Elem t ts)
decideMember _ [] = No (\ix -> case ix of {})
decideMember t (u : us) =
    case decideTree t u of
        Yes Refl -> Yes (Here Refl)
        No different ->
            case decideMember t us of
                Yes present -> Yes (There present)
                No absent ->
                    No
                        ( \case
                            Here eq -> different eq
                            There later -> absent later
                        )
