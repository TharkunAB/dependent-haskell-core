{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Snoc-ordered heterogeneous telescope vectors and vector-length lemmas
(Eisenberg's thesis, Appendix C, Lemmas C.21, C.22, C.23, C.27, and C.28):

  * Lemma C.28 ('teleVecLen', 'teleCevLen', 'teleCoVecLenL', 'teleCoVecLenR'):
    vector lengths match telescope lengths;
  * Snoc-ordered judgment 'TeleCevOk' matching Pico's @Cev_*@;
  * Lemma C.21 ('teleCevConsPi'): prepend a relevant @TelePi@ binder to 'TeleCevOk';
  * Lemma C.22 ('teleCevConsAll'): prepend an irrelevant @TeleAll@ binder to 'TeleCevOk';
  * Lemma C.23 ('teleCevConsCo'): prepend a nominal coercion @TeleCo@ binder to 'TeleCevOk';
  * Lemma C.27 ('teleVecToCev', 'teleCevToVec'): equivalence between cons-ordered
    'TeleVecOk' and snoc-ordered 'TeleCevOk'.

See Note [Snoc-ordered telescope vectors and Vec/Cev equivalence].
-}
module DHCore.Dep.AppendixC.Telescopes.Cev (
    -- * Lemma C.28 (Vector lengths)
    lenTele (..),
    lenTeleVals (..),
    lenTeleCoArgs (..),
    lenSubstTele (..),
    lenAppendTele (..),
    lenAppendTeleVals (..),
    teleVecLen (..),
    teleCoVecLenL (..),
    teleCoVecLenR (..),

    -- * Snoc-ordered heterogeneous vectors (Cev) and Lemmas C.21–C.23
    TeleCevOk (..),
    teleCevLen (..),
    SubstTeleSnoc (..),
    substTeleEqNil (..),
    substTeleEqSnoc (..),
    teleCevConsPi (..),
    teleCevConsAll (..),
    teleCevConsCo (..),

    -- * Lemma C.27 (Vec/Cev equivalence)
    teleVecToCev (..),
    teleCevToVec (..),
) where

import DHCore.Dep.AppendixC.Telescopes (
    TeleCoArg (..),
    TeleCoVecOk (..),
    TeleEntry (..),
    TeleVal (..),
    TeleVecOk (..),
    appendTele (..),
    appendTeleVals (..),
    applyTeleKind (..),
    applyTeleVals (..),
    substTele (..),
    substTeleBody (..),
    substTeleKind (..),
    substTeleTail (..),
    teleValRepl (..),
    teleVecSnocAll,
    teleVecSnocCo,
    teleVecSnocPi,
 )
import DHCore.Dep.Params (addNatSuccR)
import DHCore.Dep.Syntax (
    Co,
    Kind (..),
    Repl,
    RetVis,
    TermMode (..),
    Ty,
    addNat (..),
    coerRepl (..),
    shiftRepl (..),
    typeRepl (..),
 )
import DHCore.Dep.Typing (CoHas, Entry, HasKind, Sig)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Snoc-ordered telescope vectors and Vec/Cev equivalence]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Eisenberg's thesis (Appendix C, pages 225–226) defines two vector-typing
judgments over the same heterogeneous telescope syntax @Delta@:

  * @Vec@ ('TeleVecOk' in "DHCore.Dep.AppendixC.Telescopes") checks arguments
    from the left (cons), substituting each argument into the remaining suffix
    telescope.
  * @Cev@ ('TeleCevOk' here) checks arguments from the right (snoc), checking
    the last argument against the last binder instantiated by the prefix
    vector via 'applyTeleKind' and 'applyTeleVals'.

Lemmas C.21, C.22, and C.23 prove left-prepending (cons) on 'TeleCevOk' by
induction on the 'TeleCevOk' derivation. Because 'substTele' preserves the
list spine and maps the rightmost binder via 'substTeleTail', 'substTeleEqSnoc'
inverts @substTele c s ds :~: appendTele ds0 [d0]@ cleanly into a prefix and a
final binder, making every recursive call directly structural on 'TeleCevOk'.
Lemma C.27 ('teleVecToCev', 'teleCevToVec') then combines C.21–C.23 with
C.24–C.26 ('teleVecSnocPi', 'teleVecSnocAll', 'teleVecSnocCo').
-}

--------------------------------------------------------------------------------
-- Part 1: Lemma C.28 (Vector lengths)
--------------------------------------------------------------------------------

-- | Number of binders in a heterogeneous quantifier telescope.
lenTele :: List TeleEntry -> Nat
lenTele [] = Zero
lenTele (_ : ds) = Succ (lenTele ds)

-- | Number of values in a heterogeneous telescope argument vector.
lenTeleVals :: List TeleVal -> Nat
lenTeleVals [] = Zero
lenTeleVals (_ : vs) = Succ (lenTeleVals vs)

-- | Number of arguments in a telescope coercion-instantiation vector.
lenTeleCoArgs :: List TeleCoArg -> Nat
lenTeleCoArgs [] = Zero
lenTeleCoArgs (_ : gs) = Succ (lenTeleCoArgs gs)

-- | 'substTele' preserves telescope length.
lenSubstTele ::
    foreach (c :: Nat) (s :: Repl) (ds :: List TeleEntry) ->
    lenTele (substTele c s ds) :~: lenTele ds
lenSubstTele _ _ [] = Refl
lenSubstTele c s (_ : ds) = case lenSubstTele (Succ c) (shiftRepl Zero s) ds of
    Refl -> Refl

-- | Length of 'appendTele'.
lenAppendTele ::
    foreach (ds1 :: List TeleEntry) (ds2 :: List TeleEntry) ->
    lenTele (appendTele ds1 ds2) :~: addNat (lenTele ds1) (lenTele ds2)
lenAppendTele [] _ = Refl
lenAppendTele (_ : ds1) ds2 = case lenAppendTele ds1 ds2 of
    Refl -> Refl

-- | Length of 'appendTeleVals'.
lenAppendTeleVals ::
    foreach (vs1 :: List TeleVal) (vs2 :: List TeleVal) ->
    lenTeleVals (appendTeleVals vs1 vs2) :~: addNat (lenTeleVals vs1) (lenTeleVals vs2)
lenAppendTeleVals [] _ = Refl
lenAppendTeleVals (_ : vs1) vs2 = case lenAppendTeleVals vs1 vs2 of
    Refl -> Refl

-- | Lemma C.28 (Vector lengths) for cons-ordered 'TeleVecOk'.
teleVecLen ::
    foreach (sig :: Sig) (g :: List Entry) (vs :: List TeleVal) (ds :: List TeleEntry) ->
    TeleVecOk sig g vs ds ->
    lenTeleVals vs :~: lenTele ds
teleVecLen sig g vs ds ok = case ok of
    TVNil -> Refl
    TVAll _ rest -> case vs of
        TVTy t : vs' -> case ds of
            _ : ds' ->
                case teleVecLen sig g vs' (substTele Zero (typeRepl t) ds') rest of
                    Refl -> case lenSubstTele Zero (typeRepl t) ds' of
                        Refl -> Refl
    TVPi _ rest -> case vs of
        TVTy t : vs' -> case ds of
            _ : ds' ->
                case teleVecLen sig g vs' (substTele Zero (typeRepl t) ds') rest of
                    Refl -> case lenSubstTele Zero (typeRepl t) ds' of
                        Refl -> Refl
    TVCoer _ rest -> case vs of
        TVCo co : vs' -> case ds of
            _ : ds' ->
                case teleVecLen sig g vs' (substTele Zero (coerRepl co) ds') rest of
                    Refl -> case lenSubstTele Zero (coerRepl co) ds' of
                        Refl -> Refl

-- | Lemma C.28 companion for 'TeleCoVecOk': coercion vector matches left telescope length.
teleCoVecLenL ::
    foreach (sig :: Sig) (g :: List Entry) (gs :: List TeleCoArg) (vs1 :: List TeleVal) (ds1 :: List TeleEntry) (vs2 :: List TeleVal) (ds2 :: List TeleEntry) ->
    TeleCoVecOk sig g gs vs1 ds1 vs2 ds2 ->
    lenTeleCoArgs gs :~: lenTele ds1
teleCoVecLenL sig g gs vs1 ds1 vs2 ds2 ok = case ok of
    TCVNil -> Refl
    TCVAll _ _ _ rest -> case gs of
        _ : gs' -> case vs1 of
            TVTy t1 : vs1' -> case ds1 of
                _ : ds1' -> case vs2 of
                    TVTy t2 : vs2' -> case ds2 of
                        _ : ds2' ->
                            case teleCoVecLenL sig g gs' vs1' (substTele Zero (typeRepl t1) ds1') vs2' (substTele Zero (typeRepl t2) ds2') rest of
                                Refl -> case lenSubstTele Zero (typeRepl t1) ds1' of
                                    Refl -> Refl
    TCVPi _ _ _ rest -> case gs of
        _ : gs' -> case vs1 of
            TVTy t1 : vs1' -> case ds1 of
                _ : ds1' -> case vs2 of
                    TVTy t2 : vs2' -> case ds2 of
                        _ : ds2' ->
                            case teleCoVecLenL sig g gs' vs1' (substTele Zero (typeRepl t1) ds1') vs2' (substTele Zero (typeRepl t2) ds2') rest of
                                Refl -> case lenSubstTele Zero (typeRepl t1) ds1' of
                                    Refl -> Refl
    TCVCoer _ _ rest -> case gs of
        _ : gs' -> case vs1 of
            TVCo c1 : vs1' -> case ds1 of
                _ : ds1' -> case vs2 of
                    TVCo c2 : vs2' -> case ds2 of
                        _ : ds2' ->
                            case teleCoVecLenL sig g gs' vs1' (substTele Zero (coerRepl c1) ds1') vs2' (substTele Zero (coerRepl c2) ds2') rest of
                                Refl -> case lenSubstTele Zero (coerRepl c1) ds1' of
                                    Refl -> Refl

-- | Lemma C.28 companion for 'TeleCoVecOk': coercion vector matches right telescope length.
teleCoVecLenR ::
    foreach (sig :: Sig) (g :: List Entry) (gs :: List TeleCoArg) (vs1 :: List TeleVal) (ds1 :: List TeleEntry) (vs2 :: List TeleVal) (ds2 :: List TeleEntry) ->
    TeleCoVecOk sig g gs vs1 ds1 vs2 ds2 ->
    lenTeleCoArgs gs :~: lenTele ds2
teleCoVecLenR sig g gs vs1 ds1 vs2 ds2 ok = case ok of
    TCVNil -> Refl
    TCVAll _ _ _ rest -> case gs of
        _ : gs' -> case vs1 of
            TVTy t1 : vs1' -> case ds1 of
                _ : ds1' -> case vs2 of
                    TVTy t2 : vs2' -> case ds2 of
                        _ : ds2' ->
                            case teleCoVecLenR sig g gs' vs1' (substTele Zero (typeRepl t1) ds1') vs2' (substTele Zero (typeRepl t2) ds2') rest of
                                Refl -> case lenSubstTele Zero (typeRepl t2) ds2' of
                                    Refl -> Refl
    TCVPi _ _ _ rest -> case gs of
        _ : gs' -> case vs1 of
            TVTy t1 : vs1' -> case ds1 of
                _ : ds1' -> case vs2 of
                    TVTy t2 : vs2' -> case ds2 of
                        _ : ds2' ->
                            case teleCoVecLenR sig g gs' vs1' (substTele Zero (typeRepl t1) ds1') vs2' (substTele Zero (typeRepl t2) ds2') rest of
                                Refl -> case lenSubstTele Zero (typeRepl t2) ds2' of
                                    Refl -> Refl
    TCVCoer _ _ rest -> case gs of
        _ : gs' -> case vs1 of
            TVCo c1 : vs1' -> case ds1 of
                _ : ds1' -> case vs2 of
                    TVCo c2 : vs2' -> case ds2 of
                        _ : ds2' ->
                            case teleCoVecLenR sig g gs' vs1' (substTele Zero (coerRepl c1) ds1') vs2' (substTele Zero (coerRepl c2) ds2') rest of
                                Refl -> case lenSubstTele Zero (coerRepl c2) ds2' of
                                    Refl -> Refl

--------------------------------------------------------------------------------
-- Part 2: Snoc-ordered heterogeneous vectors (TeleCevOk) and Lemmas C.21–C.23
--------------------------------------------------------------------------------

-- | @TeleCevOk sig g vs ds@: snoc-ordered vector typing matching Pico's @Cev_*@.
type TeleCevOk :: Sig -> List Entry -> List TeleVal -> List TeleEntry -> Type
data TeleCevOk sig g vs ds where
    TCNil :: TeleCevOk sig g [] []
    TCSnocAll ::
        foreach (vs :: List TeleVal) (ds :: List TeleEntry) (tm :: TermMode) (mf :: Ty) (k :: Kind) (t :: Ty) ->
        TeleCevOk sig g vs ds ->
        HasKind sig g t (applyTeleKind ds vs k) ->
        TeleCevOk sig g (appendTeleVals vs [TVTy t]) (appendTele ds [TeleAll tm mf k])
    TCSnocPi ::
        foreach (vs :: List TeleVal) (ds :: List TeleEntry) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (t :: Ty) ->
        TeleCevOk sig g vs ds ->
        HasKind sig g t (KTy (applyTeleVals ds vs a)) ->
        TeleCevOk sig g (appendTeleVals vs [TVTy t]) (appendTele ds [TelePi tm vis mp a])
    TCSnocCo ::
        foreach (vs :: List TeleVal) (ds :: List TeleEntry) (l :: Ty) (rt :: Ty) (co :: Co) ->
        TeleCevOk sig g vs ds ->
        CoHas sig g co (applyTeleVals ds vs l) (applyTeleVals ds vs rt) ->
        TeleCevOk sig g (appendTeleVals vs [TVCo co]) (appendTele ds [TeleCo l rt])

-- | Lemma C.28 (Vector lengths) for snoc-ordered 'TeleCevOk'.
teleCevLen ::
    foreach (sig :: Sig) (g :: List Entry) (vs :: List TeleVal) (ds :: List TeleEntry) ->
    TeleCevOk sig g vs ds ->
    lenTeleVals vs :~: lenTele ds
teleCevLen sig g _ _ cev = case cev of
    TCNil -> Refl
    TCSnocAll vs0 ds0 tm mf k t rest _ ->
        case teleCevLen sig g vs0 ds0 rest of
            Refl -> case lenAppendTeleVals vs0 [TVTy t] of
                Refl -> case lenAppendTele ds0 [TeleAll tm mf k] of
                    Refl -> case addNatSuccR (lenTeleVals vs0) Zero of
                        Refl -> Refl
    TCSnocPi vs0 ds0 tm vis mp a t rest _ ->
        case teleCevLen sig g vs0 ds0 rest of
            Refl -> case lenAppendTeleVals vs0 [TVTy t] of
                Refl -> case lenAppendTele ds0 [TelePi tm vis mp a] of
                    Refl -> case addNatSuccR (lenTeleVals vs0) Zero of
                        Refl -> Refl
    TCSnocCo vs0 ds0 l rt co rest _ ->
        case teleCevLen sig g vs0 ds0 rest of
            Refl -> case lenAppendTeleVals vs0 [TVCo co] of
                Refl -> case lenAppendTele ds0 [TeleCo l rt] of
                    Refl -> case addNatSuccR (lenTeleVals vs0) Zero of
                        Refl -> Refl

-- | Witness that @ds@ decomposes at the right into @appendTele pre [lastD]@ matching a substituted snoc.
type SubstTeleSnoc :: Nat -> Repl -> List TeleEntry -> List TeleEntry -> TeleEntry -> Type
data SubstTeleSnoc c s ds ds0 d0 where
    MkSubstTeleSnoc ::
        foreach (pre :: List TeleEntry) (lastD :: TeleEntry) ->
        ds :~: appendTele pre [lastD] ->
        substTele c s pre :~: ds0 ->
        substTeleTail c s pre [lastD] :~: [d0] ->
        SubstTeleSnoc c s ds ds0 d0

-- | Invert @substTele c s ds :~: []@.
substTeleEqNil ::
    foreach (c :: Nat) (s :: Repl) (ds :: List TeleEntry) ->
    substTele c s ds :~: [] ->
    ds :~: []
substTeleEqNil _ _ [] _ = Refl
substTeleEqNil _ _ (_ : _) eq = case eq of {}

-- | Invert @substTele c s ds :~: appendTele ds0 [d0]@ from the left.
substTeleEqSnoc ::
    foreach (c :: Nat) (s :: Repl) (ds :: List TeleEntry) (ds0 :: List TeleEntry) (d0 :: TeleEntry) ->
    substTele c s ds :~: appendTele ds0 [d0] ->
    SubstTeleSnoc c s ds ds0 d0
substTeleEqSnoc c s ds ds0 d0 eq = case ds0 of
    [] -> case ds of
        [] -> case eq of {}
        d : ds' -> case ds' of
            [] -> case eq of
                Refl -> MkSubstTeleSnoc [] d Refl Refl Refl
            _ : _ -> case eq of {}
    _ : ds0' -> case ds of
        [] -> case eq of {}
        d : ds' -> case eq of
            Refl -> case substTeleEqSnoc (Succ c) (shiftRepl Zero s) ds' ds0' d0 Refl of
                MkSubstTeleSnoc pre lastD eqDs eqPre eqTail -> case eqDs of
                    Refl -> case eqPre of
                        Refl -> case eqTail of
                            Refl -> MkSubstTeleSnoc (d : pre) lastD Refl Refl Refl

-- | Local singleton 'substTeleTail' reduction for 'TeleAll'.
substTeleTailAllLocal ::
    foreach (c :: Nat) (s :: Repl) (ds :: List TeleEntry) (tm :: TermMode) (mf :: Ty) (k :: Kind) ->
    substTeleTail c s ds [TeleAll tm mf k] :~: [TeleAll tm (substTeleBody c s ds mf) (substTeleKind c s ds k)]
substTeleTailAllLocal _ _ [] _ _ _ = Refl
substTeleTailAllLocal c s (_ : ds) tm mf k = substTeleTailAllLocal (Succ c) (shiftRepl Zero s) ds tm mf k

-- | Local singleton 'substTeleTail' reduction for 'TelePi'.
substTeleTailPiLocal ::
    foreach (c :: Nat) (s :: Repl) (ds :: List TeleEntry) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) ->
    substTeleTail c s ds [TelePi tm vis mp a] :~: [TelePi tm vis (substTeleBody c s ds mp) (substTeleBody c s ds a)]
substTeleTailPiLocal _ _ [] _ _ _ _ = Refl
substTeleTailPiLocal c s (_ : ds) tm vis mp a = substTeleTailPiLocal (Succ c) (shiftRepl Zero s) ds tm vis mp a

-- | Local singleton 'substTeleTail' reduction for 'TeleCo'.
substTeleTailCoLocal ::
    foreach (c :: Nat) (s :: Repl) (ds :: List TeleEntry) (l :: Ty) (rt :: Ty) ->
    substTeleTail c s ds [TeleCo l rt] :~: [TeleCo (substTeleBody c s ds l) (substTeleBody c s ds rt)]
substTeleTailCoLocal _ _ [] _ _ = Refl
substTeleTailCoLocal c s (_ : ds) l rt = substTeleTailCoLocal (Succ c) (shiftRepl Zero s) ds l rt

-- | Generalized helper for Lemmas C.21–C.23: prepend any single valid head binder to 'TeleCevOk'.
teleCevConsStep ::
    foreach (sig :: Sig) (g :: List Entry) (v :: TeleVal) (d :: TeleEntry) (vs :: List TeleVal) (dsSub :: List TeleEntry) (ds :: List TeleEntry) ->
    TeleCevOk sig g [v] [d] ->
    dsSub :~: substTele Zero (teleValRepl v) ds ->
    TeleCevOk sig g vs dsSub ->
    TeleCevOk sig g (v : vs) (d : ds)
teleCevConsStep sig g v d _ _ ds headOne eqSub cev = case cev of
    TCNil -> case substTeleEqNil Zero (teleValRepl v) ds (symEq eqSub) of
        Refl -> headOne
    TCSnocAll vs0 ds0 tmLast mfLast kLast tLast rest htLast ->
        case substTeleEqSnoc Zero (teleValRepl v) ds ds0 (TeleAll tmLast mfLast kLast) (symEq eqSub) of
            MkSubstTeleSnoc pre lastD eqDs eqPre eqTail -> case eqDs of
                Refl -> case eqPre of
                    Refl -> case lastD of
                        TeleAll tmL mfL kL ->
                            case substTeleTailAllLocal Zero (teleValRepl v) pre tmL mfL kL of
                                Refl -> case eqTail of
                                    Refl ->
                                        TCSnocAll
                                            (v : vs0)
                                            (d : pre)
                                            tmL
                                            mfL
                                            kL
                                            tLast
                                            (teleCevConsStep sig g v d vs0 (substTele Zero (teleValRepl v) pre) pre headOne Refl rest)
                                            htLast
                        TelePi tmL visL mpL aL ->
                            case substTeleTailPiLocal Zero (teleValRepl v) pre tmL visL mpL aL of
                                Refl -> case eqTail of {}
                        TeleCo lL rtL ->
                            case substTeleTailCoLocal Zero (teleValRepl v) pre lL rtL of
                                Refl -> case eqTail of {}
    TCSnocPi vs0 ds0 tmLast visLast mpLast aLast tLast rest htLast ->
        case substTeleEqSnoc Zero (teleValRepl v) ds ds0 (TelePi tmLast visLast mpLast aLast) (symEq eqSub) of
            MkSubstTeleSnoc pre lastD eqDs eqPre eqTail -> case eqDs of
                Refl -> case eqPre of
                    Refl -> case lastD of
                        TeleAll tmL mfL kL ->
                            case substTeleTailAllLocal Zero (teleValRepl v) pre tmL mfL kL of
                                Refl -> case eqTail of {}
                        TelePi tmL visL mpL aL ->
                            case substTeleTailPiLocal Zero (teleValRepl v) pre tmL visL mpL aL of
                                Refl -> case eqTail of
                                    Refl ->
                                        TCSnocPi
                                            (v : vs0)
                                            (d : pre)
                                            tmL
                                            visL
                                            mpL
                                            aL
                                            tLast
                                            (teleCevConsStep sig g v d vs0 (substTele Zero (teleValRepl v) pre) pre headOne Refl rest)
                                            htLast
                        TeleCo lL rtL ->
                            case substTeleTailCoLocal Zero (teleValRepl v) pre lL rtL of
                                Refl -> case eqTail of {}
    TCSnocCo vs0 ds0 lLast rtLast coLast rest hcLast ->
        case substTeleEqSnoc Zero (teleValRepl v) ds ds0 (TeleCo lLast rtLast) (symEq eqSub) of
            MkSubstTeleSnoc pre lastD eqDs eqPre eqTail -> case eqDs of
                Refl -> case eqPre of
                    Refl -> case lastD of
                        TeleAll tmL mfL kL ->
                            case substTeleTailAllLocal Zero (teleValRepl v) pre tmL mfL kL of
                                Refl -> case eqTail of {}
                        TelePi tmL visL mpL aL ->
                            case substTeleTailPiLocal Zero (teleValRepl v) pre tmL visL mpL aL of
                                Refl -> case eqTail of {}
                        TeleCo lL rtL ->
                            case substTeleTailCoLocal Zero (teleValRepl v) pre lL rtL of
                                Refl -> case eqTail of
                                    Refl ->
                                        TCSnocCo
                                            (v : vs0)
                                            (d : pre)
                                            lL
                                            rtL
                                            coLast
                                            (teleCevConsStep sig g v d vs0 (substTele Zero (teleValRepl v) pre) pre headOne Refl rest)
                                            hcLast

-- | Symmetry of propositional equality.
symEq :: a :~: b -> b :~: a
symEq Refl = Refl

-- | Lemma C.21 (Cev prepend relevant type): prepend a 'TelePi' binder to 'TeleCevOk'.
teleCevConsPi ::
    foreach (sig :: Sig) (g :: List Entry) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (t :: Ty) (vs :: List TeleVal) (ds :: List TeleEntry) ->
    HasKind sig g t (KTy a) ->
    TeleCevOk sig g vs (substTele Zero (typeRepl t) ds) ->
    TeleCevOk sig g (TVTy t : vs) (TelePi tm vis mp a : ds)
teleCevConsPi sig g tm vis mp a t vs ds ht cev =
    teleCevConsStep
        sig
        g
        (TVTy t)
        (TelePi tm vis mp a)
        vs
        (substTele Zero (typeRepl t) ds)
        ds
        (TCSnocPi [] [] tm vis mp a t TCNil ht)
        Refl
        cev

-- | Lemma C.22 (Cev prepend irrelevant type): prepend a 'TeleAll' binder to 'TeleCevOk'.
teleCevConsAll ::
    foreach (sig :: Sig) (g :: List Entry) (tm :: TermMode) (mf :: Ty) (k :: Kind) (t :: Ty) (vs :: List TeleVal) (ds :: List TeleEntry) ->
    HasKind sig g t k ->
    TeleCevOk sig g vs (substTele Zero (typeRepl t) ds) ->
    TeleCevOk sig g (TVTy t : vs) (TeleAll tm mf k : ds)
teleCevConsAll sig g tm mf k t vs ds ht cev =
    teleCevConsStep
        sig
        g
        (TVTy t)
        (TeleAll tm mf k)
        vs
        (substTele Zero (typeRepl t) ds)
        ds
        (TCSnocAll [] [] tm mf k t TCNil ht)
        Refl
        cev

-- | Lemma C.23 (Cev prepend coercion): prepend a 'TeleCo' binder to 'TeleCevOk'.
teleCevConsCo ::
    foreach (sig :: Sig) (g :: List Entry) (l :: Ty) (rt :: Ty) (co :: Co) (vs :: List TeleVal) (ds :: List TeleEntry) ->
    CoHas sig g co l rt ->
    TeleCevOk sig g vs (substTele Zero (coerRepl co) ds) ->
    TeleCevOk sig g (TVCo co : vs) (TeleCo l rt : ds)
teleCevConsCo sig g l rt co vs ds hc cev =
    teleCevConsStep
        sig
        g
        (TVCo co)
        (TeleCo l rt)
        vs
        (substTele Zero (coerRepl co) ds)
        ds
        (TCSnocCo [] [] l rt co TCNil hc)
        Refl
        cev

--------------------------------------------------------------------------------
-- Part 3: Lemma C.27 (Vec/Cev equivalence)
--------------------------------------------------------------------------------

-- | Lemma C.27 (forward): convert cons-ordered 'TeleVecOk' into snoc-ordered 'TeleCevOk'.
teleVecToCev ::
    foreach (sig :: Sig) (g :: List Entry) (vs :: List TeleVal) (ds :: List TeleEntry) ->
    TeleVecOk sig g vs ds ->
    TeleCevOk sig g vs ds
teleVecToCev sig g vs ds ok = case ok of
    TVNil -> TCNil
    TVAll ht rest -> case vs of
        TVTy t : vs' -> case ds of
            TeleAll tm mf k : ds' ->
                teleCevConsAll
                    sig
                    g
                    tm
                    mf
                    k
                    t
                    vs'
                    ds'
                    ht
                    (teleVecToCev sig g vs' (substTele Zero (typeRepl t) ds') rest)
    TVPi ht rest -> case vs of
        TVTy t : vs' -> case ds of
            TelePi tm vis mp a : ds' ->
                teleCevConsPi
                    sig
                    g
                    tm
                    vis
                    mp
                    a
                    t
                    vs'
                    ds'
                    ht
                    (teleVecToCev sig g vs' (substTele Zero (typeRepl t) ds') rest)
    TVCoer hc rest -> case vs of
        TVCo co : vs' -> case ds of
            TeleCo l rt : ds' ->
                teleCevConsCo
                    sig
                    g
                    l
                    rt
                    co
                    vs'
                    ds'
                    hc
                    (teleVecToCev sig g vs' (substTele Zero (coerRepl co) ds') rest)

-- | Lemma C.27 (reverse): convert snoc-ordered 'TeleCevOk' into cons-ordered 'TeleVecOk'.
teleCevToVec ::
    foreach (sig :: Sig) (g :: List Entry) (vs :: List TeleVal) (ds :: List TeleEntry) ->
    TeleCevOk sig g vs ds ->
    TeleVecOk sig g vs ds
teleCevToVec sig g _ _ cev = case cev of
    TCNil -> TVNil
    TCSnocAll vs0 ds0 tm mf k t rest ht ->
        teleVecSnocAll sig g vs0 ds0 tm mf k t (teleCevToVec sig g vs0 ds0 rest) ht
    TCSnocPi vs0 ds0 tm vis mp a t rest ht ->
        teleVecSnocPi sig g vs0 ds0 tm vis mp a t (teleCevToVec sig g vs0 ds0 rest) ht
    TCSnocCo vs0 ds0 l rt co rest hc ->
        teleVecSnocCo sig g vs0 ds0 l rt co (teleCevToVec sig g vs0 ds0 rest) hc
