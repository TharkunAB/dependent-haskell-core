# KripkeNonPositive

Negative control for the Kripke totality probe of Slice 13b-2
(`src/DHCore/Dep/Logical/KripkeProbe.hs`). The checker must reject a Kripke
function predicate that has the datatype to the left of an arrow inside the
Kripke field, and accept the same predicate with the datatype to the right
only.

Command (from this directory):

    ghc -package-env - -O0 -fno-code -ddump-totality -Wnon-positive-datatypes KripkeNonPositive.hs

Expected output on `f70e121ca1`: two non-positive datatypes, `SelfLeft`
and `DirectLeft`, and no warning for `SelfRight`:

    ==================== Totality ====================
    datatype SelfLeft: non-positive
    datatype DirectLeft: non-positive

    KripkeNonPositive.hs:61:1: warning: [GHC-92841] [-Wnon-positive-datatypes]
        Datatype 'SelfLeft' is not strictly positive.

    KripkeNonPositive.hs:67:1: warning: [GHC-92841] [-Wnon-positive-datatypes]
        Datatype 'DirectLeft' is not strictly positive.

`repros/check-repros.sh` reports `REPRODUCES KripkeNonPositive` when the
output contains `GHC-92841`. It cannot check that `SelfRight` gets no
warning. Read the output for that: a line `datatype SelfRight: non-positive`
is a wrong verdict.

The toy `RedArrK` applies the function expression directly (`EApp e u`).
The probe applies the weakened expression (`EApp (wkEAt w Zero lam) u`).
The weakening action does not change the positions of the predicates.
