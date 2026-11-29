{-# LANGUAGE DependentTypes #-}

{- | Expressions of the kernel language. See Note [Plain de Bruijn syntax] in
"DHCore.Type".
-}
module DHCore.Expr (
    Expr (..),
) where

import DHCore.Type (Ty)
import Data.Nat.Dependent (Nat)
import GHC.List (List)

{- Note [Case alternatives as functions]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
An alternative of 'ECase' is an expression of the function type
@f1 -> ... -> fk -> r@, where @f1 .. fk@ are the field types of its
constructor. A GHC Core alternative @C x1 .. xk -> rhs@ becomes
@\(x1 :: f1) .. (xk :: fk). rhs@. A case of a constructor value then reduces
to an application of the alternative to the fields, and the beta rule does
the substitution. Thus 'ECase' binds no variables, and the substitution
functions treat it like an application.

The alternatives are in the order of the constructors of the datatype, one
for each constructor. An importer expands a GHC Core @DEFAULT@ alternative
to one alternative for each missing constructor.

GHC Core also binds the evaluated scrutinee to a case binder. An importer can
express it with 'ELet': @let b = e in case b of ...@.
-}

{- | Explicitly typed expressions, as in GHC Core: every term binder has a
type annotation, and type abstraction and application are explicit.
-}
data Expr
    = -- | A term variable, as a de Bruijn index.
      EVar Nat
    | -- | A term abstraction with the type of its binder.
      ELam Ty Expr
    | -- | A term application.
      EApp Expr Expr
    | -- | A type abstraction. The body binds type index 0.
      ETLam Expr
    | -- | A type application.
      ETApp Expr Ty
    | {- | A saturated constructor application: the datatype (an index into
      the signature), the constructor (an index into its constructors), the
      type arguments and the value arguments.
      -}
      ECon Nat Nat (List Ty) (List Expr)
    | {- | A case expression: the scrutinee, the type of the result, and the
      alternatives. See Note [Case alternatives as functions].
      -}
      ECase Expr Ty (List Expr)
    | {- | A non-recursive let: @ELet a e b@ is @let (x :: a) = e in b@. The
      body binds index 0.
      -}
      ELet Ty Expr Expr
    | {- | A recursive binding: @EFix a e@ is the fixed point of
      @\(x :: a). e@. The body binds index 0.
      -}
      EFix Ty Expr
    deriving (Eq, Show)
