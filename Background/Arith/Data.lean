module

public import Background.Arith.Enc
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Rational data as lists, and what it denotes

Algorithms store vectors as lists, matrices as lists of rows and polynomials as sparse lists of
`(exponent, coefficient)` pairs. The functions here read them as Mathlib objects. They are
total: an entry out of range reads as `0`, and a sparse list may repeat exponents (their
coefficients add up).
-/

@[expose] public section

namespace Background

open Polynomial

/-- A rational vector. -/
abbrev QVec : Type := List ℚ

/-- A rational matrix, as a list of rows. -/
abbrev QMat : Type := List (List ℚ)

/-- An integer matrix, as a list of rows. -/
abbrev ZMat : Type := List (List ℤ)

/-- The vector of length `n` read off a list; missing entries are `0`. -/
def vecOf (n : ℕ) (v : List ℚ) : Fin n → ℚ := fun i ↦ v.getD i 0

/-- The `r × c` matrix read off a list of rows; missing entries are `0`. -/
def matOf (r c : ℕ) (A : List (List ℚ)) : Matrix (Fin r) (Fin c) ℚ :=
  fun i j ↦ (A.getD i []).getD j 0

/-- The integer vector of length `n` read off a list; missing entries are `0`. -/
def intVecOf (n : ℕ) (v : List ℤ) : Fin n → ℤ := fun i ↦ v.getD i 0

/-- The `r × c` integer matrix read off a list of rows; missing entries are `0`. -/
def intMatOf (r c : ℕ) (A : List (List ℤ)) : Matrix (Fin r) (Fin c) ℤ :=
  fun i j ↦ (A.getD i []).getD j 0

/-- The list of the entries of a vector. -/
def listOfVec {n : ℕ} (v : Fin n → ℚ) : List ℚ := List.ofFn v

/-- The list of rows of a matrix. -/
def listOfMat {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℚ) : List (List ℚ) :=
  List.ofFn fun i ↦ List.ofFn (M i)

/-- The polynomial `∑ c x^e` of a sparse list of pairs `(e, c)`. -/
noncomputable def sparsePoly {R : Type*} [Semiring R] (l : List (ℕ × R)) : R[X] :=
  (l.map fun p ↦ C p.2 * X ^ p.1).sum

/-- The coefficient of `x^e` in a sparse list: the sum of the coefficients listed with
exponent `e`. -/
def sparseCoeff {R : Type*} [AddCommMonoid R] (l : List (ℕ × R)) (e : ℕ) : R :=
  ((l.filter fun p ↦ p.1 = e).map Prod.snd).sum

/-- Sparse affine matrix equations, lists of equations `∑_{((i, j), c)} c · G_{ij} = r` given as
`(terms, r)`, with indices in unary. -/
abbrev encMatSys : List (List ((ℕ × ℕ) × ℚ) × ℚ) ↪ List Bool :=
  Turing.MultiTapeTM.encList
    (Turing.MultiTapeTM.encPair
      (Turing.MultiTapeTM.encList
        (Turing.MultiTapeTM.encPair
          (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
          encQ))
      encQ)

/-- An integer matrix, as a list of rows of signed binary integers. -/
abbrev encZMat : List (List ℤ) ↪ List Bool :=
  Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encIntBin)

end Background
