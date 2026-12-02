module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Data.Rat.Defs

/-!
# Encodings of rationals, rational vectors and rational matrices

Algorithms work with Lean's rationals `ℚ`, which are always in lowest terms. A rational is
encoded by its numerator in signed binary (cslib-frontier's `encIntBin`), framed, followed by its
denominator in binary (`encNat`). Since the representation is normalized, the length of the
encoding is bounded by the size of *any* fraction representing the same number: if `q = a / b` with
`|a|, |b| ≤ M`, then `|q.num|, q.den ≤ M`. Size bounds for exact linear algebra therefore follow
from Cramer's rule without tracking the arithmetic.

Vectors are lists (`encQVec`) and matrices are lists of rows (`encQMat`).
-/

@[expose] public section

namespace Background

open Turing.MultiTapeTM

/-- A rational number in lowest terms: its numerator in signed binary, framed, then its
denominator in binary. -/
def encQ : ℚ ↪ List Bool :=
  ⟨fun q ↦ encPair encIntBin encNat (q.num, q.den), fun q r h ↦ by
    have := (encPair encIntBin encNat).injective h
    simp only [Prod.mk.injEq] at this
    exact Rat.ext this.1 this.2⟩

/-- A rational vector, as a list. -/
abbrev encQVec : List ℚ ↪ List Bool := encList encQ

/-- A rational matrix, as a list of rows. -/
abbrev encQMat : List (List ℚ) ↪ List Bool := encList (encList encQ)

end Background
