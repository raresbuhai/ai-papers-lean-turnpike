module

public import Background.Arith.Data
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Turnpike.IntRoots.Main

/-!
# Integer roots of a rational polynomial in polynomial time: interface

`intRoots fs Λ` lists, among others, every root in `[0, Λ)` of the polynomial with coefficient list
`fs` (constant term first), when the polynomial is nonzero; the bound `Λ` is in binary. After
clearing denominators, for every order of vanishing `e`, every small modulus `p` and every starting
residue, the digits of a root in base `p` are lifted one at a time: the next digit is the largest
`t < p` with `M^e p ∣ F(a + t M)`. This is correct whenever `p` is a prime not dividing the first
nonzero Taylor coefficient of `F` at the root, and such a prime exists below a polynomial bound
(Chebyshev's bound on `lcm(1, …, k)`). The candidates are finally filtered to exact roots below `Λ`.

Consumers import only this file; the proofs are in `Turnpike/IntRoots/Main.lean`.
-/

@[expose] public section

open Background

namespace Turnpike

open Turing.MultiTapeTM

/-- The value at `x` of the polynomial with coefficients `fs`, constant term first (Horner). -/
def hornerEval (fs : List ℚ) (x : ℚ) : ℚ := fs.foldr (fun c acc ↦ c + x * acc) 0

/-- A list containing every root in `[0, Λ)` of the nonzero polynomial with coefficients `fs`. -/
def intRoots (fs : List ℚ) (Λ : ℕ) : List ℕ := IntRoots.Impl.intRoots fs Λ

theorem mem_intRoots {fs : List ℚ} {Λ r : ℕ} (hf : ∃ c ∈ fs, c ≠ 0) (hr : r < Λ)
    (hroot : hornerEval fs r = 0) : r ∈ intRoots fs Λ :=
  IntRoots.Impl.mem_intRoots hf hr hroot

theorem intRoots_polytime :
    ComputableInPolyTime (fun p : List ℚ × ℕ ↦ intRoots p.1 p.2) (encPair encQVec encNat)
      (encList encNat) :=
  IntRoots.Impl.intRoots_polytime

end Turnpike
