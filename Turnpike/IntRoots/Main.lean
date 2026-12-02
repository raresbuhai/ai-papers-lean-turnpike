module

public import Turnpike.IntRoots.Correct
public import Turnpike.IntRoots.PolyTime

/-!
# Integer roots of a rational polynomial in polynomial time: the main statements

The statements of the interface `Turnpike/IntRoots/API.lean`, verbatim, in the namespace
`Turnpike.IntRoots.Impl`. The evaluation `hornerEval` is restated with the body of the interface
(`Turnpike/IntRoots/Defs.lean`), and the algorithm is `Impl.intRoots` (same file): for each
multiplicity `e`, each prime candidate `p = m + 2` and each starting residue below a search bound
computed from the bit sizes of the input, it lifts the residue one base-`p` digit at a time through
the divisibility test `M^e p ∣ F(a + t M)` for the integer polynomial `F` with the coefficients
cleared of denominators, and keeps the lifts that are roots in `[0, Λ)`.

Completeness is `mem_intRoots_of_root` (`Turnpike/IntRoots/Correct.lean`): for the first nonzero
Taylor coefficient `N` of `F` at a root `r` and a prime `p` not dividing it (one exists below the
search bound, `Turnpike/IntRoots/Primes.lean`), the digit test singles out the base-`p` digits
of `r` (`Turnpike/IntRoots/Digits.lean`). The output contains only roots in `[0, Λ)`
(`root_of_mem_intRoots`). Polynomial time is `intRoots_polytime`
(`Turnpike/IntRoots/PolyTime.lean`).
-/

public section

namespace Turnpike.IntRoots.Impl

open Turing.MultiTapeTM

/-- Every root in `[0, Λ)` of a nonzero polynomial is listed. -/
theorem mem_intRoots {fs : List ℚ} {Λ r : ℕ} (hf : ∃ c ∈ fs, c ≠ 0) (hr : r < Λ)
    (hroot : hornerEval fs r = 0) : r ∈ intRoots fs Λ :=
  mem_intRoots_of_root hf hr hroot

end Turnpike.IntRoots.Impl
