module

public import Turnpike.FactorBound.Main

/-!
# A bound on nonreciprocal factors over totally real fields: interface

Theorem 6.3 of the paper. Let `K` be a totally real number field and `f ∈ ℤ[x]` positive on
`[0, ∞)`. If `r` is the number of monic irreducible factors of `f` in `K[x]` that are not
proportional to their reversals, counted with multiplicity, then `(5/4)^r ≤ ‖f‖`, the sum of the
squares of the coefficients of `f`. The bound does not depend on `K`.

Consumers import only this file; the proof is in `Turnpike/FactorBound/Main.lean`.
-/

@[expose] public section

namespace Turnpike

open Polynomial UniqueFactorizationMonoid

open Classical in
/-- **Theorem 6.3**: the number `r` of nonreciprocal monic irreducible factors of `f` over a
totally real field, with multiplicity, satisfies `(5/4)^r ≤ ‖f‖`. -/
theorem five_fourths_pow_card_nonrec_le {K : Type} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {f : ℤ[X]}
    (hpos : ∀ x : ℝ, 0 ≤ x → 0 < (f.map (Int.castRingHom ℝ)).eval x) :
    (5 / 4 : ℝ) ^ ((normalizedFactors (f.map (algebraMap ℤ K))).filter
        fun g ↦ ∀ c : K, g.reverse ≠ C c * g).card ≤
      ∑ j ∈ Finset.range (f.natDegree + 1), (f.coeff j : ℝ) ^ 2 :=
  FactorBound.five_fourths_pow_card_nonrec_le hpos

end Turnpike
