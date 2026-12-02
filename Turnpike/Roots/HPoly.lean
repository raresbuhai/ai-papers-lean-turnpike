module

public import Turnpike.DefsM
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The polynomial `h` for a realizable input

Let `P` be a realizing polynomial of `D` for multisets of points (`IsRealizingM`), so that
`h = P P^#` with `P(0) > 0`, `deg P = L` and `P(1) = n`.

* `h` has degree `2L`, nonzero constant term `c_L` and is self-reciprocal:
  `x^{2L} h(1/x) = h(x)` (`reflect_hPoly`). The same holds over `ℂ`, and the complex roots of `h`
  are nonzero and algebraic.
* Centered polynomials are self-reciprocal of degree `< 2L` (`degree_lt_of_isCentered`).
* **Size of `h`.** The coefficients of `h` are nonnegative and sum to `h(1) = P(1)^2 = n^2`, so
  the sum of their squares is at most `n^4` (`sum_sq_coeff_hPoly_le`).
-/

@[expose] public section

namespace Turnpike.Roots

open Polynomial

section General

variable {R : Type*} [CommRing R]

theorem natTrailingDegree_eq_zero_of_coeff {p : R[X]} (hp : p.coeff 0 ≠ 0) :
    p.natTrailingDegree = 0 :=
  natTrailingDegree_eq_zero.mpr (Or.inr hp)

theorem natDegree_reverse_of_coeff {p : R[X]} (hp : p.coeff 0 ≠ 0) :
    p.reverse.natDegree = p.natDegree := by
  rw [reverse_natDegree, natTrailingDegree_eq_zero_of_coeff hp, Nat.sub_zero]

/-- Reversal is an involution on polynomials with nonzero constant term. -/
theorem reverse_reverse {p : R[X]} (hp : p.coeff 0 ≠ 0) : p.reverse.reverse = p := by
  conv_lhs => rw [reverse, natDegree_reverse_of_coeff hp]
  exact reflect_reflect

end General

variable {D : List ℕ} {P : ℤ[X]}

/-! ### `h = P P^#` -/

theorem coeff_zero_ne (hP : IsRealizingM D P) : P.coeff 0 ≠ 0 :=
  hP.2.1.ne'

theorem ne_zero (hP : IsRealizingM D P) : P ≠ 0 := fun h ↦
  coeff_zero_ne hP (by rw [h, coeff_zero])

theorem hPoly_eq (hP : IsRealizingM D P) : hPoly D = P * P.reverse :=
  hP.2.2.2.2.symm

theorem natDegree_reverse (hP : IsRealizingM D P) : P.reverse.natDegree = diam D := by
  rw [natDegree_reverse_of_coeff (coeff_zero_ne hP), hP.2.2.1]

theorem natDegree_hPoly (hP : IsRealizingM D P) : (hPoly D).natDegree = 2 * diam D := by
  have hr : P.reverse ≠ 0 := by rw [Ne, reverse_eq_zero]; exact ne_zero hP
  rw [hPoly_eq hP, natDegree_mul (ne_zero hP) hr, natDegree_reverse hP, hP.2.2.1, two_mul]

theorem coeff_zero_hPoly_ne (hP : IsRealizingM D P) : (hPoly D).coeff 0 ≠ 0 := by
  rw [hPoly_eq hP, mul_coeff_zero, coeff_zero_reverse]
  exact mul_ne_zero (coeff_zero_ne hP) (leadingCoeff_ne_zero.mpr (ne_zero hP))

theorem hPoly_ne_zero (hP : IsRealizingM D P) : hPoly D ≠ 0 := fun h ↦
  coeff_zero_hPoly_ne hP (by rw [h, coeff_zero])

/-- `h` is self-reciprocal: `x^{2L} h(1/x) = h(x)`. -/
theorem reflect_hPoly (hP : IsRealizingM D P) : (hPoly D).reflect (2 * diam D) = hPoly D := by
  rw [hPoly_eq hP, two_mul, reflect_mul _ _ hP.2.2.1.le (natDegree_reverse hP).le]
  have h1 : P.reflect (diam D) = P.reverse := by rw [reverse, hP.2.2.1]
  have h2 : P.reverse.reflect (diam D) = P := by
    rw [← natDegree_reverse hP]
    exact reverse_reverse (coeff_zero_ne hP)
  rw [h1, h2, mul_comm]

/-! ### `h` over `ℂ` -/

theorem hC_eq_map (D : List ℕ) : hC D = (hQ D).map (algebraMap ℚ ℂ) := by
  rw [hC, hQ, Polynomial.map_map]
  congr 1

theorem hQ_ne_zero (hP : IsRealizingM D P) : hQ D ≠ 0 := by
  rw [hQ, Ne, Polynomial.map_eq_zero_iff (RingHom.injective_int _)]
  exact hPoly_ne_zero hP

theorem hC_ne_zero (hP : IsRealizingM D P) : hC D ≠ 0 := by
  rw [hC, Ne, Polynomial.map_eq_zero_iff (RingHom.injective_int _)]
  exact hPoly_ne_zero hP

theorem natDegree_hC (hP : IsRealizingM D P) : (hC D).natDegree = 2 * diam D := by
  rw [hC, natDegree_map_eq_of_injective (RingHom.injective_int _), natDegree_hPoly hP]

theorem reflect_hC (hP : IsRealizingM D P) : (hC D).reflect (2 * diam D) = hC D := by
  rw [hC, reflect_map, reflect_hPoly hP]

theorem isRoot_hC_iff {α : ℂ} : (hC D).IsRoot α ↔ aeval α (hQ D) = 0 := by
  rw [IsRoot, hC_eq_map, eval_map_algebraMap]

theorem ne_zero_of_isRoot (hP : IsRealizingM D P) {α : ℂ} (h : (hC D).IsRoot α) : α ≠ 0 := by
  rintro rfl
  rw [IsRoot, ← coeff_zero_eq_eval_zero, hC, coeff_map, eq_intCast, Int.cast_eq_zero] at h
  exact coeff_zero_hPoly_ne hP h

theorem isIntegral_of_isRoot (hP : IsRealizingM D P) {α : ℂ} (h : (hC D).IsRoot α) :
    IsIntegral ℚ α :=
  IsAlgebraic.isIntegral ⟨hQ D, hQ_ne_zero hP, isRoot_hC_iff.mp h⟩

/-! ### Centered polynomials -/

theorem reflect_of_isCentered {R : Type*} [Semiring R] {b : R[X]} (hb : IsCentered D b) :
    b.reflect (2 * diam D) = b := by
  ext i
  rw [coeff_reflect]
  by_cases hi : i ≤ 2 * diam D
  · rw [revAt_le hi]
    exact (hb.2.1 i hi).symm
  · rw [revAt_eq_self_of_lt (by omega)]

/-- A centered polynomial has degree `< 2L`: it is supported on the support of `h`, which has
degree `2L`, and its coefficient at `2L` vanishes. -/
theorem degree_lt_of_isCentered {R : Type*} [Semiring R] (hP : IsRealizingM D P) {b : R[X]}
    (hb : IsCentered D b) : b.degree < (2 * diam D : ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  by_contra hne
  have h1 := hb.1 m hne
  have h2 : m ≤ 2 * diam D := by
    rw [← natDegree_hPoly hP]
    exact le_natDegree_of_ne_zero h1
  have h3 : m = 2 * diam D := le_antisymm h2 (by exact_mod_cast hm)
  exact hne (h3 ▸ hb.2.2.2)

theorem natDegree_le_of_isCentered {R : Type*} [Semiring R] (hP : IsRealizingM D P) {b : R[X]}
    (hb : IsCentered D b) : b.natDegree ≤ 2 * diam D := by
  have := degree_lt_of_isCentered hP hb
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  · rw [degree_eq_natDegree hb0] at this
    exact_mod_cast this.le

/-! ### The size of `h` -/

theorem coeff_hPoly_nonneg (hP : IsRealizingM D P) (k : ℕ) : 0 ≤ (hPoly D).coeff k := by
  rw [hPoly_eq hP, coeff_mul]
  refine Finset.sum_nonneg fun x _ ↦ mul_nonneg (hP.1 _) ?_
  rw [coeff_reverse]
  exact hP.1 _

theorem eval_one_reverse (p : ℤ[X]) : p.reverse.eval 1 = p.eval 1 := by
  let _ : Invertible (1 : ℤ) := invertibleOne
  have := eval₂_reverse_mul_pow (RingHom.id ℤ) (1 : ℤ) p
  rw [one_pow, mul_one, invOf_one] at this
  exact this

theorem eval_one_hPoly (hP : IsRealizingM D P) : (hPoly D).eval 1 = (numPoints D : ℤ) ^ 2 := by
  rw [hPoly_eq hP, eval_mul, eval_one_reverse, hP.2.2.2.1, sq]

/-- The sum of the squares of the coefficients of `h` is at most `n^4`. -/
theorem sum_sq_coeff_hPoly_le (hP : IsRealizingM D P) :
    ∑ j ∈ Finset.range ((hPoly D).natDegree + 1), ((hPoly D).coeff j : ℝ) ^ 2 ≤
      (numPoints D : ℝ) ^ 4 := by
  have hsum : ∑ j ∈ Finset.range ((hPoly D).natDegree + 1), ((hPoly D).coeff j : ℝ) =
      (numPoints D : ℝ) ^ 2 := by
    have := eval_one_hPoly hP
    rw [eval_eq_sum_range] at this
    simp only [one_pow, mul_one] at this
    exact_mod_cast this
  calc ∑ j ∈ Finset.range ((hPoly D).natDegree + 1), ((hPoly D).coeff j : ℝ) ^ 2
      ≤ (∑ j ∈ Finset.range ((hPoly D).natDegree + 1), ((hPoly D).coeff j : ℝ)) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ by
          exact_mod_cast coeff_hPoly_nonneg hP j
    _ = (numPoints D : ℝ) ^ 4 := by rw [hsum]; ring

end Turnpike.Roots
