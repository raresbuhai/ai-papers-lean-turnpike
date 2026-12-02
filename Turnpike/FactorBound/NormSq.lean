module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Reversal of polynomials and the sum of the squares of the coefficients

For a polynomial `p` with `p(0) ≠ 0`, the reversal `p^* = x^{deg p} p(1/x)` has the same degree and
`p^** = p`. This file collects the facts about reversals and about the norm
`‖p‖ = ∑_j p_j²` of a real polynomial (`normSq`) used in the proof of the bound on nonreciprocal
factors.

* Reversal (over a semiring, or a domain for products): `reverse_reverse` (`p^** = p` when
  `p(0) ≠ 0`), `reverse_prod` (`(∏ p_i)^* = ∏ p_i^*` over a domain), `reverse_map` (reversal
  commutes with an injective ring homomorphism) and `natDegree_mul_reverse`
  (`deg(p p^*) = 2 deg p` when `p(0) ≠ 0`); `trailingCoeff_prod` (trailing coefficients are
  multiplicative over a domain).
* The norm: `‖p‖` satisfies the parallelogram law (`normSq_add_add_normSq_sub`), bounds the square
  of every coefficient (`sq_coeff_le_normSq`), and is the middle coefficient of `p p^*`:
  `‖p‖ = [x^{deg p}] p p^*` (`normSq_eq_coeff_mul_reverse`). Hence, if `p(0) ≠ 0`, `q(0) ≠ 0` and
  `p p^* = q q^*`, then `‖p‖ = ‖q‖` (`normSq_eq_of_mul_reverse_eq`): both degrees are half the
  degree of `p p^*`.
-/

@[expose] public section

namespace Turnpike.FactorBound

open Polynomial Finset

section Reverse

variable {R : Type*} [Semiring R]

/-- A polynomial that does not vanish at `0` is the reversal of its reversal. -/
theorem reverse_reverse {p : R[X]} (h : p.coeff 0 ≠ 0) : p.reverse.reverse = p := by
  have hd : p.reverse.natDegree = p.natDegree := by
    rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr h), Nat.sub_zero]
  change reflect p.reverse.natDegree p.reverse = p
  rw [hd]
  exact reflect_reflect

/-- Reversal commutes with an injective ring homomorphism. -/
theorem reverse_map {S : Type*} [Semiring S] {φ : R →+* S} (hφ : Function.Injective φ)
    (p : R[X]) : (p.map φ).reverse = p.reverse.map φ := by
  change reflect (p.map φ).natDegree (p.map φ) = (reflect p.natDegree p).map φ
  rw [natDegree_map_eq_of_injective hφ, reflect_map]

/-- Over a domain, the reversal of a product is the product of the reversals. -/
theorem reverse_prod {R ι : Type*} [CommSemiring R] [NoZeroDivisors R] (s : Finset ι)
    (p : ι → R[X]) : (∏ i ∈ s, p i).reverse = ∏ i ∈ s, (p i).reverse := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using reverse_C (1 : R)
  | insert a s ha ih => rw [prod_insert ha, prod_insert ha, reverse_mul_of_domain, ih]

/-- Over a domain, the trailing coefficient of a product is the product of the trailing
coefficients. -/
theorem trailingCoeff_prod {R ι : Type*} [CommSemiring R] [NoZeroDivisors R] (s : Finset ι)
    (p : ι → R[X]) : (∏ i ∈ s, p i).trailingCoeff = ∏ i ∈ s, (p i).trailingCoeff := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [trailingCoeff]
  | insert a s ha ih => rw [prod_insert ha, prod_insert ha, trailingCoeff_mul, ih]

/-- If `p(0) ≠ 0`, then `deg(p p^*) = 2 deg p` over a domain. -/
theorem natDegree_mul_reverse [NoZeroDivisors R] {p : R[X]} (h : p.coeff 0 ≠ 0) :
    (p * p.reverse).natDegree = 2 * p.natDegree := by
  have hp : p ≠ 0 := fun hp ↦ h (by rw [hp, coeff_zero])
  rw [natDegree_mul hp (reverse_eq_zero.not.mpr hp), reverse_natDegree,
    natTrailingDegree_eq_zero.mpr (Or.inr h), Nat.sub_zero, two_mul]

end Reverse

/-- The sum `‖p‖ = ∑_j p_j²` of the squares of the coefficients of a real polynomial. -/
noncomputable def normSq (p : ℝ[X]) : ℝ := ∑ j ∈ p.support, p.coeff j ^ 2

/-- `‖p‖` may be computed as a sum over any finite set containing the support. -/
theorem normSq_eq_sum_of_support_subset {p : ℝ[X]} {U : Finset ℕ} (h : p.support ⊆ U) :
    normSq p = ∑ j ∈ U, p.coeff j ^ 2 :=
  sum_subset h fun j _ hj ↦ by rw [notMem_support_iff.mp hj, sq, mul_zero]

/-- `‖p‖ ≥ 0`. -/
theorem normSq_nonneg (p : ℝ[X]) : 0 ≤ normSq p :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The parallelogram law `‖p + q‖ + ‖p - q‖ = 2 (‖p‖ + ‖q‖)`. -/
theorem normSq_add_add_normSq_sub (p q : ℝ[X]) :
    normSq (p + q) + normSq (p - q) = 2 * (normSq p + normSq q) := by
  classical
  have hsub : (p - q).support ⊆ p.support ∪ q.support := by
    rw [sub_eq_add_neg, ← support_neg (p := q)]
    exact support_add
  rw [normSq_eq_sum_of_support_subset support_add, normSq_eq_sum_of_support_subset hsub,
    normSq_eq_sum_of_support_subset (p := p) subset_union_left,
    normSq_eq_sum_of_support_subset (p := q) subset_union_right, ← sum_add_distrib,
    ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [coeff_add, coeff_sub]
  ring

/-- The square of a coefficient is at most `‖p‖`. -/
theorem sq_coeff_le_normSq (p : ℝ[X]) (n : ℕ) : p.coeff n ^ 2 ≤ normSq p := by
  by_cases hn : n ∈ p.support
  · exact single_le_sum (f := fun j ↦ p.coeff j ^ 2) (fun _ _ ↦ sq_nonneg _) hn
  · rw [notMem_support_iff.mp hn, sq, mul_zero]
    exact normSq_nonneg p

/-- `‖p‖` is the coefficient of `x^{deg p}` in `p p^*`. -/
theorem normSq_eq_coeff_mul_reverse (p : ℝ[X]) :
    normSq p = (p * p.reverse).coeff p.natDegree := by
  rw [normSq_eq_sum_of_support_subset supp_subset_range_natDegree_succ, coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk : k ≤ p.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [coeff_reverse, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hk, sq]

/-- If `p(0) ≠ 0`, `q(0) ≠ 0` and `p p^* = q q^*`, then `‖p‖ = ‖q‖`. -/
theorem normSq_eq_of_mul_reverse_eq {p q : ℝ[X]} (hp : p.coeff 0 ≠ 0) (hq : q.coeff 0 ≠ 0)
    (h : p * p.reverse = q * q.reverse) : normSq p = normSq q := by
  have hd : p.natDegree = q.natDegree := by
    have := congrArg natDegree h
    rw [natDegree_mul_reverse hp, natDegree_mul_reverse hq] at this
    omega
  rw [normSq_eq_coeff_mul_reverse, normSq_eq_coeff_mul_reverse, h, hd]

end Turnpike.FactorBound
