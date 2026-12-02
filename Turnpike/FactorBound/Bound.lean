module

public import Turnpike.FactorBound.Cube
public import Turnpike.FactorBound.NormSq
public import Turnpike.FactorBound.Gauss
public import Turnpike.FactorBound.Embeddings
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The bound for a product of nonreciprocal monic factors

Let `K` be a totally real number field and `σ` range over its `d` embeddings `K → ℝ`
(`realEmb`). For `p ∈ K[X]` put `Φ(p) = ∑_σ ‖σ p‖`, where `‖q‖` is the sum of the squares of the
coefficients (`embNormSq`). Let `f = H ∏_{i ∈ ι} F_i` in `K[X]`, where `f(0) ≠ 0`, `f f^*` has
algebraic integer coefficients (`f^*` is the reversal), and the `F_i` (`r = |ι|` of them) are monic,
not equal to their reversals, and have `σ(F_i(0)) > 0` for every `σ`. Then
`d 5^r ≤ 4^r Φ(f)` (`card_mul_five_pow_le`).

* **Orientations.** For `B ⊆ ι` let `Q_B = H ∏_i (F_i^* if i ∈ B, else F_i)`. Since `F^** = F`,
  `Q_B Q_B^* = f f^*` (`mul_prod_ite_mul_reverse`). Hence `Φ(Q_B) = Φ(f)`
  (`embNormSq_eq_of_mul_reverse_eq`: `‖σ p‖` is the coefficient of `x^{deg p}` in `σ(p p^*)`, and
  `deg p` is half the degree of `p p^*` when `p(0) ≠ 0`), and `Q_B` has algebraic integer
  coefficients (`isIntegral_coeff_of_mul_reverse`, from Kronecker's theorem).
* **Parallelogram law.** With `M_i = F_i - F_i^*`, `P_i = F_i + F_i^*` and
  `R_A = H ∏_i (M_i if i ∈ A, else P_i)`, the parallelogram law on the cube
  (`two_pow_mul_sum_powerset`) gives `∑_A Φ(R_A) = 2^r ∑_B Φ(Q_B) = 4^r Φ(f)`.
* **One coefficient per `A`** (`card_mul_four_pow_le`): `Φ(R_A) ≥ d 4^{r - |A|}`. The trailing
  coefficient of `R_A` is `ρ = t ∏_{i ∉ A} (F_i(0) + 1)`, where `t = tc(H) ∏_{i ∈ A} tc(M_i) ≠ 0`
  (trailing coefficients are multiplicative, `tc(F_i^*) = 1`). The polynomials
  `B_± = H ∏_i (M_i if i ∈ A, else F_i or F_i^*)` are `ℤ`-combinations of the `Q_B`
  (`mul_prod_mem`), so their trailing coefficients `c_+ = t ∏_{i ∉ A} F_i(0)` and `c_- = t` are
  algebraic integers, and `x = c_+ c_-` is a totally positive algebraic integer. Now
  `(σ ρ)² ≥ 4^{r - |A|} σ x` because `(v + 1)² ≥ 4 v` (`four_pow_mul_le_sq`), and
  `∑_σ σ x ≥ d` (`card_le_sum_realEmb`); finally `‖σ R_A‖ ≥ (σ ρ)²`.
* Summing over `A` with `∑_A 4^{r - |A|} = 5^r`: `d 5^r ≤ ∑_A Φ(R_A) = 4^r Φ(f)`.
-/

@[expose] public section

namespace Turnpike.FactorBound

open Polynomial Finset NumberField

section Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `∏_i (1 if i ∈ A, else 4) = 4^{|ι| - |A|}`. -/
theorem prod_ite_one_four (A : Finset ι) :
    ∏ i, (if i ∈ A then (1 : ℝ) else 4) = 4 ^ (#(univ : Finset ι) - #A) := by
  rw [prod_ite, prod_const_one, one_mul, prod_const, filter_not, filter_mem_eq_inter, univ_inter,
    card_sdiff_of_subset (subset_univ A)]

/-- The inequality behind the bound for one subset `A`: with `v_i ≥ 0`,
`4^{|ι| - |A|} h² ∏_i (m_i² if i ∈ A, else v_i) ≤ (h ∏_i (m_i if i ∈ A, else v_i + 1))²`, since
`4 v ≤ (v + 1)²`. -/
theorem four_pow_mul_le_sq (A : Finset ι) (h : ℝ) (m v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) :
    4 ^ (#(univ : Finset ι) - #A) * (h ^ 2 * ∏ i, if i ∈ A then m i ^ 2 else v i) ≤
      (h * ∏ i, if i ∈ A then m i else v i + 1) ^ 2 := by
  rw [← prod_ite_one_four, mul_left_comm, ← prod_mul_distrib, mul_pow, ← prod_pow]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_) (sq_nonneg h)
  · split_ifs
    · rw [one_mul]
      exact sq_nonneg _
    · exact mul_nonneg (by norm_num) (hv i)
  · split_ifs
    · rw [one_mul]
    · nlinarith [sq_nonneg (v i - 1)]

end Real

section Reverse

variable {R ι : Type*} [CommSemiring R] [NoZeroDivisors R] [Fintype ι] [DecidableEq ι]

/-- **Orientations.** If no `F_i` vanishes at `0`, then reversing any of the factors `F_i` of
`f = H ∏ F_i` does not change `f f^*`: `Q_B Q_B^* = f f^*` for
`Q_B = H ∏_i (F_i^* if i ∈ B, else F_i)`. -/
theorem mul_prod_ite_mul_reverse (H : R[X]) (F : ι → R[X]) (hF0 : ∀ i, (F i).coeff 0 ≠ 0)
    (B : Finset ι) :
    (H * ∏ i, if i ∈ B then (F i).reverse else F i) *
        (H * ∏ i, if i ∈ B then (F i).reverse else F i).reverse =
      (H * ∏ i, F i) * (H * ∏ i, F i).reverse := by
  have key : ∀ i, (if i ∈ B then (F i).reverse else F i) *
      (if i ∈ B then (F i).reverse else F i).reverse = F i * (F i).reverse := by
    intro i
    split_ifs
    · rw [reverse_reverse (hF0 i), mul_comm]
    · rfl
  rw [reverse_mul_of_domain, reverse_mul_of_domain, reverse_prod, reverse_prod]
  calc _ = (H * H.reverse) * ∏ i, (if i ∈ B then (F i).reverse else F i) *
        (if i ∈ B then (F i).reverse else F i).reverse := by
        rw [prod_mul_distrib]
        ring
    _ = (H * H.reverse) * ∏ i, F i * (F i).reverse := by rw [prod_congr rfl fun i _ ↦ key i]
    _ = _ := by
        rw [prod_mul_distrib]
        ring

end Reverse

variable {K : Type*} [Field K]

/-- The polynomials over `K` with algebraic integer coefficients. -/
def integralPolys (K : Type*) [Field K] : AddSubgroup K[X] where
  carrier := {p | ∀ n, IsIntegral ℤ (p.coeff n)}
  add_mem' ha hb n := by
    rw [coeff_add]
    exact (ha n).add (hb n)
  zero_mem' n := by
    rw [coeff_zero]
    exact isIntegral_zero
  neg_mem' ha n := by
    rw [coeff_neg]
    exact (ha n).neg

/-- Membership in `integralPolys K`: all coefficients are algebraic integers. -/
theorem mem_integralPolys {p : K[X]} : p ∈ integralPolys K ↔ ∀ n, IsIntegral ℤ (p.coeff n) :=
  Iff.rfl

variable [NumberField K] [IsTotallyReal K]

/-- `Φ(p) = ∑_σ ‖σ p‖`, the sum over the real embeddings `σ` of `K` of the sum of the squares of the
coefficients of `σ p`. -/
noncomputable def embNormSq (p : K[X]) : ℝ := ∑ σ : K →+* ℂ, normSq (p.map (realEmb σ))

/-- The parallelogram law for `Φ`. -/
theorem embNormSq_add_add_sub (p q : K[X]) :
    embNormSq (p + q) + embNormSq (p - q) = 2 * (embNormSq p + embNormSq q) := by
  simp only [embNormSq, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [Polynomial.map_add, Polynomial.map_sub, normSq_add_add_normSq_sub]

/-- If `p(0) ≠ 0`, `q(0) ≠ 0` and `p p^* = q q^*`, then `Φ(p) = Φ(q)`. -/
theorem embNormSq_eq_of_mul_reverse_eq {p q : K[X]} (hp : p.coeff 0 ≠ 0) (hq : q.coeff 0 ≠ 0)
    (h : p * p.reverse = q * q.reverse) : embNormSq p = embNormSq q := by
  refine sum_congr rfl fun σ _ ↦ normSq_eq_of_mul_reverse_eq ?_ ?_ ?_
  · rwa [coeff_map, map_ne_zero_iff _ (realEmb_injective σ)]
  · rwa [coeff_map, map_ne_zero_iff _ (realEmb_injective σ)]
  · rw [reverse_map (realEmb_injective σ), reverse_map (realEmb_injective σ),
      ← Polynomial.map_mul, ← Polynomial.map_mul, h]

/-- The square of the image of a coefficient under every embedding is at most `Φ`. -/
theorem sum_sq_realEmb_coeff_le (p : K[X]) (n : ℕ) :
    ∑ σ : K →+* ℂ, realEmb σ (p.coeff n) ^ 2 ≤ embNormSq p :=
  sum_le_sum fun σ _ ↦ by
    have h := sq_coeff_le_normSq (p.map (realEmb σ)) n
    rwa [coeff_map] at h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **One coefficient per `A`**: `Φ(R_A) ≥ d 4^{r - |A|}` for
`R_A = H ∏_i (F_i - F_i^* if i ∈ A, else F_i + F_i^*)`, provided every orientation `Q_B` has
algebraic integer coefficients, `H ≠ 0`, and the `F_i` are monic, nonreciprocal and have
`σ(F_i(0)) > 0` for every embedding `σ`. -/
theorem card_mul_four_pow_le {H : K[X]} {F : ι → K[X]} (hH : H ≠ 0)
    (hQ : ∀ B ∈ (univ : Finset ι).powerset,
      (H * ∏ i, if i ∈ B then (F i).reverse else F i) ∈ integralPolys K)
    (hmon : ∀ i, (F i).Monic) (hrec : ∀ i, (F i).reverse ≠ F i)
    (hpos : ∀ σ i, 0 < realEmb σ ((F i).coeff 0)) (A : Finset ι) :
    (Fintype.card (K →+* ℂ) : ℝ) * 4 ^ (#(univ : Finset ι) - #A) ≤
      embNormSq (H * ∏ i, if i ∈ A then F i - (F i).reverse else F i + (F i).reverse) := by
  have hF0 : ∀ i, (F i).coeff 0 ≠ 0 := fun i h ↦ by
    have := hpos (Classical.arbitrary _) i
    rw [h, map_zero] at this
    exact lt_irrefl 0 this
  -- Trailing coefficients of the factors.
  have htM : ∀ i, (F i - (F i).reverse).trailingCoeff ≠ 0 := fun i ↦
    trailingCoeff_ne_zero.mpr (sub_ne_zero.mpr (hrec i).symm)
  have htF : ∀ i, (F i).trailingCoeff = (F i).coeff 0 := fun i ↦ trailingCoeff_eq_coeff_zero (hF0 i)
  have htG : ∀ i, (F i).reverse.trailingCoeff = 1 := fun i ↦ by
    rw [reverse_trailingCoeff, (hmon i).leadingCoeff]
  have htP : ∀ i, (F i + (F i).reverse).trailingCoeff = (F i).coeff 0 + 1 := fun i ↦ by
    have h0 : (F i + (F i).reverse).coeff 0 = (F i).coeff 0 + 1 := by
      rw [coeff_add, coeff_zero_reverse, (hmon i).leadingCoeff]
    have hne : (F i).coeff 0 + 1 ≠ 0 := fun h ↦ by
      have h1 := congrArg (realEmb (Classical.arbitrary (K →+* ℂ))) h
      rw [map_add, map_one, (realEmb _).map_zero] at h1
      linarith [hpos (Classical.arbitrary _) i]
    rw [trailingCoeff_eq_coeff_zero (h0 ▸ hne), h0]
  -- The trailing coefficients `ρ` of `R_A` and `c_±` of `B_±`.
  have hρ : (H * ∏ i, if i ∈ A then F i - (F i).reverse else F i + (F i).reverse).trailingCoeff =
      H.trailingCoeff * ∏ i, if i ∈ A then (F i - (F i).reverse).trailingCoeff
        else (F i).coeff 0 + 1 := by
    rw [trailingCoeff_mul, trailingCoeff_prod]
    congr 1
    refine prod_congr rfl fun i _ ↦ ?_
    split_ifs
    · rfl
    · exact htP i
  have hcp : (H * ∏ i, if i ∈ A then F i - (F i).reverse else F i).trailingCoeff =
      H.trailingCoeff * ∏ i, if i ∈ A then (F i - (F i).reverse).trailingCoeff
        else (F i).coeff 0 := by
    rw [trailingCoeff_mul, trailingCoeff_prod]
    congr 1
    refine prod_congr rfl fun i _ ↦ ?_
    split_ifs
    · rfl
    · exact htF i
  have hcm : (H * ∏ i, if i ∈ A then F i - (F i).reverse else (F i).reverse).trailingCoeff =
      H.trailingCoeff * ∏ i, if i ∈ A then (F i - (F i).reverse).trailingCoeff else 1 := by
    rw [trailingCoeff_mul, trailingCoeff_prod]
    congr 1
    refine prod_congr rfl fun i _ ↦ ?_
    split_ifs
    · rfl
    · exact htG i
  -- `c_+` and `c_-` are algebraic integers.
  have hintp := mul_prod_mem (integralPolys K) univ F (fun i ↦ (F i).reverse)
    (fun i ↦ if i ∈ A then F i - (F i).reverse else F i) H
    (fun i _ ↦ by split_ifs <;> simp) hQ
  have hintm := mul_prod_mem (integralPolys K) univ F (fun i ↦ (F i).reverse)
    (fun i ↦ if i ∈ A then F i - (F i).reverse else (F i).reverse) H
    (fun i _ ↦ by split_ifs <;> simp) hQ
  have hx : IsIntegral ℤ
      ((H * ∏ i, if i ∈ A then F i - (F i).reverse else F i).trailingCoeff *
        (H * ∏ i, if i ∈ A then F i - (F i).reverse else (F i).reverse).trailingCoeff) :=
    (mem_integralPolys.mp hintp _).mul (mem_integralPolys.mp hintm _)
  rw [hcp, hcm] at hx
  -- Under every embedding, `x = c_+ c_-` is `h² ∏_i (m_i² if i ∈ A, else v_i)`.
  have hxσ : ∀ σ : K →+* ℂ,
      realEmb σ (H.trailingCoeff * ∏ i, if i ∈ A then (F i - (F i).reverse).trailingCoeff
          else (F i).coeff 0) *
        realEmb σ (H.trailingCoeff * ∏ i, if i ∈ A then (F i - (F i).reverse).trailingCoeff
          else 1) =
      realEmb σ H.trailingCoeff ^ 2 * ∏ i, if i ∈ A then
        realEmb σ (F i - (F i).reverse).trailingCoeff ^ 2 else realEmb σ ((F i).coeff 0) := by
    intro σ
    simp only [map_mul, map_prod, apply_ite (realEmb σ), map_one]
    rw [mul_mul_mul_comm, ← prod_mul_distrib, sq]
    congr 1
    refine prod_congr rfl fun i _ ↦ ?_
    split_ifs
    · rw [sq]
    · rw [mul_one]
  have hxpos : ∀ σ : K →+* ℂ, 0 < realEmb σ
      ((H.trailingCoeff * ∏ i, if i ∈ A then (F i - (F i).reverse).trailingCoeff
          else (F i).coeff 0) *
        (H.trailingCoeff * ∏ i, if i ∈ A then (F i - (F i).reverse).trailingCoeff else 1)) := by
    intro σ
    rw [map_mul, hxσ]
    refine mul_pos (sq_pos_of_ne_zero ((map_ne_zero_iff _ (realEmb_injective σ)).mpr
      (trailingCoeff_ne_zero.mpr hH))) (prod_pos fun i _ ↦ ?_)
    split_ifs
    · exact sq_pos_of_ne_zero ((map_ne_zero_iff _ (realEmb_injective σ)).mpr (htM i))
    · exact hpos σ i
  have hsum := card_le_sum_realEmb hx hxpos
  calc (Fintype.card (K →+* ℂ) : ℝ) * 4 ^ (#(univ : Finset ι) - #A)
      ≤ 4 ^ (#(univ : Finset ι) - #A) * ∑ σ : K →+* ℂ, realEmb σ
          ((H.trailingCoeff * ∏ i, if i ∈ A then (F i - (F i).reverse).trailingCoeff
            else (F i).coeff 0) *
          (H.trailingCoeff * ∏ i, if i ∈ A then (F i - (F i).reverse).trailingCoeff else 1)) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ ∑ σ : K →+* ℂ, realEmb σ (H * ∏ i, if i ∈ A then F i - (F i).reverse
          else F i + (F i).reverse).trailingCoeff ^ 2 := by
        rw [mul_sum]
        refine sum_le_sum fun σ _ ↦ ?_
        rw [map_mul, hxσ, hρ, map_mul, map_prod]
        simp only [apply_ite (realEmb σ), map_add, map_one]
        exact four_pow_mul_le_sq A _ _ _ fun i ↦ (hpos σ i).le
    _ ≤ _ := sum_sq_realEmb_coeff_le _ _

omit [DecidableEq ι] in
/-- **The bound for a product of nonreciprocal monic factors**: if `f = H ∏_i F_i` with `f(0) ≠ 0`,
`f f^*` has algebraic integer coefficients, and the `F_i` are monic, nonreciprocal and have
`σ(F_i(0)) > 0` for every embedding `σ`, then `d 5^r ≤ 4^r Φ(f)`, where `r = |ι|` and `d` is the
number of embeddings. -/
theorem card_mul_five_pow_le {H : K[X]} {F : ι → K[X]} (hf0 : (H * ∏ i, F i).coeff 0 ≠ 0)
    (hint : ∀ n, IsIntegral ℤ (((H * ∏ i, F i) * (H * ∏ i, F i).reverse).coeff n))
    (hmon : ∀ i, (F i).Monic) (hrec : ∀ i, (F i).reverse ≠ F i)
    (hpos : ∀ σ i, 0 < realEmb σ ((F i).coeff 0)) :
    (Fintype.card (K →+* ℂ) : ℝ) * 5 ^ Fintype.card ι ≤
      4 ^ Fintype.card ι * embNormSq (H * ∏ i, F i) := by
  classical
  have hF0 : ∀ i, (F i).coeff 0 ≠ 0 := fun i h ↦ by
    have := hpos (Classical.arbitrary _) i
    rw [h, map_zero] at this
    exact lt_irrefl 0 this
  have hH : H ≠ 0 := by
    rintro rfl
    rw [zero_mul, coeff_zero] at hf0
    exact hf0 rfl
  -- The orientations `Q_B`.
  have hQ := mul_prod_ite_mul_reverse H F hF0
  have hff0 : ((H * ∏ i, F i) * (H * ∏ i, F i).reverse).coeff 0 ≠ 0 := by
    rw [mul_coeff_zero, coeff_zero_reverse]
    exact mul_ne_zero hf0 (leadingCoeff_ne_zero.mpr fun h ↦ hf0 (by rw [h, coeff_zero]))
  have hQ0 : ∀ B : Finset ι, (H * ∏ i, if i ∈ B then (F i).reverse else F i).coeff 0 ≠ 0 :=
    fun B h ↦ hff0 (by rw [← hQ B, mul_coeff_zero, h, zero_mul])
  have hΦQ : ∀ B : Finset ι,
      embNormSq (H * ∏ i, if i ∈ B then (F i).reverse else F i) = embNormSq (H * ∏ i, F i) :=
    fun B ↦ embNormSq_eq_of_mul_reverse_eq (hQ0 B) hf0 (hQ B)
  have hQint : ∀ B ∈ (univ : Finset ι).powerset,
      (H * ∏ i, if i ∈ B then (F i).reverse else F i) ∈ integralPolys K :=
    fun B _ ↦ isIntegral_coeff_of_mul_reverse (by rw [hQ B]; exact hint)
  -- The parallelogram law on the cube.
  have hpar := two_pow_mul_sum_powerset embNormSq embNormSq_add_add_sub univ F
    (fun i ↦ (F i).reverse) H
  calc (Fintype.card (K →+* ℂ) : ℝ) * 5 ^ Fintype.card ι
      = ∑ A ∈ (univ : Finset ι).powerset,
          (Fintype.card (K →+* ℂ) : ℝ) * 4 ^ (#(univ : Finset ι) - #A) := by
        rw [← mul_sum, sum_powerset_four_pow, card_univ]
    _ ≤ ∑ A ∈ (univ : Finset ι).powerset,
          embNormSq (H * ∏ i, if i ∈ A then F i - (F i).reverse else F i + (F i).reverse) :=
        sum_le_sum fun A _ ↦ card_mul_four_pow_le hH hQint hmon hrec hpos A
    _ = 2 ^ #(univ : Finset ι) * ∑ B ∈ (univ : Finset ι).powerset,
          embNormSq (H * ∏ i, if i ∈ B then (F i).reverse else F i) := hpar.symm
    _ = 4 ^ Fintype.card ι * embNormSq (H * ∏ i, F i) := by
        rw [sum_congr rfl fun B _ ↦ hΦQ B, sum_const, card_powerset, nsmul_eq_mul, card_univ,
          ← mul_assoc]
        push_cast
        rw [← mul_pow]
        norm_num

end Turnpike.FactorBound
