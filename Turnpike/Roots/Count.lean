module

public import Turnpike.Roots.HPoly
public import Turnpike.FactorBound.API
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.Separable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Multiplicities of the factors of `h`, and the bound on nonreciprocal factors

Let `K ⊆ ℂ` be a field of characteristic zero.

* **Multiplicities** (`rootMultiplicity_eq_count`). For `f ∈ ℤ[x]`, `f ≠ 0`, and `α ∈ ℂ`, the
  multiplicity of `α` as a root of `f` equals the number of times the minimal polynomial of `α`
  over `K` occurs among the monic irreducible factors of `f` in `K[x]` (`normalizedFactors`).
  Indeed `f = c ∏ g` over `K`, and each monic irreducible `g` is separable (characteristic zero),
  so it has `α` as a root of multiplicity `1` if `g` is the minimal polynomial of `α`, and `0`
  otherwise.
* **Counting** (`sum_count_le_card`): summing the multiplicities of distinct nonreciprocal
  factors gives at most the number of nonreciprocal factors with multiplicity.
* **The bound** (`card_nonrec_lt_two_mul_sBound`). For a totally real number field `K`, Theorem 6.3
  (`five_fourths_pow_card_nonrec_le`) gives `(5/4)^r ≤ ‖h‖` for the number `r` of nonreciprocal
  factors, since `h` is positive on `[0, ∞)` (`eval_hPoly_pos`). Here `‖h‖ ≤ n^4`
  (`sum_sq_coeff_hPoly_le`) and `log 2 ≤ 4 log(5/4)` since `(5/4)^4 ≥ 2`, so `r ≤ 16 log₂ n`, which
  is less than `2 sBound D = 16 (⌊log₂ n⌋ + 1)`.
-/

@[expose] public section

namespace Turnpike.Roots

open Polynomial UniqueFactorizationMonoid

/-! ### Multiplicities -/

section Mult

variable {K : Type*} [Field K] [CharZero K] [Algebra K ℂ]

/-- A monic irreducible `q` over `K` has `α` as a root of multiplicity `1` if it is the minimal
polynomial of `α`, and `0` otherwise. -/
theorem rootMultiplicity_map_of_irreducible [DecidableEq K[X]] {q : K[X]} (hq : q.Monic)
    (hirr : Irreducible q) (α : ℂ) :
    (q.map (algebraMap K ℂ)).rootMultiplicity α = if minpoly K α = q then 1 else 0 := by
  by_cases hα : aeval α q = 0
  · have hm : minpoly K α = q := (minpoly.eq_of_irreducible_of_monic hirr hα hq).symm
    simp only [hm, ↓reduceIte]
    refine le_antisymm (rootMultiplicity_le_one_of_separable hirr.separable.map α) ?_
    refine (rootMultiplicity_pos (hq.map _).ne_zero).mpr ?_
    rwa [IsRoot, eval_map_algebraMap]
  · have hm : minpoly K α ≠ q := fun hm ↦ hα (hm ▸ minpoly.aeval K α)
    simp only [hm, ↓reduceIte]
    exact rootMultiplicity_eq_zero (by rwa [IsRoot, eval_map_algebraMap])

theorem rootMultiplicity_map_prod [DecidableEq K[X]] (s : Multiset K[X])
    (hs : ∀ q ∈ s, q.Monic ∧ Irreducible q) (α : ℂ) :
    (s.prod.map (algebraMap K ℂ)).rootMultiplicity α = s.count (minpoly K α) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons q s ih =>
    have hq := hs q (Multiset.mem_cons_self q s)
    have hs' : ∀ q ∈ s, q.Monic ∧ Irreducible q := fun q h ↦ hs q (Multiset.mem_cons_of_mem h)
    have hsm : s.prod.Monic := by
      simpa using monic_multiset_prod_of_monic s (fun q ↦ q) fun q h ↦ (hs' q h).1
    rw [Multiset.prod_cons, Polynomial.map_mul, rootMultiplicity_mul
      (((hq.1.map _).mul (hsm.map _)).ne_zero), ih hs', rootMultiplicity_map_of_irreducible hq.1
      hq.2, Multiset.count_cons, add_comm]

/-- The multiplicity of a root `α` of `f ∈ ℤ[x]` is the multiplicity of the minimal polynomial
of `α` over `K` among the monic irreducible factors of `f` in `K[x]`. -/
theorem rootMultiplicity_eq_count [DecidableEq K] [DecidableEq K[X]] {f : ℤ[X]} (hf : f ≠ 0)
    (α : ℂ) :
    (f.map (Int.castRingHom ℂ)).rootMultiplicity α =
      (normalizedFactors (f.map (algebraMap ℤ K))).count (minpoly K α) := by
  set fK := f.map (algebraMap ℤ K)
  have hfK : fK ≠ 0 := by
    rw [Ne, Polynomial.map_eq_zero_iff (algebraMap ℤ K).injective_int]
    exact hf
  have hs : ∀ q ∈ normalizedFactors fK, q.Monic ∧ Irreducible q := fun q hq ↦ by
    have hirr := irreducible_of_normalized_factor q hq
    refine ⟨?_, hirr⟩
    rw [← normalize_normalized_factor q hq]
    exact monic_normalize hirr.ne_zero
  obtain ⟨u, hu⟩ := prod_normalizedFactors hfK
  obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.mp (Units.isUnit u)
  have hmap : f.map (Int.castRingHom ℂ) = fK.map (algebraMap K ℂ) := by
    rw [Polynomial.map_map]
    congr 1
    exact RingHom.ext_int _ _
  have hsm : (normalizedFactors fK).prod.Monic := by
    simpa using monic_multiset_prod_of_monic _ (fun q ↦ q) fun q h ↦ (hs q h).1
  have hc0 : algebraMap K ℂ c ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (algebraMap K ℂ).injective]
    exact hc.ne_zero
  have hfac : fK.map (algebraMap K ℂ) =
      (normalizedFactors fK).prod.map (algebraMap K ℂ) * C (algebraMap K ℂ c) := by
    conv_lhs => rw [← hu, ← hcu]
    rw [Polynomial.map_mul, map_C]
  rw [hmap, hfac, rootMultiplicity_mul (mul_ne_zero (hsm.map _).ne_zero (C_ne_zero.mpr hc0)),
    rootMultiplicity_C, add_zero, rootMultiplicity_map_prod _ hs]

end Mult

/-! ### Counting -/

theorem sum_count_le_card {α : Type*} [DecidableEq α] (s : Finset α) (m : Multiset α) :
    ∑ a ∈ s, m.count a ≤ Multiset.card m := by
  rw [← Multiset.toFinset_sum_count_eq]
  calc ∑ a ∈ s, m.count a ≤ ∑ a ∈ s ∪ m.toFinset, m.count a :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = ∑ a ∈ m.toFinset, m.count a := by
        refine (Finset.sum_subset Finset.subset_union_right fun a _ ha ↦ ?_).symm
        rwa [Multiset.count_eq_zero, ← Multiset.mem_toFinset]

theorem sum_count_le_card_filter {α : Type*} [DecidableEq α] {p : α → Prop} [DecidablePred p]
    (s : Finset α) (hs : ∀ a ∈ s, p a) (m : Multiset α) :
    ∑ a ∈ s, m.count a ≤ Multiset.card (m.filter p) := by
  calc ∑ a ∈ s, m.count a = ∑ a ∈ s, (m.filter p).count a :=
        Finset.sum_congr rfl fun a ha ↦ (Multiset.count_filter_of_pos (hs a ha)).symm
    _ ≤ _ := sum_count_le_card s _

/-! ### The bound -/

variable {D : List ℕ} {P : ℤ[X]}

/-- `h` is positive on `[0, ∞)`: its coefficients are nonnegative and `h(0) = c_L > 0`. -/
theorem eval_hPoly_pos (hP : IsRealizingM D P) {x : ℝ} (hx : 0 ≤ x) :
    0 < ((hPoly D).map (Int.castRingHom ℝ)).eval x := by
  rw [eval_map, eval₂_eq_sum_range]
  have h0 : (0 : ℤ) < (hPoly D).coeff 0 :=
    lt_of_le_of_ne (coeff_hPoly_nonneg hP 0) (coeff_zero_hPoly_ne hP).symm
  have h0' : (0 : ℝ) < ((hPoly D).coeff 0 : ℝ) := by exact_mod_cast h0
  calc (0 : ℝ) < (Int.castRingHom ℝ) ((hPoly D).coeff 0) * x ^ 0 := by simpa using h0'
    _ ≤ ∑ i ∈ Finset.range ((hPoly D).natDegree + 1),
          (Int.castRingHom ℝ) ((hPoly D).coeff i) * x ^ i := by
        refine Finset.single_le_sum (f := fun i ↦ (Int.castRingHom ℝ) ((hPoly D).coeff i) * x ^ i)
          (fun i _ ↦ mul_nonneg ?_ (pow_nonneg hx i)) (Finset.mem_range.mpr (Nat.succ_pos _))
        simpa using (Int.cast_nonneg (R := ℝ) (coeff_hPoly_nonneg hP i))

theorem log_two_le_four_mul_log_five_fourths : Real.log 2 ≤ 4 * Real.log (5 / 4) := by
  have h : Real.log ((5 / 4 : ℝ) ^ 4) = 4 * Real.log (5 / 4) := by
    rw [Real.log_pow]
    norm_num
  rw [← h]
  exact Real.log_le_log (by norm_num) (by norm_num)

/-- **The number of nonreciprocal factors of `h`** over a totally real number field, with
multiplicity, is less than `2 sBound D`. -/
theorem card_nonrec_lt_two_mul_sBound (hP : IsRealizingM D P) {K : Type} [Field K]
    [NumberField K] [NumberField.IsTotallyReal K] [DecidableEq K]
    [DecidablePred fun g : K[X] ↦ ∀ c : K, g.reverse ≠ C c * g] :
    ((normalizedFactors ((hPoly D).map (algebraMap ℤ K))).filter
        fun g ↦ ∀ c : K, g.reverse ≠ C c * g).card < 2 * sBound D := by
  set N := ((normalizedFactors ((hPoly D).map (algebraMap ℤ K))).filter
    fun g ↦ ∀ c : K, g.reverse ≠ C c * g).card
  set S := ∑ j ∈ Finset.range ((hPoly D).natDegree + 1), ((hPoly D).coeff j : ℝ) ^ 2
  have hS : (5 / 4 : ℝ) ^ N ≤ S := by
    convert five_fourths_pow_card_nonrec_le (K := K) fun x hx ↦ eval_hPoly_pos hP hx
  set n := numPoints D
  have hn : (0 : ℝ) < n := by
    have : 0 < n := Nat.succ_pos _
    exact_mod_cast this
  have hlog : (N : ℝ) * Real.log (5 / 4) ≤ 4 * Real.log n := by
    have h4 : Real.log ((n : ℝ) ^ 4) = 4 * Real.log n := by
      rw [Real.log_pow]
      norm_num
    rw [← Real.log_pow, ← h4]
    exact Real.log_le_log (by positivity) (hS.trans (sum_sq_coeff_hPoly_le hP))
  -- `n < 2^(k + 1)` with `k = ⌊log₂ n⌋`
  set k := Nat.log 2 n
  have hnk : (n : ℝ) < 2 ^ (k + 1) := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    exact_mod_cast this
  have hlogn : Real.log n < (k + 1) * Real.log 2 := by
    have h1 : Real.log ((2 : ℝ) ^ (k + 1)) = (k + 1) * Real.log 2 := by
      rw [Real.log_pow]
      push_cast
      ring
    rw [← h1]
    exact Real.log_lt_log hn hnk
  have h54 : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
  have h2 := log_two_le_four_mul_log_five_fourths
  have hk : (0 : ℝ) ≤ k + 1 := by positivity
  have key : (N : ℝ) * Real.log (5 / 4) < 16 * (k + 1) * Real.log (5 / 4) := by nlinarith
  have : (N : ℝ) < 16 * (k + 1) := lt_of_mul_lt_mul_right key h54.le
  have : N < 16 * (k + 1) := by exact_mod_cast this
  change N < 2 * (8 * (k + 1))
  omega

end Turnpike.Roots
