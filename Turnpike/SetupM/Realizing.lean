module

public import Turnpike.DefsM
public import Turnpike.Setup.Bridge

/-!
# Realizing polynomials with multiplicities: basic facts

Facts about the realizing polynomials `P = ∑ m_u x^u` of `IsRealizingM` (the multiplicities `m_u`
are nonnegative integers, `m_0 > 0`, the degree is `L`, `P(1) = n` and `P P^# = h`).

* The coefficients of `P^#` (`IsRealizingM.coeff_reverse`); the leading coefficient `m_L` is
  positive.
* The sites lie in the candidate set `C` (`IsRealizingM.mem_candSet_of_coeff_ne_zero`, also for
  `P^#`): for `0 < k < L` with `m_k > 0`, the coefficients of `P P^# = h` at `L + k` and at
  `2L - k` are at least `m_k m_0` and `m_L m_k`, so `k` and `L - k` are distances.
* `c_L = h(0) = m_0 m_L > 0` (`IsRealizingM.cL_eq`, `IsRealizingM.cL_pos`).
* The central coefficient of `h` is `sZero D` (`coeff_hPoly_diam`), and it is `∑ m_u²`, the
  central coefficient of `P P^#` (`IsRealizingM.sum_sq`, `IsRealizingM.sum_sq_reverse`).
* `b_P + 𝒟h = 2 (𝒟P) P^#`, and `b_P` is centered (as for sets: the pair of exponents `(u, v)` of
  `P` and `P^#` has weight `u - v`, the reflected pair `(L - v, L - u)` the same weight at the
  reflected exponent, and positive products only occur at exponents of `h`).
-/

public section

namespace Turnpike.SetupM

open Polynomial Finset Setup

/-! ### The central coefficient of `h` -/

theorem sum_map_ite_zero (D : List ℕ) :
    (D.map fun d ↦ if d = 0 then (2 : ℤ) else 0).sum = 2 * D.count 0 := by
  induction D with
  | nil => simp
  | cons d D ih =>
    rw [List.map_cons, List.sum_cons, ih, List.count_cons]
    by_cases h : d = 0
    · simp [h]
      ring
    · simp [h]

/-- The central coefficient of `h` is `n` plus twice the number of zero distances. -/
theorem coeff_hPoly_diam (D : List ℕ) : (hPoly D).coeff (diam D) = sZero D := by
  rw [coeff_hPoly, ite_eq_left rfl, sZero]
  have : (D.map fun d ↦ (if diam D = diam D + d then (1 : ℤ) else 0) +
      (if diam D = diam D - d then 1 else 0)) = D.map fun d ↦ if d = 0 then (2 : ℤ) else 0 := by
    refine List.map_congr_left fun d hd ↦ ?_
    have := le_diam hd
    by_cases h : d = 0
    · simp [h]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h, add_zero]
  rw [this, sum_map_ite_zero]
  push_cast
  ring

namespace IsRealizingM

variable {D : List ℕ} {P : ℤ[X]}

theorem ne_zero (hP : IsRealizingM D P) : P ≠ 0 := fun h ↦ by
  simpa [h] using hP.2.1

theorem coeff_nonneg (hP : IsRealizingM D P) (k : ℕ) : 0 ≤ P.coeff k := hP.1 k

theorem coeff_pos (hP : IsRealizingM D P) {k : ℕ} (hk : P.coeff k ≠ 0) : 0 < P.coeff k :=
  lt_of_le_of_ne (hP.1 k) (Ne.symm hk)

theorem coeff_eq_zero_of_lt (hP : IsRealizingM D P) {k : ℕ} (hk : diam D < k) :
    P.coeff k = 0 :=
  coeff_eq_zero_of_natDegree_lt (hP.2.2.1 ▸ hk)

theorem le_diam_of_coeff_ne_zero (hP : IsRealizingM D P) {k : ℕ} (hk : P.coeff k ≠ 0) :
    k ≤ diam D := by
  by_contra h
  exact hk (coeff_eq_zero_of_lt hP (by omega))

/-- The multiplicity at `L` is positive. -/
theorem coeff_diam_pos (hP : IsRealizingM D P) : 0 < P.coeff (diam D) := by
  have h := leadingCoeff_ne_zero.2 (ne_zero hP)
  rw [leadingCoeff, hP.2.2.1] at h
  exact coeff_pos hP h

theorem coeff_reverse (hP : IsRealizingM D P) (k : ℕ) :
    P.reverse.coeff k = if k ≤ diam D then P.coeff (diam D - k) else 0 := by
  rw [Polynomial.coeff_reverse, hP.2.2.1]
  split_ifs with h
  · rw [revAt_le h]
  · rw [← revAtFun_eq, revAtFun, ite_eq_right h]
    exact coeff_eq_zero_of_lt hP (by omega)

theorem coeff_reverse_of_le (hP : IsRealizingM D P) {k : ℕ} (hk : k ≤ diam D) :
    P.reverse.coeff k = P.coeff (diam D - k) := by
  rw [coeff_reverse hP, ite_eq_left hk]

theorem coeff_reverse_nonneg (hP : IsRealizingM D P) (k : ℕ) : 0 ≤ P.reverse.coeff k := by
  rw [coeff_reverse hP]
  split_ifs
  · exact coeff_nonneg hP _
  · exact le_rfl

/-- The sites of a realizing polynomial are candidate sites: a site `0 < k < L` has the
distances `k` and `L - k` to the two endpoints. -/
theorem mem_candSet_of_coeff_ne_zero (hP : IsRealizingM D P) {k : ℕ} (hk : P.coeff k ≠ 0) :
    k ∈ candSet D := by
  have hkL := le_diam_of_coeff_ne_zero hP hk
  have hkp := coeff_pos hP hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact zero_mem_candSet D
  rcases eq_or_lt_of_le hkL with rfl | hkL'
  · exact diam_mem_candSet D
  refine mem_union_right _ (mem_filter.2 ⟨mem_range.2 hkL', hk0, ?_, ?_⟩)
  · apply mem_of_coeff_hPoly_ne_zero hk0
    rw [← hP.2.2.2.2]
    have := le_coeff_mul (coeff_nonneg hP) (coeff_reverse_nonneg hP) k (diam D)
    rw [coeff_reverse_of_le hP le_rfl, Nat.sub_self, add_comm] at this
    have := mul_pos hkp hP.2.1
    omega
  · apply mem_of_coeff_hPoly_ne_zero (by omega)
    rw [← hP.2.2.2.2]
    have := le_coeff_mul (coeff_nonneg hP) (coeff_reverse_nonneg hP) (diam D) (diam D - k)
    rw [coeff_reverse_of_le hP (Nat.sub_le _ _), Nat.sub_sub_self hkL] at this
    have := mul_pos (coeff_diam_pos hP) hkp
    omega

/-- The sites of the reversal of a realizing polynomial are candidate sites (`L - C = C`). -/
theorem mem_candSet_of_coeff_reverse_ne_zero (hP : IsRealizingM D P) {k : ℕ}
    (hk : P.reverse.coeff k ≠ 0) : k ∈ candSet D := by
  rw [coeff_reverse hP] at hk
  split_ifs at hk with h
  · have := diam_sub_mem_candSet (mem_candSet_of_coeff_ne_zero hP hk)
    rwa [Nat.sub_sub_self h] at this
  · exact absurd rfl hk

/-- `c_L = h(0)` is the product of the multiplicities at `0` and `L`. -/
theorem cL_eq (hP : IsRealizingM D P) : cL D = P.coeff 0 * P.coeff (diam D) := by
  rw [cL, ← hP.2.2.2.2, mul_coeff_zero, coeff_reverse_of_le hP (Nat.zero_le _), Nat.sub_zero]

theorem cL_pos (hP : IsRealizingM D P) : 0 < cL D := by
  rw [cL_eq hP]
  exact mul_pos hP.2.1 (coeff_diam_pos hP)

/-- The central coefficient of `P P^#` is `∑ m_u²`. -/
theorem coeff_mul_reverse_diam (hP : IsRealizingM D P) :
    (P * P.reverse).coeff (diam D) = ∑ k ∈ range (diam D + 1), P.coeff k * P.coeff k := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk : k ≤ diam D := Nat.lt_succ_iff.1 (mem_range.1 hk)
  rw [coeff_reverse_of_le hP (Nat.sub_le _ _), Nat.sub_sub_self hk]

/-- `∑_{u ∈ C} m_u² = sZero D`. -/
theorem sum_sq (hP : IsRealizingM D P) :
    ∑ u ∈ candSet D, P.coeff u * P.coeff u = sZero D := by
  rw [← coeff_hPoly_diam, ← hP.2.2.2.2, coeff_mul_reverse_diam hP]
  refine (sum_subset (fun u hu ↦ mem_range.2 (Nat.lt_succ_of_le (le_diam_of_mem_candSet hu)))
    fun u _ hu ↦ ?_)
  by_cases h : P.coeff u = 0
  · rw [h, zero_mul]
  · exact absurd (mem_candSet_of_coeff_ne_zero hP h) hu

/-- `∑_{u ∈ C} (P^#)_u² = sZero D`. -/
theorem sum_sq_reverse (hP : IsRealizingM D P) :
    ∑ u ∈ candSet D, P.reverse.coeff u * P.reverse.coeff u = sZero D := by
  have : ∑ u ∈ candSet D, P.reverse.coeff u * P.reverse.coeff u =
      ∑ u ∈ range (diam D + 1), P.reverse.coeff u * P.reverse.coeff u := by
    refine sum_subset (fun u hu ↦ mem_range.2 (Nat.lt_succ_of_le (le_diam_of_mem_candSet hu)))
      fun u _ hu ↦ ?_
    by_cases h : P.reverse.coeff u = 0
    · rw [h, zero_mul]
    · exact absurd (mem_candSet_of_coeff_reverse_ne_zero hP h) hu
  rw [this, ← coeff_hPoly_diam, ← hP.2.2.2.2, coeff_mul_reverse_diam hP, ← sum_range_reflect]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk : k < diam D + 1 := mem_range.1 hk
  rw [coeff_reverse_of_le hP (by omega)]
  congr 2 <;> omega

/-- `b_P + 𝒟h = 2 (𝒟P) P^#`. -/
theorem bPoly_add_dOp_hPoly (hP : IsRealizingM D P) :
    bPoly P + dOp (hPoly D) = 2 * (dOp P * P.reverse) := by
  rw [← hP.2.2.2.2, dOp_mul, bPoly]
  ring

/-- The coefficient of `b_P` at `a` as a sum over pairs of exponents `u, v ≤ L` of `P`, with
`u + (L - v) = a` and weight `u - (L - v)`. -/
theorem coeff_bPoly_eq (hP : IsRealizingM D P) (a : ℕ) :
    (bPoly P).coeff a = ∑ i ∈ range (diam D + 1), ∑ j ∈ range (diam D + 1),
      if i + (diam D - j) = a then ((i : ℤ) - ((diam D - j : ℕ) : ℤ)) * (P.coeff i * P.coeff j)
      else 0 := by
  rw [coeff_bPoly, sum_antidiagonal_eq_sum_sum (range (diam D + 1)) (range (diam D + 1))
    (fun i j ↦ ((i : ℤ) - j) * (P.coeff i * P.reverse.coeff j))]
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj : j < diam D + 1 := mem_range.1 hj
    rw [show diam D + 1 - 1 - j = diam D - j by omega,
      coeff_reverse_of_le hP (Nat.sub_le _ _), Nat.sub_sub_self (by omega)]
  · intro i j h
    have hi : P.coeff i ≠ 0 := fun h' ↦ h (by simp [h'])
    have hj : P.reverse.coeff j ≠ 0 := fun h' ↦ h (by simp [h'])
    exact ⟨mem_range.2 (Nat.lt_succ_of_le (le_diam_of_coeff_ne_zero hP hi)),
      mem_range.2 (Nat.lt_succ_of_le (le_diam_of_mem_candSet
        (mem_candSet_of_coeff_reverse_ne_zero hP hj)))⟩

theorem isCentered_bPoly_int (hP : IsRealizingM D P) : IsCentered D (bPoly P) := by
  have hsymm : ∀ a ≤ 2 * diam D, (bPoly P).coeff a = (bPoly P).coeff (2 * diam D - a) := by
    intro a ha
    rw [coeff_bPoly_eq hP, coeff_bPoly_eq hP, sum_comm]
    refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
    have hi : i ≤ diam D := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have hj : j ≤ diam D := Nat.lt_succ_iff.1 (mem_range.1 hj)
    by_cases h : j + (diam D - i) = a
    · rw [ite_eq_left h, ite_eq_left (by omega)]
      push_cast [Nat.cast_sub hi, Nat.cast_sub hj]
      ring
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  have h0 : (bPoly P).coeff 0 = 0 := by simp [coeff_bPoly]
  refine ⟨fun a ha ↦ ?_, hsymm, h0, by rw [hsymm _ le_rfl, Nat.sub_self, h0]⟩
  rw [coeff_bPoly] at ha
  obtain ⟨x, hx, hne⟩ := exists_ne_zero_of_sum_ne_zero ha
  have h1 : P.coeff x.1 ≠ 0 := fun h' ↦ hne (by simp [h'])
  have h2 : P.reverse.coeff x.2 ≠ 0 := fun h' ↦ hne (by simp [h'])
  have := le_coeff_mul (coeff_nonneg hP) (coeff_reverse_nonneg hP) x.1 x.2
  rw [mem_antidiagonal.1 hx, hP.2.2.2.2] at this
  have := mul_pos (coeff_pos hP h1) (lt_of_le_of_ne (coeff_reverse_nonneg hP _) (Ne.symm h2))
  omega

/-- `b_P` is centered. -/
theorem isCentered_bPoly (hP : IsRealizingM D P) :
    IsCentered D ((bPoly P).map (Int.castRingHom ℚ)) :=
  (isCentered_map_iff _ (RingHom.injective_int _) D _).2 (isCentered_bPoly_int hP)

end IsRealizingM

end Turnpike.SetupM
