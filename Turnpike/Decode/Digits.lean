module

public import Turnpike.Decode.Eigen

/-!
# The packing `λ` and its digits

At the coordinates `βs` of `b_P`, the eigenvalue `λ(βs) = ∑_i (b_{E_i} + H) β₀^i` (`lamAt_eq`) is
the natural number with base-`β₀` digits `b_{E_i} + H`: the coefficients of `b_P` are integers with
`|b_k| ≤ H = L h(1)` (`abs_coeff_bPoly_le`), so these digits lie in `[0, 2H] ⊆ [0, β₀)`. The digits
of a number are recovered by division (`ofDigits_div_pow_mod`), so `bOf` decodes `b_P` from
`λ(βs)` (`sparseCoeff_bOf`).
-/

@[expose] public section

open Background

namespace Turnpike.Decode.Impl

open Turnpike Polynomial Finset

/-! ### The coefficients of `b_P` -/

theorem eval_one_hPoly (D : List ℕ) :
    (hPoly D).eval 1 = ((numPoints D + 2 * D.length : ℕ) : ℤ) := by
  have key : ∀ l : List ℕ,
      ((l.map fun d ↦ (X : ℤ[X]) ^ (diam D + d) + X ^ (diam D - d)).sum).eval 1 =
        2 * (l.length : ℤ) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, eval_add, ih, eval_pow, eval_X, one_pow,
        List.length_cons]
      push_cast
      ring
  rw [hPoly, eval_add, key, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
  push_cast
  ring

theorem coeff_le_eval_one {p : ℤ[X]} (hp : ∀ k, 0 ≤ p.coeff k) (k : ℕ) : p.coeff k ≤ p.eval 1 := by
  rw [eval_eq_sum_range]
  simp only [one_pow, mul_one]
  by_cases hk : k ≤ p.natDegree
  · exact single_le_sum (fun i _ ↦ hp i) (mem_range.2 (Nat.lt_succ_of_le hk))
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact sum_nonneg fun i _ ↦ hp i

/-- The coefficients of `b_P` are bounded by `H = L h(1)`. -/
theorem abs_coeff_bPoly_le {D : List ℕ} {P : ℤ[X]} (hP : IsRealizingM D P) (k : ℕ) :
    |(bPoly P).coeff k| ≤ hBound D := by
  have hQ : ∀ j, 0 ≤ P.reverse.coeff j := fun j ↦ by rw [coeff_reverse]; exact hP.1 _
  have hQdeg : P.reverse.natDegree ≤ diam D := (reverse_natDegree_le P).trans hP.2.2.1.le
  have hh : ∀ j, 0 ≤ (hPoly D).coeff j := by
    intro j
    rw [← hP.2.2.2.2, coeff_mul]
    exact sum_nonneg fun x _ ↦ mul_nonneg (hP.1 _) (hQ _)
  have hexp : (bPoly P).coeff k = ∑ x ∈ antidiagonal k,
      ((x.1 : ℤ) - x.2) * (P.coeff x.1 * P.reverse.coeff x.2) := by
    rw [bPoly, coeff_sub, coeff_mul, coeff_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [coeff_dOp', coeff_dOp']
    ring
  have hterm : ∀ x ∈ antidiagonal k, |((x.1 : ℤ) - x.2) * (P.coeff x.1 * P.reverse.coeff x.2)| ≤
      (diam D : ℤ) * (P.coeff x.1 * P.reverse.coeff x.2) := by
    intro x _
    rw [abs_mul, abs_of_nonneg (mul_nonneg (hP.1 _) (hQ _))]
    by_cases h0 : P.coeff x.1 * P.reverse.coeff x.2 = 0
    · simp [h0]
    · have h1 : x.1 ≤ diam D := hP.2.2.1 ▸ le_natDegree_of_ne_zero (left_ne_zero_of_mul h0)
      have h2 : x.2 ≤ diam D := (le_natDegree_of_ne_zero (right_ne_zero_of_mul h0)).trans hQdeg
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hP.1 _) (hQ _))
      rw [abs_le]
      constructor <;> omega
  calc |(bPoly P).coeff k|
      ≤ ∑ x ∈ antidiagonal k, |((x.1 : ℤ) - x.2) * (P.coeff x.1 * P.reverse.coeff x.2)| := by
        rw [hexp]
        exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ antidiagonal k, (diam D : ℤ) * (P.coeff x.1 * P.reverse.coeff x.2) :=
        sum_le_sum hterm
    _ = (diam D : ℤ) * (hPoly D).coeff k := by rw [← mul_sum, ← coeff_mul, hP.2.2.2.2]
    _ ≤ (diam D : ℤ) * (hPoly D).eval 1 :=
        mul_le_mul_of_nonneg_left (coeff_le_eval_one hh k) (Nat.cast_nonneg _)
    _ = hBound D := by rw [eval_one_hPoly, hBound]; push_cast; ring

/-! ### Digits -/

theorem ofDigits_div_pow_mod {B : ℕ} {ds : List ℕ} (hd : ∀ x ∈ ds, x < B) {i : ℕ}
    (hi : i < ds.length) : Nat.ofDigits B ds / B ^ i % B = ds[i] := by
  induction ds generalizing i with
  | nil => simp at hi
  | cons a ds ih =>
    have ha : a < B := hd a List.mem_cons_self
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) ha
    rw [Nat.ofDigits_cons]
    cases i with
    | zero => simp [Nat.mod_eq_of_lt ha]
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt ha,
        zero_add, List.getElem_cons_succ]
      exact ih (fun x hx ↦ hd x (List.mem_cons_of_mem _ hx)) (by simpa using hi)

theorem cast_ofDigits (B : ℕ) (ds : List ℕ) :
    ((Nat.ofDigits B ds : ℕ) : ℚ) = ∑ i ∈ range ds.length, (ds.getD i 0 : ℚ) * (B : ℚ) ^ i := by
  induction ds with
  | nil => simp
  | cons a ds ih =>
    rw [Nat.ofDigits_cons, List.length_cons, sum_range_succ', Nat.cast_add, Nat.cast_mul, ih,
      mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun j _ ↦ by ring

/-! ### The packing at a realization -/

variable {d : ℕ} {D : List ℕ} {W : List (List (ℕ × ℚ))} {P : ℤ[X]} (βs : Fin d → ℚ)

theorem coeff_bP {e : ℕ} (hb : (bPoly P).map (Int.castRingHom ℚ) =
      ∑ l : Fin d, βs l • sparsePoly (W.getD l [])) :
    (((bPoly P).coeff e : ℤ) : ℚ) = ∑ l : Fin d, βs l * sparseCoeff (W.getD l []) e := by
  have := congrArg (fun p ↦ p.coeff e) hb
  simp only [coeff_map, eq_intCast, finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    coeff_sparsePoly] at this
  exact this

theorem lamAt_eq (hb : (bPoly P).map (Int.castRingHom ℚ) =
      ∑ l : Fin d, βs l • sparsePoly (W.getD l [])) :
    lamAt d D W βs = ∑ i ∈ range (wExps W).length,
      ((hBound D : ℚ) + ((bPoly P).coeff ((wExps W).getD i 0) : ℚ)) * (base D : ℚ) ^ i := by
  rw [lamAt, lam0, sum_list_range]
  simp only [lamCoef, sum_list_range, sum_mul, add_mul, sum_add_distrib, coeff_bP βs hb]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun l _ ↦ by ring

/-- The digits of `λ(βs)`. -/
noncomputable def digitList (D : List ℕ) (W : List (List (ℕ × ℚ))) (P : ℤ[X]) : List ℕ :=
  (List.range (wExps W).length).map fun i ↦
    ((bPoly P).coeff ((wExps W).getD i 0) + (hBound D : ℤ)).toNat

theorem lt_base_of_mem_digitList (hP : IsRealizingM D P) {x : ℕ} (hx : x ∈ digitList D W P) :
    x < base D := by
  simp only [digitList, List.mem_map, List.mem_range] at hx
  obtain ⟨i, -, rfl⟩ := hx
  have := abs_coeff_bPoly_le hP ((wExps W).getD i 0)
  rw [abs_le] at this
  rw [base]
  omega

theorem getD_digitList (hP : IsRealizingM D P) {i : ℕ} (hi : i < (wExps W).length) :
    (((digitList D W P).getD i 0 : ℕ) : ℚ) =
      (hBound D : ℚ) + ((bPoly P).coeff ((wExps W).getD i 0) : ℚ) := by
  rw [digitList, getD_map_range _ _ _ hi]
  have := abs_coeff_bPoly_le hP ((wExps W).getD i 0)
  rw [abs_le] at this
  have h0 : 0 ≤ (bPoly P).coeff ((wExps W).getD i 0) + (hBound D : ℤ) := by omega
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
  push_cast
  ring

/-- At a realization, `λ(βs)` is the natural number with the digits `digitList`. -/
theorem lamAt_eq_ofDigits (hP : IsRealizingM D P) (hb : (bPoly P).map (Int.castRingHom ℚ) =
      ∑ l : Fin d, βs l • sparsePoly (W.getD l [])) :
    lamAt d D W βs = ((Nat.ofDigits (base D) (digitList D W P) : ℕ) : ℚ) := by
  rw [lamAt_eq βs hb, cast_ofDigits]
  have hlen : (digitList D W P).length = (wExps W).length := by simp [digitList]
  rw [hlen]
  exact sum_congr rfl fun i hi ↦ by
    rw [getD_digitList hP (mem_range.1 hi)]

theorem ofDigits_lt (hL : 0 < diam D) (hP : IsRealizingM D P) :
    Nat.ofDigits (base D) (digitList D W P) < base D ^ (wExps W).length := by
  have hlen : (digitList D W P).length = (wExps W).length := by simp [digitList]
  rw [← hlen]
  have h1 : 1 ≤ hBound D := by
    rw [hBound]
    exact Nat.one_le_iff_ne_zero.2 (mul_ne_zero (by omega) (by rw [numPoints]; omega))
  exact Nat.ofDigits_lt_base_pow_length (by rw [base]; omega)
    fun x hx ↦ lt_base_of_mem_digitList hP hx

/-- The digits decode the coefficients of `b_P` on `wExps W`. -/
theorem digitsOf_ofDigits (hP : IsRealizingM D P) :
    digitsOf D W (Nat.ofDigits (base D) (digitList D W P)) =
      (wExps W).map fun e ↦ ((bPoly P).coeff e : ℚ) := by
  have hlen : (digitList D W P).length = (wExps W).length := by simp [digitList]
  refine List.ext_getElem (by simp [digitsOf]) fun i h₁ h₂ ↦ ?_
  have hi : i < (wExps W).length := by simpa [digitsOf] using h₁
  simp only [digitsOf, List.getElem_map, List.getElem_range]
  rw [ofDigits_div_pow_mod (fun x hx ↦ lt_base_of_mem_digitList hP hx) (by rw [hlen]; exact hi),
    ← List.getD_eq_getElem _ 0 (by rw [hlen]; exact hi), getD_digitList hP hi,
    List.getD_eq_getElem _ _ hi]
  ring

end Turnpike.Decode.Impl
