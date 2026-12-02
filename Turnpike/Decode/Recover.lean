module

public import Turnpike.Decode.Digits

/-!
# Recovering the multiplicities

Given the decoded `b = b_P`, the system `pSys` asks for site values `x_j`, `j ∈ C`, such that
`Q = ∑_j x_j x^j` satisfies `h 𝒟Q = a Q` with `a = (𝒟h + b) / 2` and `Q(1) = n`
(`solves_pSys_iff`, `coeff_pEq`). The multiplicities of `P` solve it, and the solution is unique:
two polynomial solutions `P`, `Q` of `h 𝒟y = a y` satisfy `𝒟P · Q = P · 𝒟Q`, so `Q` is a constant
multiple of `P` (`eq_C_mul_of_dOp`, comparing the lowest coefficients of `Q - (Q(0)/P(0)) P`), and
`Q(1) = P(1)` fixes the constant. So `decodeRoot` returns the site list of `P`
(`decodeRoot_eq`).
-/

@[expose] public section

open Background

namespace Turnpike.Decode.Impl

open Turnpike Polynomial Finset Matrix

/-! ### A Wronskian argument -/

theorem dOp_sub {R : Type*} [CommRing R] (p q : R[X]) : dOp (p - q) = dOp p - dOp q := by
  rw [dOp, dOp, dOp, derivative_sub, mul_sub]

theorem dOp_C_mul {R : Type*} [CommRing R] (c : R) (p : R[X]) : dOp (C c * p) = C c * dOp p := by
  rw [dOp, dOp, derivative_C_mul]
  ring

/-- If `𝒟P · Q = P · 𝒟Q` and `P(0) ≠ 0`, then `Q = (Q(0) / P(0)) P`. -/
theorem eq_C_mul_of_dOp {P Q : ℚ[X]} (hP0 : P.coeff 0 ≠ 0) (hW : dOp P * Q = P * dOp Q) :
    Q = C (Q.coeff 0 / P.coeff 0) * P := by
  set R := Q - C (Q.coeff 0 / P.coeff 0) * P
  have hR0 : R.coeff 0 = 0 := by
    simp only [R, coeff_sub, coeff_C_mul]
    field_simp
    ring
  have hRW : dOp P * R = P * dOp R := by
    simp only [R, dOp_sub, dOp_C_mul, mul_sub, hW]
    ring
  by_contra hne
  have hR : R ≠ 0 := fun h ↦ hne (by rw [← sub_eq_zero]; exact h)
  set k := R.natTrailingDegree
  have hk : R.coeff k ≠ 0 := trailingCoeff_ne_zero.2 hR
  have hk0 : k ≠ 0 := fun h ↦ hk (by rw [h]; exact hR0)
  have hlow : ∀ i < k, R.coeff i = 0 := fun i hi ↦ coeff_eq_zero_of_lt_natTrailingDegree hi
  have h1 : (dOp P * R).coeff k = 0 := by
    rw [mul_comm, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ R.coeff a * (dOp P).coeff b)]
    refine sum_eq_zero fun i hi ↦ ?_
    rcases (Nat.lt_or_ge i k) with h | h
    · rw [hlow i h, zero_mul]
    · have : i = k := le_antisymm (Nat.lt_succ_iff.1 (mem_range.1 hi)) h
      rw [this, Nat.sub_self, coeff_dOp', Nat.cast_zero, zero_mul, mul_zero]
  have h2 : (P * dOp R).coeff k = P.coeff 0 * ((k : ℚ) * R.coeff k) := by
    rw [mul_comm, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (dOp R).coeff a * P.coeff b), sum_eq_single k]
    · rw [Nat.sub_self, coeff_dOp', mul_comm]
    · intro i hi hik
      have : i < k := lt_of_le_of_ne (Nat.lt_succ_iff.1 (mem_range.1 hi)) hik
      rw [coeff_dOp', hlow i this, mul_zero, zero_mul]
    · intro h
      exact absurd (mem_range.2 (Nat.lt_succ_self k)) h
  rw [hRW, h2] at h1
  rcases mul_eq_zero.1 h1 with h | h
  · exact hP0 h
  · rcases mul_eq_zero.1 h with h | h
    · exact hk0 (by exact_mod_cast h)
    · exact hk h

/-! ### The system for the sites -/

variable {D : List ℕ} {W : List (List (ℕ × ℚ))}

/-- `Q = ∑_j x_j x^{C_j}`. -/
noncomputable def polyOf (D : List ℕ) (x : Fin (candList D).length → ℚ) : ℚ[X] :=
  ∑ j : Fin (candList D).length, monomial (candList D)[j] (x j)

/-- `a = (𝒟h + b) / 2` for a sparse `b`. -/
noncomputable def aOf (D : List ℕ) (b : List (ℕ × ℚ)) : ℚ[X] :=
  C (1 / 2) * (dOp ((hPoly D).map (Int.castRingHom ℚ)) + sparsePoly b)

/-- The left side of the row `k` of `pSys`. -/
def pEq (D : List ℕ) (b : List (ℕ × ℚ)) (x : Fin (candList D).length → ℚ) (k : ℕ) : ℚ :=
  ∑ j : Fin (candList D).length, (pRow D b k).getD j 0 * x j

theorem coeff_aOf (b : List (ℕ × ℚ)) (m : ℕ) :
    (aOf D b).coeff m = 1 / 2 * ((m : ℚ) * hCoef D m + sparseCoeff b m) := by
  rw [aOf, coeff_C_mul, coeff_add, coeff_dOp', coeff_map, coeff_sparsePoly, hCoef_eq]
  simp

/-- The row `k` of `pSys` is the coefficient of `x^k` in `h 𝒟Q - a Q`. -/
theorem coeff_pEq (b : List (ℕ × ℚ)) (x : Fin (candList D).length → ℚ) (k : ℕ) :
    ((hPoly D).map (Int.castRingHom ℚ) * dOp (polyOf D x) - aOf D b * polyOf D x).coeff k =
      pEq D b x k := by
  rw [polyOf, dOp_sum, mul_sum, mul_sum, coeff_sub, finsetSum_coeff, finsetSum_coeff, pEq,
    ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [dOp_monomial, coeff_mul_monomial_eq, coeff_mul_monomial_eq, pRow,
    List.getD_eq_getElem _ _ (by simp), List.getElem_map]
  simp only [Fin.getElem_fin]
  split_ifs with h
  · rw [coeff_aOf, coeff_map, hCoef_eq]
    simp only [eq_intCast]
    rw [Nat.cast_sub h]
    ring
  · simp

theorem getD_matOf_pSys (b : List (ℕ × ℚ)) (x : Fin (candList D).length → ℚ)
    (i : Fin ((kF D W).length + 1)) :
    (matOf ((kF D W).length + 1) (candList D).length (pSys D W b) *ᵥ x) i =
      if h : (i : ℕ) < (kF D W).length then pEq D b x (kF D W)[(i : ℕ)] else ∑ j, x j := by
  simp only [mulVec, dotProduct, matOf, pSys, pEq]
  by_cases h : (i : ℕ) < (kF D W).length
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    rw [List.getD_append _ _ _ _ (by simpa using h), List.getD_eq_getElem _ _ (by simpa using h),
      List.getElem_map]
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    have hi : (i : ℕ) = (kF D W).length := by omega
    rw [List.getD_append_right _ _ _ _ (by simp [hi]), List.length_map, hi, Nat.sub_self]
    simp only [List.getD_cons_zero]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, one_mul]

theorem vecOf_pRhs (i : Fin ((kF D W).length + 1)) :
    vecOf ((kF D W).length + 1) (pRhs D W) i =
      if (i : ℕ) < (kF D W).length then 0 else (numPoints D : ℚ) := by
  simp only [vecOf, pRhs]
  by_cases h : (i : ℕ) < (kF D W).length
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    rw [List.getD_append _ _ _ _ (by simpa using h), List.getD_eq_getElem _ _ (by simpa using h),
      List.getElem_map]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    have hi : (i : ℕ) = (kF D W).length := by omega
    rw [List.getD_append_right _ _ _ _ (by simp [hi]), List.length_map, hi, Nat.sub_self]
    rfl

theorem solves_pSys_iff (b : List (ℕ × ℚ)) (x : Fin (candList D).length → ℚ) :
    LinAlg.Solves ((kF D W).length + 1) (candList D).length (pSys D W b) (pRhs D W) x ↔
      (∀ k ∈ kF D W, pEq D b x k = 0) ∧ ∑ j, x j = numPoints D := by
  have hmap : (matOf ((kF D W).length + 1) (candList D).length (pSys D W b)).map
      (fun q : ℚ ↦ (Rat.cast q : ℚ)) =
        matOf ((kF D W).length + 1) (candList D).length (pSys D W b) := by
    ext
    simp
  rw [LinAlg.Solves, hmap, funext_iff]
  simp only [getD_matOf_pSys, vecOf_pRhs, Rat.cast_id]
  constructor
  · intro h
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
      have := h ⟨i, by omega⟩
      rwa [dite_eq_left_of_eq_true (eq_true hi), ite_eq_left_of_eq_true _ _ (eq_true hi)] at this
    · have := h ⟨(kF D W).length, by omega⟩
      rwa [dite_eq_right_of_eq_false (eq_false (lt_irrefl _)),
        ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl _))] at this
  · rintro ⟨h1, h2⟩ i
    by_cases h : (i : ℕ) < (kF D W).length
    · rw [dite_eq_left_of_eq_true (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
      exact h1 _ (List.getElem_mem _)
    · rw [dite_eq_right_of_eq_false (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h)]
      exact h2

/-! ### Solutions of the system -/

theorem pEq_eq_zero_of_not_mem {b : List (ℕ × ℚ)} (hb : ∀ e ∈ b.map Prod.fst, e ∈ wExps W)
    {k : ℕ} (hk : k ∉ kF D W) (x : Fin (candList D).length → ℚ) : pEq D b x k = 0 := by
  refine sum_eq_zero fun j _ ↦ ?_
  rw [pRow, List.getD_eq_getElem _ _ (by simp), List.getElem_map]
  split_ifs with hjk
  · have hnot : k - (candList D)[(j : ℕ)] ∉ (hSparse D).map Prod.fst ++ wExps W := by
      intro h
      refine hk ?_
      rw [kF, mem_dd, List.mem_flatMap]
      exact ⟨k - (candList D)[(j : ℕ)], h, List.mem_map.2 ⟨(candList D)[(j : ℕ)],
        List.getElem_mem _, by omega⟩⟩
    rw [List.mem_append, not_or] at hnot
    rw [hCoef, sparseCoeff_eq_zero hnot.1, sparseCoeff_eq_zero fun h ↦ hnot.2 (hb _ h)]
    simp
  · rw [zero_mul]

theorem eval_one_polyOf (x : Fin (candList D).length → ℚ) :
    (polyOf D x).eval 1 = ∑ j, x j := by
  simp [polyOf, eval_finsetSum]

theorem coeff_polyOf (x : Fin (candList D).length → ℚ) (j : Fin (candList D).length) :
    (polyOf D x).coeff (candList D)[j] = x j := by
  rw [polyOf, finsetSum_coeff, sum_eq_single j]
  · rw [coeff_monomial_apply, ite_eq_left rfl]
  · intro j' _ hj'
    rw [coeff_monomial_apply, ite_eq_right]
    intro h
    exact hj' (Fin.ext ((List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).1 h))
  · simp

/-- A solution of the system for the sites solves `h 𝒟Q = a Q` and `Q(1) = n`. -/
theorem polyOf_of_solves {b : List (ℕ × ℚ)} (hb : ∀ e ∈ b.map Prod.fst, e ∈ wExps W)
    {x : Fin (candList D).length → ℚ}
    (hx : LinAlg.Solves ((kF D W).length + 1) (candList D).length (pSys D W b) (pRhs D W) x) :
    (hPoly D).map (Int.castRingHom ℚ) * dOp (polyOf D x) = aOf D b * polyOf D x ∧
      (polyOf D x).eval 1 = numPoints D := by
  rw [solves_pSys_iff] at hx
  refine ⟨?_, by rw [eval_one_polyOf, hx.2]⟩
  rw [← sub_eq_zero]
  ext k
  rw [coeff_pEq, coeff_zero]
  by_cases hk : k ∈ kF D W
  · exact hx.1 k hk
  · exact pEq_eq_zero_of_not_mem hb hk x

theorem polyOf_coeff_candList {P : ℤ[X]} (hP : IsRealizingM D P) :
    polyOf D (fun j ↦ (P.coeff (candList D)[j] : ℚ)) = P.map (Int.castRingHom ℚ) := by
  rw [polyOf]
  simp only [Fin.getElem_fin]
  rw [Fin.sum_univ_fun_getElem (candList D) fun c ↦ monomial c (P.coeff c : ℚ), sum_candList]
  ext n
  rw [finsetSum_coeff, coeff_map]
  simp only [coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · have : P.coeff n = 0 := by
      by_contra h
      exact hn (mem_candSet_of_coeff_ne_zeroM hP h)
    simp [this]

/-- The realization satisfies `h 𝒟P = a P` for `a = (𝒟h + b_P) / 2`. -/
theorem fEq_of_realizing {P : ℤ[X]} (hP : IsRealizingM D P) {b : List (ℕ × ℚ)}
    (hbP : sparsePoly b = (bPoly P).map (Int.castRingHom ℚ)) :
    (hPoly D).map (Int.castRingHom ℚ) * dOp (P.map (Int.castRingHom ℚ)) =
      aOf D b * P.map (Int.castRingHom ℚ) := by
  have h1 := congrArg (Polynomial.map (Int.castRingHom ℚ)) (bPoly_add_dOp_hPolyM hP)
  have h2 := congrArg (Polynomial.map (Int.castRingHom ℚ)) hP.2.2.2.2
  simp only [Polynomial.map_add, Polynomial.map_mul, dOp_map', Polynomial.map_ofNat] at h1 h2
  have h3 : (C (1 / 2 : ℚ) : ℚ[X]) * 2 = 1 := by
    rw [← C_ofNat, ← C_mul]
    norm_num
  rw [aOf, hbP, add_comm, h1, ← h2]
  linear_combination (-dOp (P.map (Int.castRingHom ℚ)) * P.reverse.map (Int.castRingHom ℚ) *
    P.map (Int.castRingHom ℚ)) * h3

theorem zip_map_self {α β : Type*} (l : List α) (f : α → β) :
    l.zip (l.map f) = l.map fun a ↦ (a, f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem toNat_coeff_le {P : ℤ[X]} (hP : IsRealizingM D P) (c : ℕ) :
    (P.coeff c).toNat ≤ numPoints D := by
  have := coeff_le_eval_one hP.1 c
  rw [hP.2.2.2.1] at this
  omega

/-- **Recovery of the multiplicities**: if the sparse polynomial `b` is `b_P` and its exponents are
among those of `W`, the system for the sites has the multiplicities of `P` as its only solution,
and `decodeRoot` returns the site list of `P`. -/
theorem decodeRoot_eq {P : ℤ[X]} (hP : IsRealizingM D P) {r : ℕ}
    (hbr : ∀ e ∈ (bOf D W r).map Prod.fst, e ∈ wExps W)
    (hbP : sparsePoly (bOf D W r) = (bPoly P).map (Int.castRingHom ℚ)) :
    decodeRoot D W r = some (sitesOf D P) := by
  set x₁ : Fin (candList D).length → ℚ := fun j ↦ (P.coeff (candList D)[j] : ℚ)
  have hx₁ : LinAlg.Solves ((kF D W).length + 1) (candList D).length (pSys D W (bOf D W r))
      (pRhs D W) x₁ := by
    rw [solves_pSys_iff]
    have hpoly := polyOf_coeff_candList hP
    have heq : (hPoly D).map (Int.castRingHom ℚ) * dOp (polyOf D x₁) -
        aOf D (bOf D W r) * polyOf D x₁ = 0 := by
      rw [hpoly, fEq_of_realizing hP hbP, sub_self]
    refine ⟨fun k _ ↦ ?_, ?_⟩
    · rw [← coeff_pEq, heq, coeff_zero]
    · rw [← eval_one_polyOf, hpoly, eval_map, eval₂_at_one, hP.2.2.2.1]
      simp
  cases hch : LinAlg.chart ((kF D W).length + 1) (candList D).length (pSys D W (bOf D W r))
      (pRhs D W) with
  | none => exact absurd hx₁ (LinAlg.chart_none hch ℚ _)
  | some c =>
    obtain ⟨x₀, dirs, free⟩ := c
    obtain ⟨hlen, -, -, -, -, -, -, hsol⟩ := LinAlg.chart_some hch
    have hx₀ := (hsol ℚ (fun i ↦ ((vecOf (candList D).length x₀ i : ℚ) : ℚ))).2
      ⟨fun _ ↦ 0, by simp⟩
    obtain ⟨hQ1, hQ2⟩ := polyOf_of_solves hbr hx₀
    set Q := polyOf D fun i ↦ vecOf (candList D).length x₀ i
    set P' := P.map (Int.castRingHom ℚ)
    have hP1 : (hPoly D).map (Int.castRingHom ℚ) * dOp P' = aOf D (bOf D W r) * P' :=
      fEq_of_realizing hP hbP
    have hh : (hPoly D).map (Int.castRingHom ℚ) ≠ 0 := by
      intro h0
      have := congrArg (fun p ↦ p.coeff 0) h0
      simp only [coeff_map, coeff_zero, eq_intCast, Int.cast_eq_zero] at this
      have h3 := cL_pos hP
      rw [cL] at h3
      omega
    have hW : dOp P' * Q = P' * dOp Q := by
      refine mul_left_cancel₀ hh ?_
      linear_combination Q * hP1 - P' * hQ1
    have hP0 : P'.coeff 0 ≠ 0 := by
      simp only [P', coeff_map, eq_intCast, ne_eq, Int.cast_eq_zero]
      exact hP.2.1.ne'
    have hQP := eq_C_mul_of_dOp hP0 hW
    have hc : Q.coeff 0 / P'.coeff 0 = 1 := by
      have := congrArg (fun p ↦ p.eval 1) hQP
      simp only [eval_mul, eval_C] at this
      rw [hQ2, show P'.eval 1 = (numPoints D : ℚ) by
        simp [P', eval_map, eval₂_at_one, hP.2.2.2.1]] at this
      have hn : (numPoints D : ℚ) ≠ 0 := by rw [numPoints]; positivity
      field_simp at this
      rw [← this, div_self hP0]
    rw [hc, C_1, one_mul] at hQP
    have hlist : x₀ = (candList D).map fun c ↦ (P.coeff c : ℚ) := by
      refine List.ext_getElem (by rw [hlen, List.length_map]) fun j h₁ h₂ ↦ ?_
      have := coeff_polyOf (fun i ↦ vecOf (candList D).length x₀ i) ⟨j, by rwa [hlen] at h₁⟩
      have hQP' : polyOf D (fun i ↦ vecOf (candList D).length x₀ i) = P' := hQP
      rw [hQP'] at this
      simp only [vecOf, P', coeff_map, eq_intCast, Fin.getElem_fin] at this
      rw [List.getElem_map, this, List.getD_eq_getElem _ _ h₁]
    rw [decodeRoot, hch, Option.map_some, hlist, sitesFrom, zip_map_self, List.flatMap_map,
      sitesOf]
    congr 1
    refine List.flatMap_congr fun c _ ↦ ?_
    rw [Int.floor_intCast, min_eq_left (toNat_coeff_le hP c)]

end Turnpike.Decode.Impl
