module

public import Turnpike.Restrict.Round

/-!
# The lattice step preserves the invariant and shrinks the basis

After a successful dual search, the new basis `lllBasis m T₀ D Y` (the retained prefix of the
LLL-reduced basis in the metric `I + Y / δ`) satisfies the invariant, passes the guard, and is
strictly shorter (`lll_step`):

* every required `v = D z` has `zᵀ (Dᵀ (I + Y/δ) D) z = ‖v‖² + vᵀ Y v / δ ≤ T₀ + 1`, because
  `‖v‖² = tr (v vᵀ) = T₀` and `vᵀ Y v = ⟨Y, G₀⟩ ≤ δ` (`Y` is orthogonal to the directions of
  `𝒜_U`); so its coordinates in the reduced basis vanish beyond the retained prefix
  (`lll_retention`);
* the retained vectors are columns of `D T`, hence independent, and have squared length at most
  `S` (`lll_diag_le`), so their entries are at most `S`;
* if all vectors were retained, `properness` would give `1 ≤ d² d! S^{d+1} δ`, which the choice
  of `δ` excludes (`properness_lt_one`).
-/

@[expose] public section

open Background

namespace Turnpike.Restrict

open Matrix

variable {m T₀ : ℕ} {eqs : MatSys}

/-! ### Values -/

/-- The basis as an integer matrix. -/
def bmatZ (m : ℕ) (D : ZMat) : Matrix (Fin m) (Fin D.length) ℤ :=
  Matrix.of fun i k ↦ intVecOf m D[k] i

theorem bmat_eq_map (m : ℕ) (D : ZMat) : bmat m D = (bmatZ m D).map (Int.cast : ℤ → ℚ) := by
  funext i k; rfl

theorem matOf_metricGram (m : ℕ) (δ : ℚ) (D : ZMat) (Y : QMat) :
    matOf D.length D.length (metricGram m δ D Y) =
      (bmat m D)ᵀ * bmat m D + δ⁻¹ • ((bmat m D)ᵀ * matOf m m Y * bmat m D) := by
  rw [metricGram, matOf_tab]
  funext k l
  rw [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sumR_eq, sumR_eq]
  have e1 : ∑ i : Fin m, bq D k i * bq D l i = ((bmat m D)ᵀ * bmat m D) k l := by
    simp only [Matrix.mul_apply, transpose_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [bq_eq D k i, bq_eq D l i]
  have e2 : ∑ i : Fin m, sumR m (fun j ↦ bq D k i * ent Y i j * bq D l j) =
      ((bmat m D)ᵀ * matOf m m Y * bmat m D) k l := by
    simp only [sumR_eq, Matrix.mul_apply, transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [bq_eq D k i, bq_eq D l j]; rfl
  rw [e1, e2, div_eq_inv_mul]

theorem keep_mono {d : ℕ} {g : QVec} {R : ℚ} {i j : ℕ} (hij : i ≤ j) (h : keep d g R j = true) :
    keep d g R i = true := by
  simp only [keep, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨j', hj', hjj', hg⟩ := h
  exact ⟨j', hj', hij.trans hjj', hg⟩

theorem filter_range_eq {p : ℕ → Bool} (hp : ∀ i j, i ≤ j → p j = true → p i = true) :
    ∀ d, (List.range d).filter p = List.range ((List.range d).filter p).length
  | 0 => rfl
  | d + 1 => by
    rw [List.range_succ, List.filter_append]
    by_cases h : p d = true
    · have hall : (List.range d).filter p = List.range d :=
        List.filter_eq_self.2 fun i hi ↦ hp i d (List.mem_range.1 hi).le h
      simp [hall, h, List.range_succ]
    · have h' : p d = false := by simpa using h
      simp only [List.filter_cons, h', List.filter_nil, Bool.false_eq_true, ↓reduceIte,
        List.append_nil]
      exact filter_range_eq hp d

theorem lt_kstar_iff {d : ℕ} {g : QVec} {R : ℚ} {j : ℕ} :
    j < kstar d g R ↔ j < d ∧ keep d g R j = true := by
  rw [← List.mem_range, kstar, ← filter_range_eq (fun i j hij h ↦ keep_mono hij h) d,
    List.mem_filter, List.mem_range]

theorem kstar_le (d : ℕ) (g : QVec) (R : ℚ) : kstar d g R ≤ d := by
  rw [kstar]
  exact (List.length_filter_le _ _).trans (by simp)

theorem keep_iff {d : ℕ} {g : QVec} {R : ℚ} (j : Fin d) :
    keep d g R j = true ↔ ∃ j' : Fin d, j ≤ j' ∧ vecOf d g j' ≤ R := by
  simp only [keep, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range]
  constructor
  · rintro ⟨j', hj', hjj', hg⟩
    exact ⟨⟨j', hj'⟩, hjj', hg⟩
  · rintro ⟨j', hjj', hg⟩
    exact ⟨j', j'.isLt, hjj', hg⟩

theorem intVecOf_newVec {D T : ZMat} {j : ℕ} (hj : j < D.length) :
    intVecOf m (newVec m D T j) =
      fun i ↦ (bmatZ m D * intMatOf D.length D.length T) i ⟨j, hj⟩ := by
  funext i
  rw [intVecOf, newVec, getD_vecZ _ i.isLt, sumZ_eq, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm]
  simp [entZ, bmatZ, intMatOf, intVecOf]

/-! ### The dual point -/

/-- The properties of the matrix `Y` found by the dual search. -/
theorem dual_point_props {D : ZMat} (hinv : Inv m T₀ eqs D) {x₀ : QVec} {dirs : List QVec}
    {y₀ : QVec} {ydirs : List QVec} {yfree : List ℕ}
    (hdch : solveSys m (dualSys m (proj m D) dirs) = some (y₀, ydirs, yfree)) {c : QVec}
    (hc : dualPoint m T₀ D.length x₀ (y₀, ydirs, yfree) = some c) :
    let Y := matOf m m (ptM m y₀ ydirs c)
    Yᵀ = Y ∧ projMat (bmat m D) * Y = Y ∧ Y.trace = 1 ∧ (∀ x, 0 ≤ x ⬝ᵥ (Y *ᵥ x)) ∧
      (∀ v ∈ dirs, frob (dirM m v) Y = 0) ∧ frob Y (dirM m x₀) ≤ delta m T₀ := by
  intro Y
  obtain ⟨-, hO⟩ := Ellipsoid.ellipsoid_some hc
  have hYdef : Y = chartMat (K := ℚ) m y₀ ydirs fun l ↦ atv c l := matOf_ptM _ _ _ _
  have hsys := (dualSys_iff (K := ℚ) (proj m D) dirs _).1
    (solveSys_chartMat hdch fun l ↦ atv c l)
  rw [unflat_flatOf, map_cast_id, matOf_proj hinv.indep, ← hYdef] at hsys
  obtain ⟨⟨hYs, hYP⟩, hYtr, hYo⟩ := hsys
  simp only [dualOracle] at hO
  cases hu : LinAlg.psdTest m (ptM m y₀ ydirs c) with
  | some u =>
    rw [hu] at hO
    simp only [Option.elim, cutOr] at hO
    split_ifs at hO
  | none =>
    rw [hu] at hO
    simp only [Option.elim] at hO
    split_ifs at hO with hval
    · have hpsd := LinAlg.psdTest_none (by exact hYs) hu
      rw [posSemidef_iff_dotProduct_mulVec] at hpsd
      refine ⟨hYs, hYP, hYtr, fun x ↦ by simpa using hpsd.2 x, fun v hv ↦ ?_, ?_⟩
      · have := hYo v hv
        rwa [rowVal_eq_frob, unflat_flatOf] at this
      · have := cast_sumR_pt (K := ℚ) m y₀ ydirs x₀ c
        simp only [Rat.cast_id] at this
        rw [hYdef, ← this]
        exact hval
    · simp [cutOr] at hO
      split_ifs at hO

/-! ### The step -/

theorem dot_self_pos {n : ℕ} {x : Fin n → ℚ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  have := Finset.single_le_sum (f := fun k ↦ x k * x k) (fun k _ ↦ mul_self_nonneg _)
    (Finset.mem_univ i)
  have : 0 < x i * x i := mul_self_pos.2 hi
  simp only [dotProduct]
  linarith

/-- **The lattice step.** -/
theorem lll_step {D : ZMat} (hinv : Inv m T₀ eqs D) {x₀ : QVec} {dirs : List QVec}
    {free : List ℕ} (hch : solveSys m (primalSys m T₀ eqs (proj m D)) = some (x₀, dirs, free))
    {y₀ : QVec} {ydirs : List QVec} {yfree : List ℕ}
    (hdch : solveSys m (dualSys m (proj m D) dirs) = some (y₀, ydirs, yfree)) {c : QVec}
    (hc : dualPoint m T₀ D.length x₀ (y₀, ydirs, yfree) = some c) :
    Inv m T₀ eqs (lllBasis m T₀ D (ptM m y₀ ydirs c)) ∧
      okBasis m T₀ (lllBasis m T₀ D (ptM m y₀ ydirs c)) = true ∧
      (lllBasis m T₀ D (ptM m y₀ ydirs c)).length < D.length := by
  classical
  obtain ⟨hYs, hYP, hYtr, hYpsd, hYo, hYG⟩ := dual_point_props hinv hdch hc
  set Y := matOf m m (ptM m y₀ ydirs c) with hYdef
  set d := D.length with hd_def
  set B := bmat m D with hB
  set G := metricGram m (delta m T₀) D (ptM m y₀ ydirs c) with hG
  have hδ : 0 < delta m T₀ := delta_pos
  have hGm : matOf d d G = Bᵀ * B + (delta m T₀)⁻¹ • (Bᵀ * Y * B) := matOf_metricGram _ _ _ _
  have hBinj := bmat_injective hinv.indep
  -- the metric is positive definite
  have hquadG : ∀ x, x ⬝ᵥ (matOf d d G *ᵥ x) =
      (B *ᵥ x) ⬝ᵥ (B *ᵥ x) + (delta m T₀)⁻¹ * ((B *ᵥ x) ⬝ᵥ (Y *ᵥ (B *ᵥ x))) := by
    intro x
    have e1 : x ⬝ᵥ ((Bᵀ * B) *ᵥ x) = (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
      have := quad_mulVec_rect B 1 x
      rw [one_mulVec, Matrix.mul_one] at this
      exact this.symm
    rw [hGm, quad_add, quad_smul, e1, ← quad_mulVec_rect]
  have hGpd : (matOf d d G).PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [isHermitian_iff_isSymm, hGm]
      change (Bᵀ * B + (delta m T₀)⁻¹ • (Bᵀ * Y * B))ᵀ = _
      rw [transpose_add, transpose_smul, transpose_mul, transpose_transpose, transpose_mul,
        transpose_mul, transpose_transpose, hYs, Matrix.mul_assoc]
    · simp only [star_trivial]
      rw [hquadG]
      have h1 : B *ᵥ x ≠ 0 := fun h ↦ hx (hBinj x h)
      have h2 := dot_self_pos h1
      have h3 : 0 ≤ (delta m T₀)⁻¹ * ((B *ᵥ x) ⬝ᵥ (Y *ᵥ (B *ᵥ x))) :=
        mul_nonneg (inv_nonneg.2 hδ.le) (hYpsd _)
      linarith
  set r := LLL.lll d G with hr
  set Tm := intMatOf d d r.1 with hTm
  set Tq := Tm.map (Int.cast : ℤ → ℚ) with hTq
  obtain ⟨hdet, -, -, -, -⟩ := LLL.lll_spec hGpd
  set R : ℚ := (T₀ : ℚ) + 1 with hR
  have hR0 : 0 ≤ R := by positivity
  set k := kstar d r.2 R with hk_def
  have hk : k ≤ d := kstar_le _ _ _
  set D' := lllBasis m T₀ D (ptM m y₀ ydirs c) with hD'
  have hD'eq : D' = (List.range k).map (newVec m D r.1) := rfl
  have hlen : D'.length = k := by rw [hD'eq, List.length_map, List.length_range]
  set Wz := bmatZ m D * Tm with hWz
  set W := B * Tq with hW
  have hWmap : W = Wz.map (Int.cast : ℤ → ℚ) := by
    rw [hW, hWz, hB, bmat_eq_map, hTq,
      show (bmatZ m D * Tm).map (Int.cast : ℤ → ℚ) = (bmatZ m D * Tm).map (Int.castRingHom ℚ)
        from rfl, Matrix.map_mul]
    rfl
  have hTqu : IsUnit Tq.det := by
    rw [show Tq.det = ((Tm.det : ℤ) : ℚ) from (Int.cast_det Tm).symm]
    rcases hdet with h | h <;> rw [h] <;> simp
  have hWinj : ∀ x, W *ᵥ x = 0 → x = 0 := by
    intro x hx
    have h1 : Tq *ᵥ x = 0 := hBinj _ (by rw [mulVec_mulVec]; exact hx)
    have := congrArg (Tq⁻¹ *ᵥ ·) h1
    simpa [mulVec_mulVec, nonsing_inv_mul _ hTqu] using this
  have hcols : ∀ (j : ℕ) (hj : j < D'.length), cols m D' ⟨j, hj⟩ =
      fun i ↦ W i ⟨j, by omega⟩ := by
    intro j hj
    funext i
    have hj' : j < d := by omega
    have : D'[j] = newVec m D r.1 j := by simp [hD'eq]
    simp only [cols, Fin.getElem_fin, this, intVecOf_newVec hj', hWmap, Matrix.map_apply]
    rfl
  -- `H_jj` controls the reduced basis vector `j`
  have hHjj : ∀ j : Fin d, ∀ i : Fin m, W i j * W i j ≤ (Tqᵀ * matOf d d G * Tq) j j := by
    intro j i
    have e1 : (Tqᵀ * matOf d d G * Tq) j j =
        (Tq *ᵥ Pi.single j 1) ⬝ᵥ (matOf d d G *ᵥ (Tq *ᵥ Pi.single j 1)) := by
      rw [quad_mulVec, single_quad_single, one_mul, mul_one]
    have e2 : B *ᵥ (Tq *ᵥ Pi.single j 1) = fun i ↦ W i j := by
      rw [mulVec_mulVec, ← hW]
      funext i
      rw [mulVec, dotProduct, Finset.sum_eq_single j
        (fun k _ hk ↦ by rw [Pi.single_eq_of_ne hk, mul_zero]) (by simp), Pi.single_eq_same,
        mul_one]
    rw [e1, hquadG, e2]
    have h3 : 0 ≤ (delta m T₀)⁻¹ * ((fun i ↦ W i j) ⬝ᵥ (Y *ᵥ fun i ↦ W i j)) :=
      mul_nonneg (inv_nonneg.2 hδ.le) (hYpsd _)
    have h4 := mul_self_le_dot_self (fun i ↦ W i j) i
    linarith
  have hHS : ∀ j : Fin d, keep d r.2 R j = true → (Tqᵀ * matOf d d G * Tq) j j ≤ bigS m T₀ := by
    intro j hj
    obtain ⟨j', hjj', hg⟩ := (keep_iff j).1 hj
    exact (lll_diag_le hGpd hR0 j j' hjj' hg).trans (retained_le_bigS hinv.len)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · -- length
    rw [hlen]; exact hk.trans hinv.len
  · -- independence
    have hWli : LinearIndependent ℚ fun j : Fin d ↦ fun i ↦ W i j := by
      refine Fintype.linearIndependent_iff.2 fun g hg ↦ ?_
      have : W *ᵥ g = 0 := by
        rw [← hg]; funext i; simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
      intro j
      exact congrFun (hWinj g this) j
    have hfun : cols m D' = (fun j : Fin d ↦ fun i ↦ W i j) ∘
        fun r' : Fin D'.length ↦ ⟨r', by have := r'.isLt; omega⟩ := by
      funext r'
      exact hcols r' r'.isLt
    rw [hfun]
    exact hWli.comp _ fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)
  · -- cover
    intro v hv
    obtain ⟨z, hz⟩ := hinv.cover v hv
    have hzR : (fun i ↦ (z i : ℚ)) ⬝ᵥ (matOf d d G *ᵥ fun i ↦ (z i : ℚ)) ≤ R := by
      rw [hquadG, ← hz]
      have h1 : (fun i ↦ (v i : ℚ)) ⬝ᵥ (fun i ↦ (v i : ℚ)) = T₀ := by
        have hv' : InAff m T₀ eqs _ := hv
        rw [← trace_vecMulVec]; exact hv'.2.1
      have h2 : (fun i ↦ (v i : ℚ)) ⬝ᵥ (Y *ᵥ fun i ↦ (v i : ℚ)) ≤ delta m T₀ := by
        rw [← frob_vecMulVec]
        obtain ⟨t, ht⟩ := (solveSys_some_mat hch _).1 (req_solves hinv hv)
        rw [ht, chartMat, frob_add, frob_sum]
        have : ∀ l : Fin dirs.length, frob Y (t l • dirM m dirs[l]) = 0 := fun l ↦ by
          rw [frob_smul, frob_comm,
            show frob (dirM m dirs[l]) Y = 0 from hYo _ (List.getElem_mem l.isLt), mul_zero]
        simp only [this, Finset.sum_const_zero, add_zero]
        exact hYG
      have h3 : (delta m T₀)⁻¹ * ((fun i ↦ (v i : ℚ)) ⬝ᵥ (Y *ᵥ fun i ↦ (v i : ℚ))) ≤ 1 := by
        rw [inv_mul_le_iff₀ hδ, mul_one]; exact h2
      rw [h1]
      linarith
    obtain ⟨z', hz', hkeep⟩ := lll_retention hGpd z hzR
    have hzero : ∀ j : Fin d, k ≤ j → z' j = 0 := by
      intro j hj
      by_contra hne
      obtain ⟨j', hjj', hg⟩ := hkeep j hne
      have : (j : ℕ) < k := lt_kstar_iff.2 ⟨j.isLt, (keep_iff j).2 ⟨j', hjj', hg⟩⟩
      omega
    refine ⟨fun r' ↦ z' ⟨r', by have := r'.isLt; omega⟩, ?_⟩
    have hvW : (fun i ↦ (v i : ℚ)) = W *ᵥ fun j ↦ (z' j : ℚ) := by
      rw [hz, hW, ← mulVec_mulVec, hTq, cast_mulVec, hz']
    rw [hvW, bmat_mulVec]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    set F : ℕ → ℚ := fun j ↦ if h : j < d then (z' ⟨j, h⟩ : ℚ) * W i ⟨j, h⟩ else 0 with hF
    have hL : (W *ᵥ fun j ↦ (z' j : ℚ)) i = ∑ j ∈ Finset.range d, F j := by
      rw [← Fin.sum_univ_eq_sum_range F d]
      simp only [mulVec, dotProduct, hF, Fin.is_lt, ↓reduceDIte, Fin.eta]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hRs : ∑ r' : Fin D'.length, (z' ⟨r', by have := r'.isLt; omega⟩ : ℚ) *
        cols m D' r' i = ∑ j ∈ Finset.range k, F j := by
      rw [← hlen, ← Fin.sum_univ_eq_sum_range F D'.length]
      refine Finset.sum_congr rfl fun r' _ ↦ ?_
      have hr' : (r' : ℕ) < d := by have := r'.isLt; omega
      rw [hcols r' r'.isLt]
      simp only [hF, hr', ↓reduceDIte]
    rw [hL, hRs]
    symm
    refine Finset.sum_subset (fun x hx ↦ Finset.mem_range.2
      (lt_of_lt_of_le (Finset.mem_range.1 hx) hk)) fun j hjd hjk ↦ ?_
    have hjd' : j < d := Finset.mem_range.1 hjd
    have hjk' : k ≤ j := by simpa using hjk
    simp only [hF, hjd', ↓reduceDIte, hzero ⟨j, hjd'⟩ hjk', Int.cast_zero, zero_mul]
  · -- the guard passes
    simp only [okBasis, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨by rw [hlen]; exact hk.trans hinv.len, fun w hw ↦ ⟨?_, fun e he ↦ ?_⟩⟩
    · rw [hD'eq] at hw
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hw
      simp [newVec]
    · rw [hD'eq] at hw
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hw
      have hjk : j < k := List.mem_range.1 hj
      have hjd : j < d := lt_of_lt_of_le hjk hk
      obtain ⟨i, hi, he'⟩ := List.getElem_of_mem he
      have hi' : i < m := by simpa [newVec] using hi
      have heq : e = Wz ⟨i, hi'⟩ ⟨j, hjd⟩ := by
        have := congrFun (intVecOf_newVec (m := m) (T := r.1) hjd) ⟨i, hi'⟩
        simp only [intVecOf, List.getD_eq_getElem _ _ hi] at this
        exact he'.symm.trans this
      have hsq : (e : ℚ) * e ≤ bigS m T₀ := by
        have h1 := hHjj ⟨j, hjd⟩ ⟨i, hi'⟩
        have h2 := hHS ⟨j, hjd⟩ (lt_kstar_iff.1 hjk).2
        rw [hWmap, Matrix.map_apply, ← heq] at h1
        linarith
      have hS1 := one_le_bigS (m := m) (T₀ := T₀)
      rcases eq_or_ne e 0 with h0 | h0
      · rw [h0, Int.cast_zero, abs_zero]; linarith
      · have : (1 : ℚ) ≤ |(e : ℚ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
        have : |(e : ℚ)| ≤ (e : ℚ) * e := by
          rw [← abs_mul_abs_self]; nlinarith [abs_nonneg (e : ℚ)]
        linarith
  · -- the basis shrinks
    rw [hlen]
    rcases lt_or_eq_of_le hk with h | h
    · exact h
    · exfalso
      have hall : ∀ j : Fin d, keep d r.2 R j = true := fun j ↦
        (lt_kstar_iff.1 (show (j : ℕ) < k by omega)).2
      have hH : ∀ j : Fin d, (Tqᵀ * (Bᵀ * B + (delta m T₀)⁻¹ • (Bᵀ * Y * B)) * Tq) j j ≤
          bigS m T₀ := fun j ↦ by rw [← hGm]; exact hHS j (hall j)
      have hP := properness (bmatZ m D) Tm hdet (by rw [← bmat_eq_map]; exact hBinj) hYs hYpsd
        (by rw [← bmat_eq_map]; exact hYP) hYtr one_le_bigS hδ (by rw [← bmat_eq_map]; exact hH)
      exact absurd hP (not_le.2 (properness_lt_one hinv.len))

end Turnpike.Restrict
