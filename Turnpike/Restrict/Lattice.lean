module

public import Turnpike.Restrict.Proj
public import Turnpike.LLL.API
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

/-!
# The lattice step

The facts about the LLL step of Proposition 5.1, from the properties of the reduced basis in
`LLL.lll_spec`.

* **Retention** (`lll_retention`): an integer vector `y` of squared length at most `R` in the
  metric `G` has integer coordinates `z` in the reduced basis (`T z = y`), and each `j` with
  `z_j ≠ 0` lies below some `j'` with `g_{j'} ≤ R`: look at the last nonzero coordinate.
* **Short retained vectors** (`lll_diag_le`): if `g_{j'} ≤ R` and `j ≤ j'`, the reduced basis
  vector `j` has squared length at most `(d + 1) 2^d R` (from `g_i ≤ 2 g_{i+1}` and size
  reduction).
* **Properness** (`properness`): if every reduced basis vector `w_j = D T e_j` has
  `‖w_j‖² + w_jᵀ Y w_j / δ ≤ S`, where `Y ⪰ 0` has trace one and is supported on the span of `D`,
  then `1 ≤ d² d! S^{d + 1} δ`. Indeed `1 = tr Y = tr ((WᵀW)⁻¹ WᵀYW)`, so
  `det (WᵀW) = tr (adj (WᵀW) WᵀYW)`; the left side is a positive integer and the right side is at
  most `d! S^d · d · tr (WᵀYW) ≤ d² d! S^{d + 1} δ` (Hadamard-type bound `Matrix.det_le` on the
  cofactors).
-/

public section

open Background

namespace Turnpike.Restrict

open Matrix

/-- `(W x)ᵀ Y (W x) = xᵀ (Wᵀ Y W) x` for a rectangular `W`. -/
theorem quad_mulVec_rect {K : Type*} [Field K] {m d : ℕ} (W : Matrix (Fin m) (Fin d) K)
    (Y : Matrix (Fin m) (Fin m) K) (x : Fin d → K) :
    (W *ᵥ x) ⬝ᵥ (Y *ᵥ (W *ᵥ x)) = x ⬝ᵥ ((Wᵀ * Y * W) *ᵥ x) := by
  have key : ∀ w, (W *ᵥ x) ⬝ᵥ w = x ⬝ᵥ (Wᵀ *ᵥ w) := by
    intro w
    rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm, ← vecMul_transpose,
      transpose_transpose]
  rw [key, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-! ### Retention -/

/-- Integer coordinates in a unimodular basis. -/
theorem exists_int_coords {d : ℕ} {T : Matrix (Fin d) (Fin d) ℤ} (hT : T.det = 1 ∨ T.det = -1)
    (y : Fin d → ℤ) : ∃ z : Fin d → ℤ, T *ᵥ z = y := by
  refine ⟨T.det • (T.adjugate *ᵥ y), ?_⟩
  rw [mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, smul_smul]
  rcases hT with h | h <;> rw [h] <;> simp

theorem cast_mulVec {d : ℕ} (T : Matrix (Fin d) (Fin d) ℤ) (z : Fin d → ℤ) :
    (T.map (Int.cast : ℤ → ℚ)) *ᵥ (fun i ↦ (z i : ℚ)) = fun i ↦ ((T *ᵥ z) i : ℚ) := by
  funext i; simp [mulVec, dotProduct]

/-- `g_i ≤ 2^k g_{i + k}`. -/
theorem le_pow_mul_of_chain {d : ℕ} {g : Fin d → ℚ}
    (hg : ∀ i j : Fin d, (j : ℕ) = i + 1 → g i ≤ 2 * g j) :
    ∀ (k : ℕ) (i j : Fin d), (j : ℕ) = i + k → g i ≤ 2 ^ k * g j
  | 0, i, j, h => by
    have : j = i := Fin.ext (by simpa using h)
    subst this; simp
  | k + 1, i, j, h => by
    have hlt : (i : ℕ) + 1 < d := by omega
    have h1 := hg i ⟨i + 1, hlt⟩ rfl
    have h2 := le_pow_mul_of_chain hg k ⟨i + 1, hlt⟩ j (by simp only; omega)
    calc g i ≤ 2 * g ⟨i + 1, hlt⟩ := h1
      _ ≤ 2 * (2 ^ k * g j) := by linarith
      _ = 2 ^ (k + 1) * g j := by ring

/-- **Retention.** -/
theorem lll_retention {d : ℕ} {G : QMat} (hG : (matOf d d G).PosDef) {R : ℚ} (y : Fin d → ℤ)
    (hy : (fun i ↦ (y i : ℚ)) ⬝ᵥ (matOf d d G *ᵥ fun i ↦ (y i : ℚ)) ≤ R) :
    ∃ z : Fin d → ℤ, intMatOf d d (LLL.lll d G).1 *ᵥ z = y ∧
      ∀ j, z j ≠ 0 → ∃ j' : Fin d, j ≤ j' ∧ vecOf d (LLL.lll d G).2 j' ≤ R := by
  obtain ⟨hdet, hgpos, -, hlast, -⟩ := LLL.lll_spec hG
  set T := intMatOf d d (LLL.lll d G).1
  obtain ⟨z, hz⟩ := exists_int_coords hdet y
  refine ⟨z, hz, fun j hj ↦ ?_⟩
  set s := Finset.univ.filter fun i : Fin d ↦ z i ≠ 0
  have hs : s.Nonempty := ⟨j, by simp [s, hj]⟩
  obtain ⟨j', hj's, hmax⟩ := Finset.exists_max_image s id hs
  have hzj' : z j' ≠ 0 := by simpa [s] using hj's
  refine ⟨j', hmax j (by simp [s, hj]), ?_⟩
  have hzero : ∀ i, j' < i → ((z i : ℤ) : ℚ) = 0 := by
    intro i hi
    by_contra hne
    have : z i ≠ 0 := fun h ↦ hne (by rw [h, Int.cast_zero])
    exact absurd (hmax i (by simp [s, this])) (not_le.2 hi)
  have hq := hlast (fun i ↦ (z i : ℚ)) j' hzero
  have hval : (fun i ↦ (z i : ℚ)) ⬝ᵥ
      (((T.map (Int.cast : ℤ → ℚ))ᵀ * matOf d d G * T.map (Int.cast : ℤ → ℚ)) *ᵥ
        fun i ↦ (z i : ℚ)) = (fun i ↦ (y i : ℚ)) ⬝ᵥ (matOf d d G *ᵥ fun i ↦ (y i : ℚ)) := by
    rw [← quad_mulVec, cast_mulVec, hz]
  rw [hval] at hq
  have hz1 : (1 : ℚ) ≤ (z j' : ℚ) ^ 2 := by
    have : (1 : ℤ) ≤ z j' ^ 2 := by
      rcases lt_or_gt_of_ne hzj' with h | h <;> nlinarith
    exact_mod_cast this
  have hgp := hgpos j'
  nlinarith

/-! ### Short retained vectors -/

/-- A retained reduced basis vector has squared length at most `(d + 1) 2^d R`. -/
theorem lll_diag_le {d : ℕ} {G : QMat} (hG : (matOf d d G).PosDef) {R : ℚ} (hR : 0 ≤ R)
    (j j' : Fin d) (hjj' : j ≤ j') (hg : vecOf d (LLL.lll d G).2 j' ≤ R) :
    (((intMatOf d d (LLL.lll d G).1).map (Int.cast : ℤ → ℚ))ᵀ * matOf d d G *
      (intMatOf d d (LLL.lll d G).1).map (Int.cast : ℤ → ℚ)) j j ≤ (d + 1) * 2 ^ d * R := by
  obtain ⟨-, hgpos, hchain, -, hsize⟩ := LLL.lll_spec hG
  set g := vecOf d (LLL.lll d G).2
  have hbound : ∀ i : Fin d, i ≤ j' → g i ≤ 2 ^ d * R := by
    intro i hi
    have := le_pow_mul_of_chain hchain ((j' : ℕ) - i) i j' (by omega)
    have h2 : (2 : ℚ) ^ ((j' : ℕ) - i) ≤ 2 ^ d :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have := hgpos j'
    calc g i ≤ 2 ^ ((j' : ℕ) - i) * g j' := by assumption
      _ ≤ 2 ^ d * R := mul_le_mul h2 hg (hgpos j').le (by positivity)
  refine (hsize j).trans ?_
  have hsum : ∑ i ∈ Finset.univ.filter (· < j), g i ≤ d * (2 ^ d * R) := by
    calc ∑ i ∈ Finset.univ.filter (· < j), g i ≤ ∑ _i ∈ Finset.univ.filter (· < j), 2 ^ d * R :=
          Finset.sum_le_sum fun i hi ↦ hbound i (by
            have := (Finset.mem_filter.1 hi).2; exact (le_of_lt this).trans hjj')
      _ ≤ ∑ _i : Fin d, 2 ^ d * R :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ by positivity
      _ = d * (2 ^ d * R) := by simp
  have := hbound j hjj'
  have h0 : 0 ≤ (2 : ℚ) ^ d * R := by positivity
  nlinarith

/-! ### Properness -/

/-- The cofactors of a matrix with entries at most `S ≥ 1` are at most `d! S^d`. -/
theorem abs_adjugate_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℚ} {S : ℚ} (hS : 1 ≤ S)
    (hA : ∀ i j, |A i j| ≤ S) (i j : Fin d) : |A.adjugate i j| ≤ d.factorial * S ^ d := by
  rw [adjugate_apply]
  have := Matrix.det_le (abv := AbsoluteValue.abs) (A := A.updateRow j (Pi.single i 1)) (x := S)
    (fun k l ↦ by
      rcases eq_or_ne k j with rfl | hk
      · rw [updateRow_self]
        rcases eq_or_ne l i with rfl | hl
        · simp; linarith
        · simp [Pi.single_eq_of_ne hl]; linarith
      · rw [updateRow_ne hk]; exact hA k l)
  simpa [nsmul_eq_mul] using this

/-- **Properness.** If all `d` reduced vectors `w_j` of the lattice of `D` satisfy
`‖w_j‖² + w_jᵀ Y w_j / δ ≤ S`, where `Y ⪰ 0` has trace one and is supported on the span of `D`,
then `1 ≤ d² d! S^{d + 1} δ`. -/
theorem properness {m d : ℕ} (Dz : Matrix (Fin m) (Fin d) ℤ) (T : Matrix (Fin d) (Fin d) ℤ)
    (hT : T.det = 1 ∨ T.det = -1)
    (hD : ∀ y : Fin d → ℚ, Dz.map (Int.cast : ℤ → ℚ) *ᵥ y = 0 → y = 0)
    {Y : Matrix (Fin m) (Fin m) ℚ} (hYs : Yᵀ = Y) (hYpsd : ∀ x, 0 ≤ x ⬝ᵥ (Y *ᵥ x))
    (hYP : projMat (Dz.map (Int.cast : ℤ → ℚ)) * Y = Y) (hYtr : Y.trace = 1)
    {S δ : ℚ} (hS : 1 ≤ S) (hδ : 0 < δ)
    (hH : ∀ j, ((T.map (Int.cast : ℤ → ℚ))ᵀ *
      ((Dz.map (Int.cast : ℤ → ℚ))ᵀ * Dz.map (Int.cast : ℤ → ℚ) +
        δ⁻¹ • ((Dz.map (Int.cast : ℤ → ℚ))ᵀ * Y * Dz.map (Int.cast : ℤ → ℚ))) *
      T.map (Int.cast : ℤ → ℚ)) j j ≤ S) :
    1 ≤ (d : ℚ) ^ 2 * d.factorial * S ^ (d + 1) * δ := by
  classical
  set Dq := Dz.map (Int.cast : ℤ → ℚ)
  set Tq := T.map (Int.cast : ℤ → ℚ)
  set W := Dq * Tq
  set A := Dqᵀ * Dq
  set Q := Dqᵀ * Y * Dq
  set A' := Wᵀ * W
  set Q' := Wᵀ * Y * W
  have hTq : IsUnit Tq.det := by
    rw [show Tq.det = ((T.det : ℤ) : ℚ) from (Int.cast_det T).symm]
    rcases hT with h | h <;> rw [h] <;> simp
  -- `W` is injective
  have hW : ∀ x, W *ᵥ x = 0 → x = 0 := by
    intro x hx
    have h1 : Tq *ᵥ x = 0 := hD _ (by rw [mulVec_mulVec]; exact hx)
    have := congrArg (Tq⁻¹ *ᵥ ·) h1
    simpa [mulVec_mulVec, nonsing_inv_mul _ hTq] using this
  have hD' : ∀ x, Dq *ᵥ x = 0 → x = 0 := hD
  -- quadratic forms
  have hA'q : ∀ x, x ⬝ᵥ (A' *ᵥ x) = (W *ᵥ x) ⬝ᵥ (W *ᵥ x) := by
    intro x
    have := quad_mulVec_rect W 1 x
    rw [one_mulVec, Matrix.mul_one] at this
    exact this.symm
  have hQ'q : ∀ x, 0 ≤ x ⬝ᵥ (Q' *ᵥ x) := by
    intro x; rw [← quad_mulVec_rect]; exact hYpsd _
  have hA'psd : ∀ x, 0 ≤ x ⬝ᵥ (A' *ᵥ x) := fun x ↦ by rw [hA'q]; exact dot_self_nonneg _
  have hA's : A'ᵀ = A' := by simp [A', transpose_mul]
  have hQ's : Q'ᵀ = Q' := by simp [Q', transpose_mul, hYs, Matrix.mul_assoc]
  have hA'eq : A' = Tqᵀ * A * Tq := by simp only [A', A, W, transpose_mul, Matrix.mul_assoc]
  have hQ'eq : Q' = Tqᵀ * Q * Tq := by simp only [Q', Q, W, transpose_mul, Matrix.mul_assoc]
  -- the diagonal bounds
  have hHeq : ∀ j, (Tqᵀ * (A + δ⁻¹ • Q) * Tq) j j = A' j j + δ⁻¹ * Q' j j := by
    intro j
    have : Tqᵀ * (A + δ⁻¹ • Q) * Tq = A' + δ⁻¹ • Q' := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← hA'eq, ← hQ'eq]
    rw [this, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hA'd : ∀ j, A' j j ≤ S := fun j ↦ by
    have := hH j; rw [hHeq] at this
    have := diag_nonneg_of_psd hQ'q j
    have : 0 ≤ δ⁻¹ * Q' j j := mul_nonneg (inv_nonneg.2 hδ.le) this
    linarith
  have hQ'd : ∀ j, Q' j j ≤ δ * S := fun j ↦ by
    have h := hH j; rw [hHeq] at h
    have h0 := diag_nonneg_of_psd hA'psd j
    have : δ⁻¹ * Q' j j ≤ S := by linarith
    rwa [inv_mul_le_iff₀ hδ] at this
  have hA'e : ∀ i j, |A' i j| ≤ S := fun i j ↦ by
    have := two_mul_abs_le_of_psd hA's hA'psd i j
    linarith [hA'd i, hA'd j]
  -- the trace identity `tr ((WᵀW)⁻¹ WᵀYW) = 1`
  have hA : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨y, hy, hAy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hy
    apply hD'
    have h1 : (Dq *ᵥ y) ⬝ᵥ (Dq *ᵥ y) = 0 := by
      have := quad_mulVec_rect Dq 1 y
      rw [one_mulVec, Matrix.mul_one] at this
      rw [this, hAy, dotProduct_zero]
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg
      ((Dq *ᵥ y) i))).1 h1 i (Finset.mem_univ i)
    simpa using this
  have htrQ : (A⁻¹ * Q).trace = 1 := by
    have h1 : (projMat Dq * Y).trace = (A⁻¹ * Q).trace := by
      rw [projMat, show Dq * (Dqᵀ * Dq)⁻¹ * Dqᵀ * Y = Dq * ((Dqᵀ * Dq)⁻¹ * Dqᵀ * Y) by
        simp only [Matrix.mul_assoc], trace_mul_comm]
      simp only [A, Q, Matrix.mul_assoc]
    rw [← h1, hYP, hYtr]
  have htrQ' : (A'⁻¹ * Q').trace = 1 := by
    have hTt : IsUnit Tqᵀ.det := isUnit_det_transpose _ hTq
    rw [hA'eq, hQ'eq, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    rw [show Tq⁻¹ * (A⁻¹ * Tqᵀ⁻¹) * (Tqᵀ * Q * Tq) = Tq⁻¹ * (A⁻¹ * Q * Tq) by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Tqᵀ⁻¹, nonsing_inv_mul _ hTt, Matrix.one_mul],
      trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hTq, Matrix.mul_one]
    exact htrQ
  -- `det A'` is a positive integer
  have hdetA' : 1 ≤ A'.det := by
    have hpd : A'.PosDef := by
      rw [posDef_iff_dotProduct_mulVec]
      refine ⟨hA's, fun x hx ↦ ?_⟩
      simp only [star_trivial]
      rw [hA'q]
      have hne : W *ᵥ x ≠ 0 := fun h ↦ hx (hW x h)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
      have := Finset.single_le_sum (f := fun k ↦ (W *ᵥ x) k * (W *ᵥ x) k)
        (fun k _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
      have : 0 < (W *ᵥ x) i * (W *ᵥ x) i := mul_self_pos.2 hi
      simp only [dotProduct]
      linarith
    have hpos := hpd.det_pos
    have hint : A'.det = (((Dz * T)ᵀ * (Dz * T)).det : ℚ) := by
      have hm : A' = ((Dz * T)ᵀ * (Dz * T)).map (Int.castRingHom ℚ) := by
        rw [Matrix.map_mul, transpose_map, Matrix.map_mul]; rfl
      rw [hm, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
    rw [hint] at hpos ⊢
    have : (0 : ℤ) < ((Dz * T)ᵀ * (Dz * T)).det := by exact_mod_cast hpos
    exact_mod_cast this
  -- `det A' = tr (adj A' Q')`
  have hkey : A'.det = (A'.adjugate * Q').trace := by
    have hne : A'.det ≠ 0 := by linarith
    rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_mul, trace_smul, smul_eq_mul] at htrQ'
    field_simp at htrQ'
    linarith
  -- bounding the trace
  have hadj := abs_adjugate_le hS hA'e
  have hQabs : ∀ i j, |Q' i j| ≤ (Q' i i + Q' j j) / 2 := fun i j ↦ by
    have := two_mul_abs_le_of_psd hQ's hQ'q i j; linarith
  have htrQ'le : Q'.trace ≤ d * (δ * S) := by
    calc Q'.trace = ∑ j, Q' j j := rfl
      _ ≤ ∑ _j : Fin d, δ * S := Finset.sum_le_sum fun j _ ↦ hQ'd j
      _ = d * (δ * S) := by simp
  have hsumQ : ∑ i, ∑ j, |Q' j i| ≤ d * Q'.trace := by
    calc ∑ i, ∑ j, |Q' j i| ≤ ∑ i : Fin d, ∑ j : Fin d, (Q' j j + Q' i i) / 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hQabs j i
      _ = d * Q'.trace := by
          simp only [add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, trace, diag, ← Finset.sum_div, ← Finset.mul_sum]
          ring
  have hbound : (A'.adjugate * Q').trace ≤ d.factorial * S ^ d * (d * Q'.trace) := by
    calc (A'.adjugate * Q').trace = ∑ i, ∑ j, A'.adjugate i j * Q' j i := by
          simp [trace, Matrix.mul_apply]
      _ ≤ ∑ i, ∑ j, d.factorial * S ^ d * |Q' j i| :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            calc A'.adjugate i j * Q' j i ≤ |A'.adjugate i j * Q' j i| := le_abs_self _
              _ = |A'.adjugate i j| * |Q' j i| := abs_mul _ _
              _ ≤ d.factorial * S ^ d * |Q' j i| :=
                  mul_le_mul_of_nonneg_right (hadj i j) (abs_nonneg _)
      _ = d.factorial * S ^ d * ∑ i, ∑ j, |Q' j i| := by
          simp only [Finset.mul_sum]
      _ ≤ d.factorial * S ^ d * (d * Q'.trace) :=
          mul_le_mul_of_nonneg_left hsumQ (by positivity)
  have hS0 : 0 ≤ S := by linarith
  calc (1 : ℚ) ≤ A'.det := hdetA'
    _ = (A'.adjugate * Q').trace := hkey
    _ ≤ d.factorial * S ^ d * (d * Q'.trace) := hbound
    _ ≤ d.factorial * S ^ d * (d * (d * (δ * S))) := by gcongr
    _ = (d : ℚ) ^ 2 * d.factorial * S ^ (d + 1) * δ := by ring

end Turnpike.Restrict
