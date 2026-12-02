module

public import Turnpike.LLL.Values
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Correctness of the passes for positive definite input

For a positive definite integer Gram matrix `H` and a basis `B` of determinant `±1`:

* `reduced_spec`: size reduction multiplies `B` by a unit upper triangular matrix, keeps the
  squared Gram–Schmidt lengths and the leading minors, and makes every coefficient `|μ_it| ≤ 1/2`.
  The new coefficients are `μ'_i = μ_i - ∑_j c_ij μ_j` (`IsLDL.congrM`), and the rounding
  recursion `coeffs_spec` makes `μ'_it = x - round x`.
* `swap_spec`: after a failed Lovász test at `k`, swapping the columns `k, k+1` flips the sign of
  the determinant and multiplies the potential `∏ Δ_t` by less than `3/4` (`delta_swapM_le`).
* `entries_reduced_le`: the reduced basis has entries at most `d P · d! K^d` when the potential is
  at most `P` (the squared lengths are at most `P`, so each column has squared length at most
  `d P`; then `sq_le_qf_mul`). So the bound check of a pass never fails.
* `run_spec`: with the potential at most `(d! K^d)^d` initially and decreasing by `3/4` per swap,
  `fuel d e` passes end in a stopped state, which is size reduced and satisfies the Lovász
  conditions (`IsReduced`).
-/

@[expose] public section

open Background

namespace Turnpike.LLL

open Finset Matrix

variable {n : ℕ} {A A' : ℕ → ℕ → ℚ}

/-- `A` and `A'` agree below `n`. -/
def Agree (n : ℕ) (A A' : ℕ → ℕ → ℚ) : Prop :=
  ∀ a < n, ∀ b < n, A a b = A' a b

theorem qf_agree (h : Agree n A A') (x : ℕ → ℚ) : qf n A x = qf n A' x :=
  sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ by
    rw [h a (mem_range.1 ha) b (mem_range.1 hb)]

theorem IsPD.agree (hA : IsPD n A) (h : Agree n A A') : IsPD n A' :=
  ⟨fun a ha b hb ↦ by rw [← h a ha b hb, ← h b hb a ha]; exact hA.1 a ha b hb,
    fun x hx ↦ by rw [← qf_agree h]; exact hA.2 x hx⟩

theorem IsLDL.agree {L : ℕ → ℕ → ℚ} {D : ℕ → ℚ} (hL : IsLDL n A L D) (h : Agree n A A') :
    IsLDL n A' L D :=
  ⟨fun a ha b hb ↦ by rw [← h a ha b hb]; exact hL.eq a ha b hb, hL.diag, hL.upper⟩

theorem delta_agree (h : Agree n A A') {k : ℕ} (hk : k ≤ n) : delta A k = delta A' k := by
  unfold delta
  congr 1
  ext a b
  exact h a (by omega) b (by omega)

theorem phi_agree (h : Agree n A A') : phi n A = phi n A' :=
  prod_congr rfl fun t ht ↦ delta_agree h (by simp at ht; omega)

theorem congrM_agree {U U' : ℕ → ℕ → ℚ} (hU : Agree n U U') (hA : Agree n A A') {a b : ℕ}
    (ha : a < n) (hb : b < n) : congrM n U A a b = congrM n U' A' a b := by
  unfold congrM
  refine sum_congr rfl fun c hc ↦ sum_congr rfl fun e he ↦ ?_
  rw [hU c (mem_range.1 hc) a ha, hU e (mem_range.1 he) b hb,
    hA c (mem_range.1 hc) e (mem_range.1 he)]

/-- Size reduced, with the Lovász conditions: a `3/4`-LLL-reduced basis. -/
def IsReduced (n : ℕ) (A : ℕ → ℕ → ℚ) : Prop :=
  (∀ i < n, ∀ t < i, |gsMu A i t| ≤ 1 / 2) ∧
    ∀ k, k + 1 < n → (3 / 4 - gsMu A (k + 1) k ^ 2) * gsD A k ≤ gsD A (k + 1)

end Turnpike.LLL

namespace Turnpike.LLL.Impl

open Finset Matrix Cslib

variable {d : ℕ} {H B : ZMat}

/-- The Gram matrix of the basis `B`, as a rational matrix. -/
abbrev gA (d : ℕ) (H B : ZMat) : ℕ → ℕ → ℚ := qm (gram d H B)

theorem gA_agree (d : ℕ) (H B : ZMat) : Agree d (gA d H B) (congrM d (qm B) (qm H)) :=
  fun _ ha _ hb ↦ qm_gram d H B ha hb

theorem isPD_gA (hH : IsPD d (qm H)) (hB : (toM d (qm B)).det ≠ 0) : IsPD d (gA d H B) :=
  (hH.congrM hB).agree fun a ha b hb ↦ (gA_agree d H B a ha b hb).symm

/-- The cast of a Gram–Schmidt numerator: `λ_ut = Δ_{t+1} μ_ut`. -/
theorem cast_lams (hA : IsPD d (gA d H B)) {u t : ℕ} (hu : u < d) (ht : t < d) :
    (ent (lams d (gram d H B)) u t : ℚ) = delta (gA d H B) (t + 1) * gsMu (gA d H B) u t := by
  have hL := hA.ldl
  rw [show (ent (lams d (gram d H B)) u t : ℚ) = qm (lams d (gram d H B)) u t from rfl,
    qm_lams d _ hu ht, hL.lam_eq hu ht, hL.delta_eq (by omega)]

theorem cast_deltas (d : ℕ) (H B : ZMat) {k : ℕ} (hk : k ≤ d) :
    ((deltas d (gram d H B)).getD k 0 : ℚ) = delta (gA d H B) k :=
  getD_deltas d _ hk

/-- **Size reduction.** -/
theorem reduced_spec (hH : IsPD d (qm H)) (hB : (toM d (qm B)).det ≠ 0) :
    (toM d (qm (reduced d H B))).det = (toM d (qm B)).det ∧
      IsPD d (gA d H (reduced d H B)) ∧
      (∀ j < d, gsD (gA d H (reduced d H B)) j = gsD (gA d H B) j) ∧
      (∀ k ≤ d, delta (gA d H (reduced d H B)) k = delta (gA d H B) k) ∧
      ∀ i < d, ∀ t < i, |gsMu (gA d H (reduced d H B)) i t| ≤ 1 / 2 := by
  set A := gA d H B with hA_def
  set C := coeffTable d (deltas d (gram d H B)) (lams d (gram d H B)) with hC_def
  set U := redU C with hU_def
  have hA : IsPD d A := isPD_gA hH hB
  have hL := hA.ldl
  have hcs : ∀ i < d, ∀ c, qm C i c = ((coeffs (deltas d (gram d H B))
      (lams d (gram d H B)) i).getD c 0 : ℚ) := fun i hi c ↦ by
    simp only [qm, hC_def, ent_coeffTable _ _ _ hi]
  have hU1 : ∀ a < d, U a a = 1 := fun a ha ↦ by
    rw [hU_def, redU, hcs a ha, (coeffs_spec _ _ a).2.1 a le_rfl]
    simp
  have hU0 : ∀ a < d, ∀ c < d, a < c → U c a = 0 := fun a ha c _ hac ↦ by
    rw [hU_def, redU, hcs a ha, (coeffs_spec _ _ a).2.1 c hac.le]
    simp only [show c ≠ a by omega, ↓reduceIte]
    simp
  have hB1 : Agree d (qm (reduced d H B)) (mulM d (qm B) U) :=
    fun _ hk _ hi ↦ qm_reduce d B C hk hi
  have hA1 : Agree d (gA d H (reduced d H B)) (congrM d U A) := by
    intro a ha b hb
    change qm (gram d H (reduced d H B)) a b = _
    rw [qm_gram d H _ ha hb, congrM_agree hB1 (fun _ _ _ _ ↦ rfl) ha hb,
      congrM_mulM d _ _ _ ha hb]
    exact congrM_agree (fun _ _ _ _ ↦ rfl) (fun c hc e he ↦ (qm_gram d H B hc he).symm) ha hb
  have hL1 := (hL.congrM hU1 hU0).agree fun a ha b hb ↦ (hA1 a ha b hb).symm
  have hD : ∀ t < d, 0 < gsD A t := fun t ht ↦ hA.gsD_pos ht
  obtain ⟨hgD, hgMu⟩ := hL1.eq_gs hD
  have hdetU : (toM d U).det = 1 := by
    rw [det_of_isUpperTriangular (M := toM d U) (fun a c hca ↦ hU0 c c.isLt a a.isLt hca)]
    exact prod_eq_one fun a _ ↦ hU1 a a.isLt
  have hdet : toM d (qm (reduced d H B)) = toM d (qm B) * toM d U := by
    rw [← toM_mulM]
    ext a b
    exact hB1 a a.isLt b b.isLt
  have hdet' : (toM d (qm (reduced d H B))).det = (toM d (qm B)).det := by
    rw [hdet, det_mul, hdetU, mul_one]
  refine ⟨hdet', isPD_gA hH (hdet' ▸ hB), hgD, fun k hk ↦ by
    rw [hL1.delta_eq hk, hL.delta_eq hk], fun i hi t hti ↦ ?_⟩
  -- the new coefficient is `x - round x`
  have hspec := coeffs_spec (deltas d (gram d H B)) (lams d (gram d H B)) i
  set cs := coeffs (deltas d (gram d H B)) (lams d (gram d H B)) i with hcs_def
  rw [hgMu i hi t (by omega)]
  set x : ℚ := gsMu A i t - ∑ u ∈ Ioo t i, (cs.getD u 0 : ℚ) * gsMu A u t with hx_def
  have hround : (cs.getD t 0 : ℚ) = round x := by
    rw [hspec.2.2 t hti, rnd, round_eq]
    congr 2
    have hpos := hA.delta_pos (k := t + 1) (by omega)
    have hterm : ∑ u ∈ Ioo t i, ((cs.getD u 0 : ℤ) : ℚ) * (ent (lams d (gram d H B)) u t : ℚ) =
        delta A (t + 1) * ∑ u ∈ Ioo t i, (cs.getD u 0 : ℚ) * gsMu A u t := by
      rw [mul_sum]
      refine sum_congr rfl fun u hu ↦ ?_
      rw [cast_lams hA (lt_trans (mem_Ioo.1 hu).2 hi) (by omega)]
      ring
    push_cast
    rw [hterm, cast_lams hA hi (by omega), cast_deltas d H B (by omega), hx_def, ← hA_def]
    field_simp
  have hsum2 : ∑ c ∈ range d, (cs.getD c 0 : ℚ) * gsMu A c t =
      cs.getD t 0 + ∑ u ∈ Ioo t i, (cs.getD u 0 : ℚ) * gsMu A u t := by
    have hsub : ∑ c ∈ range d, (cs.getD c 0 : ℚ) * gsMu A c t =
        ∑ c ∈ insert t (Ioo t i), (cs.getD c 0 : ℚ) * gsMu A c t := by
      refine (sum_subset (fun u hu ↦ ?_) (fun u hu hnot ↦ ?_)).symm
      · simp only [mem_insert, mem_Ioo] at hu
        simp only [mem_range]
        omega
      · simp only [mem_insert, mem_Ioo, not_or, not_and, not_lt] at hnot
        simp only [mem_range] at hu
        rcases lt_or_ge u t with h1 | h1
        · rw [hL.upper u hu t (by omega) h1, mul_zero]
        · rw [hspec.2.1 u (hnot.2 (by omega))]
          simp
    rw [hsub, sum_insert (by simp), hL.diag t (by omega), mul_one]
  have hsum : ∑ c ∈ range d, U c i * gsMu A c t = x - cs.getD t 0 := by
    have : ∀ c ∈ range d, U c i * gsMu A c t =
        (if c = i then gsMu A c t else 0) - (cs.getD c 0 : ℚ) * gsMu A c t := by
      intro c _
      simp only [hU_def, redU, hcs i hi c]
      split_ifs <;> ring
    rw [sum_congr rfl this, sum_sub_distrib, sum_ite_eq', hsum2, hx_def]
    simp only [mem_range, hi, ↓reduceIte]
    ring
  rw [hsum, hround]
  simpa [abs_sub_comm] using abs_sub_round x

/-- A failed Lovász test: `Δ_k (g_{k+1} + μ² g_k) < (3/4) Δ_{k+1}`. -/
theorem lt_of_violates (hA : IsPD d (gA d H B)) {k : ℕ} (hk : k + 1 < d)
    (hv : violates (deltas d (gram d H B)) (lams d (gram d H B)) k = true) :
    delta (gA d H B) k * (gsD (gA d H B) (k + 1) + gsMu (gA d H B) (k + 1) k ^ 2 *
      gsD (gA d H B) k) < 3 / 4 * delta (gA d H B) (k + 1) := by
  unfold violates at hv
  rw [decide_eq_true_eq] at hv
  have hq : 4 * ((deltas d (gram d H B)).getD (k + 2) 0 : ℚ) *
      ((deltas d (gram d H B)).getD k 0 : ℚ) + 4 * (ent (lams d (gram d H B)) (k + 1) k : ℚ) ^ 2 <
      3 * ((deltas d (gram d H B)).getD (k + 1) 0 : ℚ) ^ 2 := by exact_mod_cast hv
  rw [cast_deltas d H B (by omega), cast_deltas d H B (by omega), cast_deltas d H B (by omega),
    cast_lams hA hk (by omega)] at hq
  have hp := hA.delta_pos (k := k) (by omega)
  have hq1 := hA.delta_pos (k := k + 1) (by omega)
  unfold gsD
  set p := delta (gA d H B) k
  set q := delta (gA d H B) (k + 1)
  set r := delta (gA d H B) (k + 1 + 1)
  set μ := gsMu (gA d H B) (k + 1) k
  have key : p * (r / q + μ ^ 2 * (q / p)) = (p * r + μ ^ 2 * q ^ 2) / q := by
    field_simp
  rw [key, div_lt_iff₀ hq1]
  nlinarith

/-- A passed Lovász test: `(3/4 - μ²) g_k ≤ g_{k+1}`. -/
theorem lovasz_of_not_violates (hA : IsPD d (gA d H B)) {k : ℕ} (hk : k + 1 < d)
    (hv : violates (deltas d (gram d H B)) (lams d (gram d H B)) k = false) :
    (3 / 4 - gsMu (gA d H B) (k + 1) k ^ 2) * gsD (gA d H B) k ≤ gsD (gA d H B) (k + 1) := by
  unfold violates at hv
  rw [decide_eq_false_iff_not, not_lt] at hv
  have hq : 3 * ((deltas d (gram d H B)).getD (k + 1) 0 : ℚ) ^ 2 ≤
      4 * ((deltas d (gram d H B)).getD (k + 2) 0 : ℚ) * ((deltas d (gram d H B)).getD k 0 : ℚ) +
        4 * (ent (lams d (gram d H B)) (k + 1) k : ℚ) ^ 2 := by exact_mod_cast hv
  rw [cast_deltas d H B (by omega), cast_deltas d H B (by omega), cast_deltas d H B (by omega),
    cast_lams hA hk (by omega)] at hq
  have hp := hA.delta_pos (k := k) (by omega)
  have hq1 := hA.delta_pos (k := k + 1) (by omega)
  unfold gsD
  set p := delta (gA d H B) k
  set q := delta (gA d H B) (k + 1)
  set r := delta (gA d H B) (k + 1 + 1)
  set μ := gsMu (gA d H B) (k + 1) k
  have key : (3 / 4 - μ ^ 2) * (q / p) = (3 * q ^ 2 - 4 * μ ^ 2 * q ^ 2) / (4 * p * q) := by
    field_simp
  rw [key, div_le_div_iff₀ (by positivity) hq1]
  nlinarith

/-- **A swap.** It flips the sign of the determinant and shrinks the potential by `3/4`. -/
theorem swap_spec (hH : IsPD d (qm H)) (hB : (toM d (qm B)).det ≠ 0) {k : ℕ} (hk : k + 1 < d)
    (hv : violates (deltas d (gram d H B)) (lams d (gram d H B)) k = true) :
    (toM d (qm (swapCols d B k))).det = -(toM d (qm B)).det ∧
      phi d (gA d H (swapCols d B k)) ≤ 3 / 4 * phi d (gA d H B) := by
  set A := gA d H B with hA_def
  have hA : IsPD d A := isPD_gA hH hB
  have hcol : ∀ c < d, ∀ a < d, qm (swapCols d B k) c a = qm B c (swapIdx k a) :=
    fun c hc a ha ↦ by simp only [qm, ent_swapCols d B k hc ha]
  have hag : Agree d (gA d H (swapCols d B k)) (swapM k A) := by
    intro a ha b hb
    change qm (gram d H (swapCols d B k)) a b = _
    rw [qm_gram d H _ ha hb, swapM, hA_def]
    change _ = qm (gram d H B) _ _
    rw [qm_gram d H B (swapIdx_lt hk ha) (swapIdx_lt hk hb)]
    unfold congrM
    refine sum_congr rfl fun c hc ↦ sum_congr rfl fun e he ↦ ?_
    rw [hcol c (mem_range.1 hc) a ha, hcol e (mem_range.1 he) b hb]
  refine ⟨?_, ?_⟩
  · set σ : Equiv.Perm (Fin d) := Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩
    have hM : toM d (qm (swapCols d B k)) = (toM d (qm B)).submatrix id σ := by
      ext a b
      simp only [toM, Matrix.of_apply, submatrix_apply, id]
      rw [hcol a a.isLt b b.isLt, val_swap hk b]
    rw [hM, det_permute', Equiv.Perm.sign_swap (by simp [Fin.ext_iff])]
    simp
  · rw [phi_agree hag]
    unfold phi
    rw [← mul_prod_erase _ _ (mem_range.2 (show k < d by omega)),
      ← mul_prod_erase (range d) (fun t ↦ delta A (t + 1)) (mem_range.2 (show k < d by omega))]
    have hrest : ∏ t ∈ (range d).erase k, delta (swapM k A) (t + 1) =
        ∏ t ∈ (range d).erase k, delta A (t + 1) :=
      prod_congr rfl fun t ht ↦ delta_swapM A (by simp at ht; omega)
    have hpos : 0 ≤ ∏ t ∈ (range d).erase k, delta A (t + 1) :=
      prod_nonneg fun t ht ↦ (hA.delta_pos (by simp at ht; omega)).le
    have h1 := delta_swapM_le hA hk
    have h2 := lt_of_violates hA hk hv
    rw [hrest, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hpos

theorem abs_le_sq (z : ℤ) : |(z : ℚ)| ≤ (z : ℚ) ^ 2 := by
  rcases eq_or_ne z 0 with h | h
  · simp [h]
  · have h1 : (1 : ℚ) ≤ |(z : ℚ)| := by exact_mod_cast Int.one_le_abs h
    rw [← sq_abs]
    nlinarith

/-- **The bound check never fails.** -/
theorem entries_reduced_le (hH : IsPD d (qm H)) (hB : (toM d (qm B)).det ≠ 0) {K P : ℚ}
    (hK : 1 ≤ K) (hHK : ∀ a < d, ∀ b < d, |qm H a b| ≤ K) (hP : phi d (gA d H B) ≤ P) {c i : ℕ}
    (hc : c < d) (hi : i < d) :
    |(ent (reduced d H B) c i : ℚ)| ≤ d * P * (d.factorial * K ^ d) := by
  obtain ⟨-, hA1, hgD, -, hmu⟩ := reduced_spec hH hB
  have hA : IsPD d (gA d H B) := isPD_gA hH hB
  have hL1 := hA1.ldl
  have hD : ∀ t < d, gsD (gA d H B) t ≤ P := fun t ht ↦ (gsD_le_phi hA ht).trans hP
  have hD0 : ∀ t < d, 0 ≤ gsD (gA d H B) t := fun t ht ↦ (hA.gsD_pos ht).le
  have hP0 : 0 ≤ P := le_trans (by norm_num) ((one_le_phi hA).trans hP)
  have hdiag : gA d H (reduced d H B) i i ≤ d * P := by
    rw [hL1.diag_eq hi, hgD i hi]
    have : ∑ t ∈ range i, gsMu (gA d H (reduced d H B)) i t ^ 2 *
        gsD (gA d H (reduced d H B)) t ≤ ∑ t ∈ range i, P := by
      refine sum_le_sum fun t ht ↦ ?_
      have ht' := mem_range.1 ht
      rw [hgD t (by omega)]
      have hm := hmu i hi t ht'
      have hm2 : gsMu (gA d H (reduced d H B)) i t ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (gsMu (gA d H (reduced d H B)) i t)]
      nlinarith [hD t (by omega), hD0 t (by omega)]
    rw [sum_const, card_range, nsmul_eq_mul] at this
    have hi' : (i : ℚ) + 1 ≤ d := by exact_mod_cast hi
    nlinarith [hD i hi]
  set x : ℕ → ℚ := fun e ↦ qm (reduced d H B) e i with hx_def
  have hqf : qf d (qm H) x = gA d H (reduced d H B) i i := by
    change _ = qm (gram d H (reduced d H B)) i i
    rw [qm_gram d H _ hi hi]
    rfl
  have hsq := sq_le_qf_mul (fun a b ↦ ent H a b) hH hK hHK x hc
  have hX : 0 ≤ (d.factorial : ℚ) * K ^ d := by positivity
  calc |(ent (reduced d H B) c i : ℚ)| ≤ (ent (reduced d H B) c i : ℚ) ^ 2 := abs_le_sq _
    _ = x c ^ 2 := rfl
    _ ≤ qf d (qm H) x * (d.factorial * K ^ d) := hsq
    _ ≤ d * P * (d.factorial * K ^ d) := by
        rw [hqf]
        exact mul_le_mul_of_nonneg_right hdiag hX

/-! ### The passes -/

theorem abs_ent_le_two_pow (H : ZMat) (a b : ℕ) :
    |(ent H a b : ℚ)| ≤ 2 ^ (encZMat H).length := by
  refine rowEntry_rel_of_mem (P := fun z : ℤ ↦ |(z : ℚ)| ≤ 2 ^ (encZMat H).length) (by simp) ?_
    a b
  intro row hrow z hz
  have h1 := Turing.MultiTapeTM.length_le_encList_of_mem Turing.MultiTapeTM.encIntBin hz
  have h2 := Turing.MultiTapeTM.length_le_encList_of_mem
    (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encIntBin) hrow
  rw [Turing.MultiTapeTM.length_encIntBin] at h1
  have h3 : z.natAbs < 2 ^ (z.natAbs.size + 1) :=
    (Nat.lt_size_self _).trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have h4 : z.natAbs ≤ 2 ^ (encZMat H).length :=
    h3.le.trans (Nat.pow_le_pow_right (by norm_num) (h1.trans h2))
  have h5 : ((z.natAbs : ℕ) : ℚ) ≤ 2 ^ (encZMat H).length := by exact_mod_cast h4
  simpa [Nat.cast_natAbs] using h5

theorem fact_mul_le (d β : ℕ) :
    (d.factorial : ℚ) * ((2 : ℚ) ^ β) ^ d ≤ 2 ^ (d * (d + β)) := by
  have h1 : d.factorial ≤ 2 ^ (d * d) := (Nat.factorial_le_pow d).trans (by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le d)
  calc (d.factorial : ℚ) * ((2 : ℚ) ^ β) ^ d ≤ 2 ^ (d * d) * 2 ^ (β * d) := by
        rw [← pow_mul]
        gcongr
        exact_mod_cast h1
    _ = 2 ^ (d * (d + β)) := by
        rw [← pow_add]
        ring_nf

/-- The fuel suffices: `(4/3)^fuel` exceeds the initial bound on the potential. -/
theorem pot_lt_fuel (d β : ℕ) :
    ((d.factorial : ℚ) * ((2 : ℚ) ^ β) ^ d) ^ d < (4 / 3) ^ fuel d (d + β + 1) := by
  have hX := fact_mul_le d β
  have hX0 : 0 ≤ (d.factorial : ℚ) * ((2 : ℚ) ^ β) ^ d := by positivity
  set m := d * d * (d + β + 1) with hm
  have hexp : d * (d + β) * d ≤ m := by
    have : d * (d + β) * d = d * d * (d + β) := by ring
    rw [this, hm]
    exact Nat.mul_le_mul_left _ (by omega)
  calc ((d.factorial : ℚ) * ((2 : ℚ) ^ β) ^ d) ^ d ≤ ((2 : ℚ) ^ (d * (d + β))) ^ d :=
        pow_le_pow_left₀ hX0 hX d
    _ = 2 ^ (d * (d + β) * d) := by rw [← pow_mul]
    _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hexp
    _ < (4 / 3) ^ fuel d (d + β + 1) := by
        have he : (4 / 3 : ℚ) ^ fuel d (d + β + 1) = ((4 / 3) ^ 3) ^ m * (4 / 3) := by
          rw [show fuel d (d + β + 1) = 3 * m + 1 from rfl, pow_succ, pow_mul]
        rw [he]
        have h1 : (2 : ℚ) ^ m ≤ ((4 / 3) ^ 3) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
        have h2 : (0 : ℚ) < 2 ^ m := by positivity
        nlinarith

/-- The entry bound of the passes dominates the bound of `entries_reduced_le`. -/
theorem clamp_le_bmax (d β : ℕ) :
    (d : ℚ) * ((d.factorial : ℚ) * ((2 : ℚ) ^ β) ^ d) ^ d * ((d.factorial : ℚ) * ((2 : ℚ) ^ β) ^ d)
      ≤ (bmax d (d + β + 1) : ℚ) := by
  have hX := fact_mul_le d β
  have hX0 : 0 ≤ (d.factorial : ℚ) * ((2 : ℚ) ^ β) ^ d := by positivity
  have hd : (d : ℚ) ≤ 2 ^ d := by exact_mod_cast Nat.lt_two_pow_self.le
  have hexp : d + d * (d + β) * d + d * (d + β) ≤ (d + 1) * (d + 1) * (d + β + 1) := by
    have : (d + 1) * (d + 1) * (d + β + 1) =
        d + d * (d + β) * d + d * (d + β) + (2 * d * d + d * β + 2 * d + β + 1) := by ring
    omega
  calc (d : ℚ) * ((d.factorial : ℚ) * ((2 : ℚ) ^ β) ^ d) ^ d *
        ((d.factorial : ℚ) * ((2 : ℚ) ^ β) ^ d)
      ≤ 2 ^ d * ((2 : ℚ) ^ (d * (d + β))) ^ d * 2 ^ (d * (d + β)) := by
        gcongr
    _ = 2 ^ (d + d * (d + β) * d + d * (d + β)) := by
        rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ 2 ^ ((d + 1) * (d + 1) * (d + β + 1)) := pow_le_pow_right₀ (by norm_num) hexp
    _ = (bmax d (d + β + 1) : ℚ) := by simp [bmax]

/-- The invariant of the passes, for positive definite `H`. -/
structure RunInv (d : ℕ) (H : ZMat) (P : ℚ) (i : ℕ) (s : ZMat × Bool) : Prop where
  det : (toM d (qm s.1)).det = 1 ∨ (toM d (qm s.1)).det = -1
  pot : s.2 = false → (4 / 3 : ℚ) ^ i * phi d (gA d H s.1) ≤ P
  red : s.2 = true → IsReduced d (gA d H s.1)

theorem ne_zero_of_unit {x : ℚ} (h : x = 1 ∨ x = -1) : x ≠ 0 := by
  rcases h with h | h <;> simp [h]

theorem runInv_step (hH : IsPD d (qm H)) {K P : ℚ} {M : ℤ} (hK : 1 ≤ K)
    (hHK : ∀ a < d, ∀ b < d, |qm H a b| ≤ K) (hM : (d : ℚ) * P * (d.factorial * K ^ d) ≤ M)
    {i : ℕ} {s : ZMat × Bool} (hs : RunInv d H P i s) :
    RunInv d H P (i + 1) (step (d, H, M) s) := by
  obtain ⟨B, done⟩ := s
  cases done with
  | true =>
    have : step (d, H, M) (B, true) = (B, true) := by simp [step]
    rw [this]
    exact ⟨hs.det, fun h ↦ absurd h (by simp), hs.red⟩
  | false =>
    have hB0 := ne_zero_of_unit hs.det
    have hA := isPD_gA hH hB0
    have hphi : phi d (gA d H B) ≤ P := by
      have h1 := hs.pot rfl
      have h2 : 1 ≤ (4 / 3 : ℚ) ^ i := one_le_pow₀ (by norm_num)
      have h3 : (1 : ℚ) ≤ phi d (gA d H B) := one_le_phi hA
      nlinarith
    obtain ⟨hdet1, hA1, -, hdelta, hmu⟩ := reduced_spec hH hB0
    have hbd : bounded M (reduced d H B) = true := by
      unfold reduced reduce
      refine bounded_tab fun a ha b hb ↦ ?_
      have h := entries_reduced_le hH hB0 hK hHK hphi ha hb
      unfold reduced reduce at h
      rw [ent_tab _ ha hb] at h
      exact_mod_cast h.trans hM
    have hstep : step (d, H, M) (B, false) =
        (violation d (deltas d (gram d H (reduced d H B)))
          (lams d (gram d H (reduced d H B)))).elim (reduced d H B, true)
          fun k ↦ (swapCols d (reduced d H B) k, false) := by
      simp only [step, afterReduce, hbd, ↓reduceIte, Bool.false_eq_true]
    rw [hstep]
    cases hv : violation d (deltas d (gram d H (reduced d H B)))
        (lams d (gram d H (reduced d H B))) with
    | none =>
      simp only [Option.elim]
      exact ⟨by rw [hdet1]; exact hs.det, fun h ↦ absurd h (by simp),
        fun _ ↦ ⟨hmu, fun k hk ↦ lovasz_of_not_violates hA1 hk (violation_none hv hk)⟩⟩
    | some k =>
      simp only [Option.elim]
      obtain ⟨hk, hvk⟩ := violation_some hv
      have hB1 : (toM d (qm (reduced d H B))).det ≠ 0 := by rw [hdet1]; exact hB0
      obtain ⟨hdet2, hphi2⟩ := swap_spec hH hB1 hk hvk
      refine ⟨?_, fun _ ↦ ?_, fun h ↦ absurd h (by simp)⟩
      · rw [hdet2, hdet1]
        rcases hs.det with h | h <;> simp [h]
      · have hphi1 : phi d (gA d H (reduced d H B)) = phi d (gA d H B) :=
          prod_congr rfl fun t ht ↦ hdelta (t + 1) (by simp at ht; omega)
        have h1 := hs.pot rfl
        have h0 : (0 : ℚ) ≤ (4 / 3) ^ i := by positivity
        rw [hphi1] at hphi2
        calc (4 / 3 : ℚ) ^ (i + 1) * phi d (gA d H (swapCols d (reduced d H B) k))
            ≤ (4 / 3) ^ (i + 1) * (3 / 4 * phi d (gA d H B)) :=
              mul_le_mul_of_nonneg_left hphi2 (by positivity)
          _ = (4 / 3) ^ i * phi d (gA d H B) := by rw [pow_succ]; ring
          _ ≤ P := h1

theorem gA_ident_agree (d : ℕ) (H : ZMat) : Agree d (gA d H (ident d)) (qm H) := by
  intro a ha b hb
  change qm (gram d H (ident d)) a b = _
  rw [qm_gram d H _ ha hb]
  unfold congrM
  have hI : ∀ c < d, ∀ e < d, qm (ident d) c e = if c = e then 1 else 0 := fun c hc e he ↦ by
    simp only [qm, ident, ent_tab _ hc he]
    split_ifs <;> simp
  rw [sum_eq_single a, sum_eq_single b]
  · rw [hI a ha a ha, hI b hb b hb]
    simp
  · intro e he hne
    rw [hI e (mem_range.1 he) b hb]
    simp [hne]
  · exact fun h ↦ absurd (mem_range.2 hb) h
  · intro c hc hne
    refine sum_eq_zero fun e he ↦ ?_
    rw [hI c (mem_range.1 hc) a ha]
    simp [hne]
  · exact fun h ↦ absurd (mem_range.2 ha) h

theorem toM_ident (d : ℕ) : toM d (qm (ident d)) = 1 := by
  ext a b
  simp only [toM, qm, ident, Matrix.of_apply, ent_tab _ a.isLt b.isLt, Matrix.one_apply,
    Fin.ext_iff]
  split_ifs <;> simp

/-- **Correctness of the passes.** For a positive definite integer Gram matrix, the final basis is
unimodular and `3/4`-LLL-reduced. -/
theorem run_spec (hH : IsPD d (qm H)) :
    ((toM d (qm (run d H).1)).det = 1 ∨ (toM d (qm (run d H).1)).det = -1) ∧
      IsReduced d (gA d H (run d H).1) := by
  set β := (encZMat H).length with hβ
  set K : ℚ := 2 ^ β with hK_def
  set X : ℚ := d.factorial * K ^ d with hX_def
  set P : ℚ := X ^ d with hP_def
  have hK : 1 ≤ K := one_le_pow₀ (by norm_num)
  have hHK : ∀ a < d, ∀ b < d, |qm H a b| ≤ K := fun a _ b _ ↦ abs_ent_le_two_pow H a b
  have hM : (d : ℚ) * P * X ≤ (bmax d (expo d H) : ℚ) := clamp_le_bmax d β
  have hinit : RunInv d H P 0 (ident d, false) := by
    refine ⟨by rw [toM_ident]; simp, fun _ ↦ ?_, fun h ↦ absurd h (by simp)⟩
    rw [pow_zero, one_mul, phi_agree (gA_ident_agree d H)]
    exact phi_le hH hK hHK
  have hall : ∀ i ≤ fuel d (expo d H),
      RunInv d H P i ((step (d, H, bmax d (expo d H)))^[i] (ident d, false)) := by
    intro i
    induction i with
    | zero => exact fun _ ↦ hinit
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply']
      exact runInv_step hH hK hHK hM (ih (by omega))
  have hfin := hall _ le_rfl
  change ((toM d (qm ((step (d, H, bmax d (expo d H)))^[fuel d (expo d H)]
      (ident d, false)).1)).det = 1 ∨ _) ∧ _
  refine ⟨hfin.det, ?_⟩
  cases hdone : ((step (d, H, bmax d (expo d H)))^[fuel d (expo d H)] (ident d, false)).2 with
  | true => exact hfin.red hdone
  | false =>
    exfalso
    have h1 := hfin.pot hdone
    have h2 : (1 : ℚ) ≤ phi d (gA d H ((step (d, H, bmax d (expo d H)))^[fuel d (expo d H)]
        (ident d, false)).1) := one_le_phi (isPD_gA hH (ne_zero_of_unit hfin.det))
    have h3 : P < (4 / 3) ^ fuel d (expo d H) := pot_lt_fuel d β
    have h4 : (0 : ℚ) ≤ (4 / 3) ^ fuel d (expo d H) := by positivity
    have h5 : (4 / 3 : ℚ) ^ fuel d (expo d H) ≤ P := by nlinarith
    exact absurd h5 (not_le.mpr h3)

end Turnpike.LLL.Impl
