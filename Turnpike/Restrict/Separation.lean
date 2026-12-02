module

public import Turnpike.Restrict.Quad
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Tactic.Module

/-!
# The separation step

The finite-dimensional separation theorem of Proposition 5.1. Let `P` be an orthogonal projector
onto a subspace `U` of `ℝ^m`, and let `𝒜_U = {G₀ + ∑ τ_l A_l}` be an affine set of symmetric
matrices supported on `U` (that is, `P G = G`). If no matrix of `𝒜_U` lies above `c P`
(`G - c P ⪰ 0`), then there is a symmetric `Y ⪰ 0` supported on `U`, orthogonal to every
direction `A_l` in the trace pairing, of trace `1`, with `⟨Y, G₀⟩ ≤ c`
(`Turnpike.Restrict.exists_separator`).

The proof applies the geometric Hahn–Banach theorem in the space of all `m × m` matrices to
the open convex set `s` of matrices `G` with `G + (1 - P) - c P` uniformly positive definite and
to the affine set `𝒜_U`; they are disjoint since a supported `G ∈ s` has `G ⪰ c P`. The separating
functional is `G ↦ ∑ G_ij F_ij`. It is constant on `𝒜_U` (lines extend in both directions), and
nonpositive on `x xᵀ` (the set `s` is stable under adding `x xᵀ`), so `Y₀ = -P F_sym P` is
positive semidefinite, supported on `U` and orthogonal to the directions. Testing the functional
at `(c + τ) P ∈ s` (`τ ∈ (0, 1]`) gives `⟨Y₀, G₀⟩ ≤ c tr Y₀`, and at `G₀ + β P ∈ s` for large `β`
it gives `tr Y₀ > 0`; normalize.
-/

@[expose] public section

namespace Turnpike.Restrict

open Matrix

variable {m p : ℕ}

/-- The open convex set of the separation: `G + (1 - P) - c P` is uniformly positive definite. -/
def sepSet (P : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) : Set (Matrix (Fin m) (Fin m) ℝ) :=
  {G | ∃ ε > 0, ∀ x, ε * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((G + (1 - P) - c • P) *ᵥ x)}

theorem convex_sepSet (P : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) : Convex ℝ (sepSet P c) := by
  intro G₁ ⟨ε₁, hε₁, h₁⟩ G₂ ⟨ε₂, hε₂, h₂⟩ a b ha hb hab
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun x ↦ ?_⟩
  obtain rfl : b = 1 - a := by linarith
  have heq : a • G₁ + (1 - a) • G₂ + (1 - P) - c • P =
      a • (G₁ + (1 - P) - c • P) + (1 - a) • (G₂ + (1 - P) - c • P) := by module
  rw [heq, quad_add, quad_smul, quad_smul]
  have hx := dot_self_nonneg x
  have e1 : min ε₁ ε₂ * (x ⬝ᵥ x) ≤ ε₁ * (x ⬝ᵥ x) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hx
  have e2 : min ε₁ ε₂ * (x ⬝ᵥ x) ≤ ε₂ * (x ⬝ᵥ x) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hx
  have f1 := mul_le_mul_of_nonneg_left (e1.trans (h₁ x)) ha
  have f2 := mul_le_mul_of_nonneg_left (e2.trans (h₂ x)) hb
  linarith

theorem isOpen_sepSet (P : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) : IsOpen (sepSet P c) := by
  rw [isOpen_iff_forall_mem_open]
  rintro G ⟨ε, hε, hG⟩
  set η : ℝ := ε / (2 * ((m : ℝ) * m + 1)) with hη
  have hη0 : 0 < η := div_pos hε (by positivity)
  refine ⟨{G' | ∀ i j, G' i j ∈ Metric.ball (G i j) η}, ?_, ?_, ?_⟩
  · rintro G' hG'
    refine ⟨ε / 2, half_pos hε, fun x ↦ ?_⟩
    have heq : G' + (1 - P) - c • P = (G + (1 - P) - c • P) + (G' - G) := by abel
    rw [heq, quad_add]
    have hb := neg_quad_le (G' - G) x
    have hsum : ∑ i, ∑ j, |(G' - G) i j| ≤ (m : ℝ) * m * η := by
      have : ∀ i j, |(G' - G) i j| ≤ η := fun i j ↦ by
        have := hG' i j
        rw [Metric.mem_ball, Real.dist_eq] at this
        rw [Matrix.sub_apply]; exact this.le
      calc ∑ i, ∑ j, |(G' - G) i j| ≤ ∑ _i : Fin m, ∑ _j : Fin m, η :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ this i j
        _ = (m : ℝ) * m * η := by simp [Finset.sum_const, mul_assoc]
    have hmη : (m : ℝ) * m * η ≤ ε / 2 := by
      rw [hη, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg (m : ℝ)]
    have hx := dot_self_nonneg x
    have := hG x
    nlinarith [mul_le_mul_of_nonneg_right (hsum.trans hmη) hx]
  · have : {G' : Matrix (Fin m) (Fin m) ℝ | ∀ i j, G' i j ∈ Metric.ball (G i j) η} =
        ⋂ i, ⋂ j, (fun G' : Matrix (Fin m) (Fin m) ℝ ↦ G' i j) ⁻¹' Metric.ball (G i j) η := by
      ext G'; simp
    rw [this]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      Metric.isOpen_ball.preimage (continuous_id.matrix_elem i j)
  · intro i j; exact Metric.mem_ball_self hη0

/-- A continuous linear functional on matrices is a trace pairing. -/
theorem clm_eq_frob (f : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ) (G : Matrix (Fin m) (Fin m) ℝ) :
    f G = frob G (Matrix.of fun i j ↦ f (single i j 1)) := by
  conv_lhs => rw [matrix_eq_sum_single G]
  simp only [map_sum, frob, of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show single i j (G i j) = G i j • single i j (1 : ℝ) by
    rw [smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul]

/-- **Separation.** If no matrix of the affine set `{G₀ + ∑ τ_l A_l}` of symmetric matrices
supported on the range of the orthogonal projector `P` lies above `c P`, then a positive
semidefinite `Y` of trace one, supported on the range of `P`, is orthogonal to the directions
`A_l` and has `⟨Y, G₀⟩ ≤ c`. -/
theorem exists_separator {P G₀ : Matrix (Fin m) (Fin m) ℝ} {A : Fin p → Matrix (Fin m) (Fin m) ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hPs : Pᵀ = P) (hP : P * P = P) (hG₀s : G₀ᵀ = G₀)
    (hG₀ : P * G₀ = G₀) (hAs : ∀ l, (A l)ᵀ = A l) (hA : ∀ l, P * A l = A l)
    (hno : ∀ τ : Fin p → ℝ,
      ¬ ∀ x, c * (x ⬝ᵥ (P *ᵥ x)) ≤ x ⬝ᵥ ((G₀ + ∑ l, τ l • A l) *ᵥ x)) :
    ∃ Y : Matrix (Fin m) (Fin m) ℝ, Yᵀ = Y ∧ P * Y = Y ∧ (∀ x, 0 ≤ x ⬝ᵥ (Y *ᵥ x)) ∧
      (∀ l, frob Y (A l) = 0) ∧ Y.trace = 1 ∧ frob Y G₀ ≤ c := by
  classical
  set s := sepSet P c
  set t : Set (Matrix (Fin m) (Fin m) ℝ) := {G | ∃ τ : Fin p → ℝ, G = G₀ + ∑ l, τ l • A l}
  -- members of `t` are supported
  have hsupp : ∀ τ : Fin p → ℝ, (G₀ + ∑ l, τ l • A l)ᵀ = G₀ + ∑ l, τ l • A l ∧
      P * (G₀ + ∑ l, τ l • A l) = G₀ + ∑ l, τ l • A l := by
    intro τ
    refine ⟨?_, ?_⟩
    · rw [transpose_add, transpose_sum, hG₀s]
      simp only [transpose_smul, hAs]
    · rw [Matrix.mul_add, Matrix.mul_sum, hG₀]
      simp only [Matrix.mul_smul, hA]
  have htconv : Convex ℝ t := by
    rintro _ ⟨τ₁, rfl⟩ _ ⟨τ₂, rfl⟩ a b - - hab
    refine ⟨fun l ↦ a * τ₁ l + b * τ₂ l, ?_⟩
    obtain rfl : b = 1 - a := by linarith
    simp only [smul_add, Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib]
    module
  have hdisj : Disjoint s t := by
    rw [Set.disjoint_left]
    rintro G ⟨ε, hε, hG⟩ ⟨τ, rfl⟩
    apply hno τ
    intro x
    obtain ⟨hGs, hGP⟩ := hsupp τ
    have h := hG (P *ᵥ x)
    have hN : P * (1 - P) * P = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, hP, sub_mul, hP, sub_self]
    rw [quad_sub, quad_add, quad_proj_supported hPs hGs hGP, quad_mulVec, hPs, hN, quad_smul,
      quad_mulVec, hPs, hP, hP] at h
    simp only [zero_mulVec, dotProduct_zero, add_zero] at h
    have := mul_nonneg hε.le (dot_self_nonneg (P *ᵥ x))
    linarith
  obtain ⟨f, u, hfs, hft⟩ :=
    geometric_hahn_banach_open (convex_sepSet P c) (isOpen_sepSet P c) htconv hdisj
  set F : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ f (single i j 1)
  have hf : ∀ G, f G = frob G F := clm_eq_frob f
  have hG₀t : G₀ ∈ t := ⟨0, by simp⟩
  -- `f` vanishes on the directions
  have hfA : ∀ l, f (A l) = 0 := by
    intro l
    by_contra hne
    set lam : ℝ := (u - f G₀ - 1) / f (A l)
    have hmem : G₀ + lam • A l ∈ t := ⟨Pi.single l lam, by
      congr 1
      rw [Finset.sum_eq_single l (fun l' _ hl' ↦ by rw [Pi.single_eq_of_ne hl', zero_smul])
        (by simp), Pi.single_eq_same]⟩
    have := hft _ hmem
    have hlam : lam * f (A l) = u - f G₀ - 1 := div_mul_cancel₀ _ hne
    simp only [map_add, map_smul, smul_eq_mul] at this
    linarith
  -- `(c + 1) P ∈ s`, and `s` is stable under adding `x xᵀ`
  have hone : ∀ G, (∀ y, y ⬝ᵥ y ≤ y ⬝ᵥ ((G + (1 - P) - c • P) *ᵥ y)) → G ∈ s :=
    fun G h ↦ ⟨1, one_pos, fun y ↦ by rw [one_mul]; exact h y⟩
  have hcP : (c + 1) • P ∈ s := hone _ fun y ↦ by
    rw [show (c + 1) • P + (1 - P) - c • P = 1 by rw [add_smul, one_smul]; abel, quad_one]
  have hfxx : ∀ x, f (vecMulVec x x) ≤ 0 := by
    intro x
    by_contra hpos
    push Not at hpos
    set lam : ℝ := (u - f ((c + 1) • P) + 1) / f (vecMulVec x x)
    have hlam : 0 ≤ lam := by
      have := hfs _ hcP
      exact div_nonneg (by linarith) hpos.le
    have hmem : (c + 1) • P + lam • vecMulVec x x ∈ s := hone _ fun y ↦ by
      rw [show (c + 1) • P + lam • vecMulVec x x + (1 - P) - c • P =
          1 + lam • vecMulVec x x by rw [add_smul, one_smul]; abel, quad_add, quad_one, quad_smul,
        quad_vecMulVec]
      have := mul_nonneg hlam (mul_self_nonneg (x ⬝ᵥ y))
      linarith
    have := hfs _ hmem
    have hlam' : lam * f (vecMulVec x x) = u - f ((c + 1) • P) + 1 := div_mul_cancel₀ _ hpos.ne'
    simp only [map_add, map_smul, smul_eq_mul] at this hlam'
    linarith
  -- the separator before normalization
  set Fs : Matrix (Fin m) (Fin m) ℝ := (1 / 2 : ℝ) • (F + Fᵀ)
  set Y₀ : Matrix (Fin m) (Fin m) ℝ := -(P * Fs * P)
  have hFs : Fsᵀ = Fs := by
    simp only [Fs, transpose_smul, transpose_add, transpose_transpose, add_comm]
  have hY₀s : Y₀ᵀ = Y₀ := by
    simp only [Y₀, transpose_neg, transpose_mul, hPs, hFs, Matrix.mul_assoc]
  have hY₀P : P * Y₀ = Y₀ := by
    simp only [Y₀, Matrix.mul_neg, ← Matrix.mul_assoc, hP]
  have hquadF : ∀ z, z ⬝ᵥ (Fs *ᵥ z) = f (vecMulVec z z) := by
    intro z
    rw [hf, frob_comm, frob_vecMulVec, quad_smul, quad_add]
    have : z ⬝ᵥ (Fᵀ *ᵥ z) = z ⬝ᵥ (F *ᵥ z) := by
      rw [← dot_mulVec_left, dotProduct_comm]
    rw [this]; ring
  have hY₀psd : ∀ x, 0 ≤ x ⬝ᵥ (Y₀ *ᵥ x) := by
    intro x
    have := hfxx (P *ᵥ x)
    rw [← hquadF, quad_mulVec, hPs] at this
    simp only [Y₀, neg_mulVec, dotProduct_neg]
    linarith
  have hfrobY₀ : ∀ H, Hᵀ = H → P * H = H → frob Y₀ H = -f H := by
    intro H hHs hH
    have hFsH : frob Fs H = frob F H := by
      simp only [Fs]
      rw [frob_smul_left, frob_add_left, ← frob_transpose Fᵀ H, transpose_transpose, hHs]
      ring
    simp only [Y₀]
    rw [show -(P * Fs * P) = (-1 : ℝ) • (P * Fs * P) by rw [neg_one_smul], frob_smul_left,
      frob_proj hPs, proj_mul_mul_proj hPs hHs hH, hFsH, frob_comm, ← hf]
    ring
  have hY₀A : ∀ l, frob Y₀ (A l) = 0 := fun l ↦ by
    rw [hfrobY₀ _ (hAs l) (hA l), hfA, neg_zero]
  have hY₀G₀ : frob Y₀ G₀ = -f G₀ := hfrobY₀ _ hG₀s hG₀
  have hY₀tr : Y₀.trace = -f P := by
    rw [← trace_eq_frob_proj hPs hY₀s hY₀P, hfrobY₀ _ hPs hP]
  -- `tr Y₀ > 0`
  set C : ℝ := ∑ i, ∑ j, |G₀ i j|
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have hfP : f P < 0 := by
    have hmem : G₀ + (c + C + 1) • P ∈ s := hone _ fun y ↦ by
      rw [show G₀ + (c + C + 1) • P + (1 - P) - c • P = G₀ + (C • P + 1) by
          rw [add_smul, add_smul, one_smul]; abel,
        quad_add, quad_add, quad_smul, quad_one, ← quad_proj_supported hPs hG₀s hG₀,
        quad_proj hPs hP]
      have := neg_quad_le G₀ (P *ᵥ y)
      linarith
    have h1 := hfs _ hmem
    have h2 := hft _ hG₀t
    rw [map_add, map_smul, smul_eq_mul] at h1
    have hpos : 0 < c + C + 1 := by linarith
    by_contra hge
    push Not at hge
    nlinarith
  -- `⟨Y₀, G₀⟩ ≤ c tr Y₀`
  have hcfP : c * f P ≤ f G₀ := by
    have hτ : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → (c + τ) * f P < f G₀ := by
      intro τ hτ hτ1
      have hmem : (c + τ) • P ∈ s := ⟨τ, hτ, fun y ↦ by
        rw [show (c + τ) • P + (1 - P) - c • P = 1 - (1 - τ) • P by
            rw [add_smul, sub_smul, one_smul]; abel,
          quad_sub, quad_one, quad_smul]
        have := quad_proj_le hPs hP y
        have := quad_proj_nonneg hPs hP y
        nlinarith⟩
      have := hfs _ hmem
      rw [map_smul, smul_eq_mul] at this
      linarith [hft _ hG₀t]
    by_contra hlt
    push Not at hlt
    set τ : ℝ := min 1 ((c * f P - f G₀) / (-f P))
    have hτpos : 0 < τ := lt_min one_pos (div_pos (by linarith) (by linarith))
    have hτ1 : τ ≤ 1 := min_le_left _ _
    have hτle : τ * (-f P) ≤ c * f P - f G₀ := by
      have := min_le_right 1 ((c * f P - f G₀) / (-f P))
      rwa [le_div_iff₀ (by linarith)] at this
    have := hτ τ hτpos hτ1
    nlinarith
  -- normalize
  have htr : 0 < Y₀.trace := by rw [hY₀tr]; linarith
  refine ⟨Y₀.trace⁻¹ • Y₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [transpose_smul, hY₀s]
  · rw [Matrix.mul_smul, hY₀P]
  · intro x
    rw [quad_smul]
    exact mul_nonneg (inv_nonneg.mpr htr.le) (hY₀psd x)
  · intro l; rw [frob_smul_left, hY₀A, mul_zero]
  · rw [trace_smul, smul_eq_mul, inv_mul_cancel₀ htr.ne']
  · rw [frob_smul_left, hY₀G₀, inv_mul_le_iff₀ htr, hY₀tr]
    linarith

end Turnpike.Restrict
