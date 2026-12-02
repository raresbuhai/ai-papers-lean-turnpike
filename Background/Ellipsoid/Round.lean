module

public import Background.Ellipsoid.Values

/-!
# One round of the method

`round_spec`: if the convex set `K` lies in the current ellipsoid and on the kept side of the
cut, and contains a ball of radius `ρ`, then it lies in the next (rounded) ellipsoid, whose
matrix is at most `μ` times the exact cut matrix `κ cutM β A g`, `μ = (1 + ε)³ + 3 d q / ρ²`,
`q = 2^{-p}`. The proof is the chain
`K ⊆ E(c', A') ⊆ E(c̃, Ã)`: the exact cut (`mem_ell_cut`, with the classical constants of
dimension `d + 1`), then the perturbation of the center by the error of the square root (small in
the metric of `A'`) and by the rounding (small entrywise), absorbed by the inflation and the added
multiple of the identity (`mem_ell_perturb`). The ball gives `A' ⪰ ρ² I`, which turns the
additive rounding error of the matrix into the factor `μ`.
-/

@[expose] public section

namespace Background.Ellipsoid.Impl

open Matrix

variable {d : ℕ}

theorem cutK_eq (hd : 1 ≤ d) :
    (cutK d : ℝ) = ((d : ℝ) + 1) ^ 2 / (((d : ℝ) + 1) ^ 2 - 1) := by
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [cutK]
  push_cast
  congr 1
  ring

theorem cutB_eq : (cutB d : ℝ) = 2 / (((d : ℝ) + 1) + 1) := by
  rw [cutB]; push_cast; ring_nf

theorem shift_eq : (shift d : ℝ) = 1 / (((d : ℝ) + 1) + 1) := by
  rw [shift]; push_cast; ring_nf

theorem eps_eq : (eps d : ℝ) = 1 / (16 * ((d : ℝ) + 1) * ((d : ℝ) + 2)) := by
  rw [eps]; push_cast; ring

theorem eps_pos : (0 : ℝ) < eps d := by rw [eps_eq]; positivity

theorem eps_le : (eps d : ℝ) ≤ 1 / 32 := by
  rw [eps_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (0 : ℝ) ≤ d := by positivity
  nlinarith

theorem infl_eq : (infl d : ℝ) = (1 + (eps d : ℝ)) ^ 3 := by
  rw [infl]; push_cast; rfl

/-- The real matrix of the exact cut. -/
noncomputable def cutR (A : Matrix (Fin d) (Fin d) ℝ) (g : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (cutK d : ℝ) • cutM (cutB d) A g

/-- The factor between the rounded and the exact matrix. -/
noncomputable def mu (d p : ℕ) (ρ : ℝ) : ℝ := (infl d : ℝ) + 3 * d * (1 / 2 ^ p) / ρ ^ 2

/-- **One round.** -/
theorem round_spec {p k : ℕ} (hd : 1 ≤ d) {z : List ℤ} {M : List (List ℤ)} {g : List ℚ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.ball x ρ ⊆ K) (hK : ∀ y ∈ K, ⇑y ∈ Ell (cR d p z) (AR d p M))
    (hsym : (AR d p M).IsSymm) (hcut : ∀ y ∈ K, gR d g ⬝ᵥ (⇑y - cR d p z) ≤ 0)
    (hγ : 0 < dotQ d g (mulVecG d p M g))
    (hp2 : (1 : ℝ) / 2 ^ p ≤ eps d / 2) (hk : (1 : ℝ) / 2 ^ k ≤ eps d) :
    (update d p k z M g).2.2 = none ∧
      (∀ y ∈ K, ⇑y ∈ Ell (cR d p (update d p k z M g).1) (AR d p (update d p k z M g).2.1)) ∧
      (AR d p (update d p k z M g).2.1).IsSymm ∧
      ∀ u, qf (AR d p (update d p k z M g).2.1) u ≤
        mu d p ρ * qf (cutR (AR d p M) (gR d g)) u := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set A := AR d p M with hAdef
  set G := gR d g with hGdef
  set wQ := mulVecG d p M g with hwQ
  set γQ := dotQ d g wQ with hγQ
  have hγR : ((γQ : ℚ) : ℝ) = qf A G := dotQ_mulVecG M g
  set γ := qf A G with hγdef
  have hγpos : 0 < γ := by rw [← hγR]; exact_mod_cast hγ
  set w := A *ᵥ G with hwdef
  have hw : ∀ i : Fin d, ((wQ.getD i 0 : ℚ) : ℝ) = w i := getD_mulVecG M g
  obtain ⟨hr0, hr1, hr2⟩ := sqrtApprox_spec k hγ
  set rQ := sqrtApprox k γQ with hrQ
  set r : ℝ := (rQ : ℝ) with hrdef
  have hr0' : 0 < r := by rw [hrdef]; exact_mod_cast hr0
  have hr1' : r ^ 2 ≤ γ := by rw [← hγR, hrdef]; exact_mod_cast hr1
  have hr2' : γ ≤ r ^ 2 * (1 + 1 / 2 ^ k) ^ 2 := by
    have := (Rat.cast_le (K := ℝ)).mpr hr2
    push_cast at this
    rw [← hγR, hrdef]
    exact this
  have hupd : update d p k z M g = (newCenter d p z wQ rQ, newMat d p M wQ γQ, none) := by
    simp only [update, ← hwQ, ← hγQ, ← hrQ, not_le.mpr hγ, ite_false]
  rw [hupd]
  set z' := newCenter d p z wQ rQ
  set Y := AR d p (newMat d p M wQ γQ) with hYdef
  -- the matrix `A` is positive semidefinite, by the ball
  have hdot : ∀ u : Fin d → ℝ, 0 ≤ u ⬝ᵥ u := fun u ↦ by
    rw [dotProduct_self_eq_norm_sq]; positivity
  have hApsd : ∀ u, 0 ≤ qf A u := fun u ↦
    (mul_nonneg (sq_nonneg ρ) (hdot u)).trans
      (qf_ge_of_ball hρ (fun y hy ↦ hK y (hball hy)) u)
  -- the exact cut
  set D : ℝ := (d : ℝ) + 1 with hDdef
  have hD : 1 < D := by linarith
  set A' := cutR A G with hA'def
  have hA'eq : A' = (D ^ 2 / (D ^ 2 - 1)) • cutM (2 / (D + 1)) A G := by
    rw [hA'def, cutR, cutK_eq hd, cutB_eq]
  set c' := cR d p z - (1 / ((D + 1) * √γ)) • w with hc'def
  have hK' : ∀ y ∈ K, ⇑y ∈ Ell c' A' := by
    intro y hy
    rw [hA'eq]
    exact mem_ell_cut hD hsym hγpos (hK y hy) (hcut y hy)
  have hA'lo : ∀ u, ρ ^ 2 * (u ⬝ᵥ u) ≤ qf A' u :=
    qf_ge_of_ball hρ fun y hy ↦ hK' y (hball hy)
  have hA'psd : ∀ u, 0 ≤ qf A' u := fun u ↦ (mul_nonneg (sq_nonneg ρ) (hdot u)).trans (hA'lo u)
  have hκpos : (0 : ℝ) < cutK d := by
    rw [cutK_eq hd]; exact div_pos (by positivity) (by nlinarith)
  have hA'w : ∀ u, (D / (D + 1)) ^ 2 * (u ⬝ᵥ w) ^ 2 / γ ≤ qf A' u := by
    intro u
    have hCS := sq_le_qf_mul_qf hsym hApsd u G
    have hq : qf A' u = (cutK d : ℝ) * (qf A u - cutB d / γ * (u ⬝ᵥ w) ^ 2) := by
      rw [hA'def, cutR, qf_smul, qf_cutM]
    rw [hq, cutK_eq hd, cutB_eq, ← hDdef]
    have hD2 : 0 < D ^ 2 - 1 := by nlinarith
    have hQ : (u ⬝ᵥ w) ^ 2 / γ ≤ qf A u := by rw [div_le_iff₀ hγpos]; exact hCS
    have e : (D / (D + 1)) ^ 2 * (u ⬝ᵥ w) ^ 2 / γ = D ^ 2 / (D ^ 2 - 1) *
        ((u ⬝ᵥ w) ^ 2 / γ - 2 / (D + 1) / γ * (u ⬝ᵥ w) ^ 2) := by
      field_simp
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  -- the center with the approximate square root
  set c'' := cR d p z - ((shift d : ℝ) / r) • w with hc''def
  set δ₁ := c'' - c' with hδ₁def
  set δ₂ := cR d p z' - c'' with hδ₂def
  have hsqrt1 : r ≤ √γ := Real.le_sqrt_of_sq_le hr1'
  have hsqrt2 : √γ ≤ r * (1 + 1 / 2 ^ k) := by
    rw [Real.sqrt_le_left (by positivity)]
    calc γ ≤ r ^ 2 * (1 + 1 / 2 ^ k) ^ 2 := hr2'
      _ = (r * (1 + 1 / 2 ^ k)) ^ 2 := by ring
  have hε := (eps_pos (d := d))
  have hδ₁ : ∀ u, (u ⬝ᵥ δ₁) ^ 2 ≤ (eps d : ℝ) ^ 2 * qf A' u := by
    intro u
    have hsγ : 0 < √γ := Real.sqrt_pos.mpr hγpos
    have e : u ⬝ᵥ δ₁ = (1 / (D + 1)) * (1 / √γ) * (1 - √γ / r) * (u ⬝ᵥ w) := by
      rw [hδ₁def, hc''def, hc'def, shift_eq, ← hDdef]
      simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_sub_sub_cancel_left]
      field_simp
    have h1 : (1 - √γ / r) ^ 2 ≤ (eps d : ℝ) ^ 2 * D ^ 2 := by
      have a1 : 1 ≤ √γ / r := by rw [le_div_iff₀ hr0']; linarith
      have a2 : √γ / r ≤ 1 + 1 / 2 ^ k := by rw [div_le_iff₀ hr0']; linarith
      have a3 : (eps d : ℝ) ≤ eps d * D := le_mul_of_one_le_right hε.le hD.le
      have : (1 - √γ / r) ^ 2 ≤ (eps d * D) ^ 2 := by
        rw [← sq_abs, abs_of_nonpos (by linarith)]
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      linarith [mul_pow (eps d : ℝ) D 2]
    have h2 := hA'w u
    rw [e]
    calc (1 / (D + 1) * (1 / √γ) * (1 - √γ / r) * (u ⬝ᵥ w)) ^ 2
        = (1 - √γ / r) ^ 2 * ((u ⬝ᵥ w) ^ 2 / γ / (D + 1) ^ 2) := by
          have : (1 / √γ) ^ 2 = 1 / γ := by rw [div_pow, one_pow, Real.sq_sqrt hγpos.le]
          rw [mul_pow, mul_pow, mul_pow, this]; field_simp
      _ ≤ (eps d : ℝ) ^ 2 * D ^ 2 * ((u ⬝ᵥ w) ^ 2 / γ / (D + 1) ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (eps d : ℝ) ^ 2 * ((D / (D + 1)) ^ 2 * (u ⬝ᵥ w) ^ 2 / γ) := by
          field_simp
      _ ≤ (eps d : ℝ) ^ 2 * qf A' u := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have hδ₂ : ∀ i, |δ₂ i| ≤ 1 / 2 ^ p := by
    intro i
    have e : c'' i = ((((z.getD i 0 : ℚ) / 2 ^ p - shift d * wQ.getD i 0 / rQ : ℚ)) : ℝ) := by
      rw [hc''def]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cR]
      push_cast
      rw [hw i]
      ring
    simp only [hδ₂def, Pi.sub_apply, z', cR_newCenter, e]
    exact abs_floor_div_pow_sub_le _ p
  -- the rounded matrix
  set σ : ℝ := 2 * d / 2 ^ p with hσdef
  set E := Y - (infl d : ℝ) • A' - σ • (1 : Matrix (Fin d) (Fin d) ℝ) with hEdef
  have hE : ∀ i j, |E i j| ≤ 1 / 2 ^ p := by
    intro i j
    have hZ : ((infl d * cutK d * ((entry M i j : ℚ) / 2 ^ p - cutB d * (wQ.getD i 0 *
        wQ.getD j 0) / γQ) : ℚ) : ℝ) = (infl d : ℝ) * A' i j := by
      rw [hA'def, cutR, cutM]
      simp only [Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply, smul_eq_mul]
      push_cast
      rw [hw i, hw j, hγR]
      simp only [hAdef, AR_apply]
      ring
    have : E i j = ((⌊infl d * cutK d * ((entry M i j : ℚ) / 2 ^ p - cutB d * (wQ.getD i 0 *
        wQ.getD j 0) / γQ) * 2 ^ p⌋ : ℤ) : ℝ) / 2 ^ p - ((infl d * cutK d * ((entry M i j : ℚ) /
        2 ^ p - cutB d * (wQ.getD i 0 * wQ.getD j 0) / γQ) : ℚ) : ℝ) := by
      rw [hZ, hEdef]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hYdef,
        AR_newMat, hσdef]
      split_ifs <;> ring
    rw [this]
    exact abs_floor_div_pow_sub_le _ p
  have hYq : ∀ u, qf Y u = (infl d : ℝ) * qf A' u + qf E u + σ * (u ⬝ᵥ u) := by
    intro u
    have : Y = (infl d : ℝ) • A' + E + σ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [hEdef]; abel
    rw [this, qf_add, qf_add, qf_smul, qf_smul, qf_one]
  have hEq : ∀ u, |qf E u| ≤ d * (1 / 2 ^ p) * (u ⬝ᵥ u) := abs_qf_le_of_abs_le hE
  have hq0 : (0 : ℝ) < 1 / 2 ^ p := by positivity
  refine ⟨rfl, ?_, isSymm_AR_newMat hsym _ _, ?_⟩
  · intro y hy
    have hc : cR d p z' = c' + δ₁ + δ₂ := by
      rw [hδ₂def, hδ₁def]; abel
    rw [hc]
    refine mem_ell_perturb hε (hK' y hy) hA'psd hδ₁ hδ₂ fun u ↦ ?_
    rw [hYq, ← infl_eq]
    have h1 := (abs_le.mp (hEq u)).1
    have h2 : (1 + 1 / (eps d : ℝ)) * (1 / 2 ^ p) ≤ 1 := by
      have : (1 + 1 / (eps d : ℝ)) * (eps d / 2) = (eps d + 1) / 2 := by field_simp
      have h3 : (1 + 1 / (eps d : ℝ)) * (1 / 2 ^ p) ≤ (1 + 1 / (eps d : ℝ)) * (eps d / 2) :=
        mul_le_mul_of_nonneg_left hp2 (by positivity)
      linarith [eps_le (d := d)]
    have h4 : (1 + 1 / (eps d : ℝ)) * (d * (1 / 2 ^ p) ^ 2 * (u ⬝ᵥ u)) ≤
        d * (1 / 2 ^ p) * (u ⬝ᵥ u) := by
      have := mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg (by positivity) hq0.le)
        (hdot u))
      nlinarith
    have h5 : σ * (u ⬝ᵥ u) = 2 * (d * (1 / 2 ^ p) * (u ⬝ᵥ u)) := by rw [hσdef]; ring
    linarith
  · intro u
    rw [hYq, mu]
    have h1 := (abs_le.mp (hEq u)).2
    have h5 : σ * (u ⬝ᵥ u) = 2 * (d * (1 / 2 ^ p) * (u ⬝ᵥ u)) := by rw [hσdef]; ring
    have h6 : 3 * d * (1 / 2 ^ p) * (u ⬝ᵥ u) ≤ 3 * d * (1 / 2 ^ p) / ρ ^ 2 * qf A' u := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left (hA'lo u) (by positivity : (0 : ℝ) ≤ 3 * d * (1 / 2 ^ p))
      linarith
    nlinarith

end Background.Ellipsoid.Impl
