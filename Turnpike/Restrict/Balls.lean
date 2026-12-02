module

public import Turnpike.Restrict.Quad
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Positivity

/-!
# Balls in chart coordinates

The geometric estimates behind the two searches of Proposition 5.1, in the coordinates `t` of an
affine chart `G(t) = G₀ + ∑ t_l A_l` whose directions `A_l` are supported on the range of an
orthogonal projector `P`.

* A supported perturbation is controlled by the projector: `xᵀ (∑ u_l A_l) x ≥
  -r (∑_l ‖A_l‖₁) xᵀ P x` when `|u_l| ≤ r` (`quad_comb_ge`).
* **Primal inner ball** (`ball_subset_primal`): if `G(τ) ⪰ 2 a P`, then every `t` within `ρ` of
  `τ` has `G(t) ⪰ a P`, as soon as `ρ ∑_l ‖A_l‖₁ ≤ a`.
* **Dual inner ball** (`ball_subset_dual`): if `Y(σ) = (1 - γ) Y_s + (γ / d) P` with `Y_s ⪰ 0`
  and `⟨Y_s, G₀⟩ ≤ 2 a`, then every `s` within `ρ` of `σ` has `Y(s) ⪰ 0` and `⟨Y(s), G₀⟩ ≤ δ`,
  for the radius and constants of the paper (§5).
* **Outer balls** (`norm_le_of_abs_le`): coordinates bounded by `B` give `‖t‖ ≤ p B + 1`.
-/

public section

namespace Turnpike.Restrict

open Matrix

variable {m p : ℕ}

/-- The entrywise `ℓ¹` norm of a matrix. -/
theorem l1_nonneg (H : Matrix (Fin m) (Fin m) ℝ) : 0 ≤ ∑ i, ∑ j, |H i j| :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem abs_sub_apply_le (t s : EuclideanSpace ℝ (Fin p)) (l : Fin p) :
    |t l - s l| ≤ dist t s := by
  rw [dist_eq_norm]
  have := PiLp.norm_apply_le (t - s) l
  rwa [PiLp.sub_apply, Real.norm_eq_abs] at this

/-- Coordinates bounded by `B` give `‖t‖ ≤ p B + 1`. -/
theorem norm_le_of_abs_le (t : EuclideanSpace ℝ (Fin p)) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ l, |t l| ≤ B) : ‖t‖ ≤ p * B + 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
  have hs : ∑ i, ‖t.ofLp i‖ ^ 2 ≤ ∑ _i : Fin p, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hp : (p : ℝ) ≤ p * p := by exact_mod_cast Nat.le_mul_self p
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  nlinarith [mul_nonneg hp0 hB, mul_nonneg (mul_nonneg hp0 hp0) (sq_nonneg B)]

/-- A supported matrix is bounded below on the range of the projector. -/
theorem neg_l1_le_quad_supported {P H : Matrix (Fin m) (Fin m) ℝ} (hPs : Pᵀ = P) (hP : P * P = P)
    (hHs : Hᵀ = H) (hH : P * H = H) (x : Fin m → ℝ) :
    -((∑ i, ∑ j, |H i j|) * (x ⬝ᵥ (P *ᵥ x))) ≤ x ⬝ᵥ (H *ᵥ x) := by
  rw [← quad_proj_supported hPs hHs hH, quad_proj hPs hP]
  exact neg_quad_le H (P *ᵥ x)

theorem abs_quad_supported_le {P H : Matrix (Fin m) (Fin m) ℝ} (hPs : Pᵀ = P) (hP : P * P = P)
    (hHs : Hᵀ = H) (hH : P * H = H) (x : Fin m → ℝ) :
    |x ⬝ᵥ (H *ᵥ x)| ≤ (∑ i, ∑ j, |H i j|) * (x ⬝ᵥ (P *ᵥ x)) := by
  rw [← quad_proj_supported hPs hHs hH, quad_proj hPs hP]
  exact abs_quad_le H (P *ᵥ x)

/-- A combination of supported directions with bounded coefficients. -/
theorem quad_comb_ge {P : Matrix (Fin m) (Fin m) ℝ} {A : Fin p → Matrix (Fin m) (Fin m) ℝ}
    (hPs : Pᵀ = P) (hP : P * P = P) (hAs : ∀ l, (A l)ᵀ = A l) (hA : ∀ l, P * A l = A l)
    (u : Fin p → ℝ) {r : ℝ} (hu : ∀ l, |u l| ≤ r) (x : Fin m → ℝ) :
    -(r * (∑ l, ∑ i, ∑ j, |A l i j|) * (x ⬝ᵥ (P *ᵥ x))) ≤ x ⬝ᵥ ((∑ l, u l • A l) *ᵥ x) := by
  rw [quad_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  rw [quad_smul]
  have h1 := abs_quad_supported_le hPs hP (hAs l) (hA l) x
  have h2 := hu l
  have hq := quad_proj_nonneg hPs hP x
  have hS := l1_nonneg (A l)
  have h3 : |u l * x ⬝ᵥ (A l *ᵥ x)| ≤ r * ((∑ i, ∑ j, |A l i j|) * (x ⬝ᵥ (P *ᵥ x))) := by
    rw [abs_mul]
    exact mul_le_mul h2 h1 (abs_nonneg _) ((abs_nonneg _).trans h2)
  have := neg_abs_le (u l * x ⬝ᵥ (A l *ᵥ x))
  linarith

theorem abs_frob_le {H G : Matrix (Fin m) (Fin m) ℝ} {C : ℝ} (hG : ∀ i j, |G i j| ≤ C) :
    |frob H G| ≤ (∑ i, ∑ j, |H i j|) * C := by
  rw [frob, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hG i j) (abs_nonneg _)

theorem abs_le_l1 (G : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) : |G i j| ≤ ∑ i, ∑ j, |G i j| :=
  (Finset.single_le_sum (f := fun j ↦ |G i j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i ↦ ∑ j, |G i j|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))

/-- **Primal inner ball.** If `G(τ) ⪰ 2 a P`, a ball of radius `ρ` about `τ` stays above `a P`. -/
theorem ball_subset_primal {P G₀ : Matrix (Fin m) (Fin m) ℝ} {A : Fin p → Matrix (Fin m) (Fin m) ℝ}
    {a ρ : ℝ} (hPs : Pᵀ = P) (hP : P * P = P) (hAs : ∀ l, (A l)ᵀ = A l)
    (hA : ∀ l, P * A l = A l) (hρ : ρ * (∑ l, ∑ i, ∑ j, |A l i j|) ≤ a) (τ : Fin p → ℝ)
    (hτ : ∀ x, 2 * a * (x ⬝ᵥ (P *ᵥ x)) ≤ x ⬝ᵥ ((G₀ + ∑ l, τ l • A l) *ᵥ x)) :
    Metric.ball (WithLp.toLp 2 τ : EuclideanSpace ℝ (Fin p)) ρ ⊆
      {t | ∀ x, 0 ≤ x ⬝ᵥ ((G₀ + ∑ l, t l • A l - a • P) *ᵥ x)} := by
  intro t ht
  change ∀ x, 0 ≤ x ⬝ᵥ ((G₀ + ∑ l, t l • A l - a • P) *ᵥ x)
  intro x
  rw [Metric.mem_ball] at ht
  have hu : ∀ l, |t l - τ l| ≤ ρ := fun l ↦ by
    have := abs_sub_apply_le t (WithLp.toLp 2 τ) l
    simp only at this
    linarith
  have heq : G₀ + ∑ l, t l • A l - a • P =
      (G₀ + ∑ l, τ l • A l) + ∑ l, (t l - τ l) • A l - a • P := by
    simp only [sub_smul, Finset.sum_sub_distrib]; abel
  rw [heq, quad_sub, quad_add, quad_smul]
  have h1 := quad_comb_ge hPs hP hAs hA (fun l ↦ t l - τ l) hu x
  have h2 := hτ x
  have hq := quad_proj_nonneg hPs hP x
  nlinarith

/-- **Dual inner ball.** -/
theorem ball_subset_dual {P Y₀ G₀ Ys : Matrix (Fin m) (Fin m) ℝ}
    {B : Fin p → Matrix (Fin m) (Fin m) ℝ} {γ d δ a T ρ C : ℝ} (hPs : Pᵀ = P) (hP : P * P = P)
    (hBs : ∀ l, (B l)ᵀ = B l) (hB : ∀ l, P * B l = B l) (σ : Fin p → ℝ)
    (hσ : Y₀ + ∑ l, σ l • B l = (1 - γ) • Ys + (γ / d) • P) (hYs : ∀ x, 0 ≤ x ⬝ᵥ (Ys *ᵥ x))
    (hYG : frob Ys G₀ ≤ 2 * a) (hPG : frob P G₀ = T) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (ha : 0 ≤ a)
    (hC : ∀ i j, |G₀ i j| ≤ C) (hρ1 : ρ * (∑ l, ∑ i, ∑ j, |B l i j|) ≤ γ / d)
    (hρ2 : ρ * (∑ l, ∑ i, ∑ j, |B l i j|) * C ≤ δ / 4) (h2a : 2 * a ≤ δ / 4)
    (hT : γ / d * T ≤ δ / 8) (hδ : 0 < δ) :
    Metric.ball (WithLp.toLp 2 σ : EuclideanSpace ℝ (Fin p)) ρ ⊆
      {s | (∀ x, 0 ≤ x ⬝ᵥ ((Y₀ + ∑ l, s l • B l) *ᵥ x)) ∧ frob (Y₀ + ∑ l, s l • B l) G₀ ≤ δ} := by
  intro s hs
  rw [Metric.mem_ball] at hs
  have hu : ∀ l, |s l - σ l| ≤ ρ := fun l ↦ by
    have := abs_sub_apply_le s (WithLp.toLp 2 σ) l
    simp only at this
    linarith
  have heq : Y₀ + ∑ l, s l • B l = (1 - γ) • Ys + (γ / d) • P + ∑ l, (s l - σ l) • B l := by
    rw [← hσ]; simp only [sub_smul, Finset.sum_sub_distrib]; abel
  change (∀ x, 0 ≤ x ⬝ᵥ ((Y₀ + ∑ l, s l • B l) *ᵥ x)) ∧ frob (Y₀ + ∑ l, s l • B l) G₀ ≤ δ
  rw [heq]
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [quad_add, quad_add, quad_smul, quad_smul]
    have h1 := quad_comb_ge hPs hP hBs hB (fun l ↦ s l - σ l) hu x
    have hq := quad_proj_nonneg hPs hP x
    have h2 := mul_nonneg (sub_nonneg.2 hγ1) (hYs x)
    nlinarith
  · rw [frob_add_left, frob_add_left, frob_smul_left, frob_smul_left, hPG,
      frob_comm (∑ l, (s l - σ l) • B l) G₀, frob_sum]
    simp only [frob_smul]
    have hsum : |∑ l, (s l - σ l) * frob G₀ (B l)| ≤ ρ * (∑ l, ∑ i, ∑ j, |B l i j|) * C := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      rw [abs_mul, frob_comm]
      have := abs_frob_le (H := B l) hC
      nlinarith [abs_nonneg (s l - σ l), hu l, l1_nonneg (B l), abs_nonneg (frob (B l) G₀)]
    have h3 := le_abs_self (∑ l, (s l - σ l) * frob G₀ (B l))
    have h4 : (1 - γ) * frob Ys G₀ ≤ 2 * a := by
      nlinarith [mul_le_mul_of_nonneg_left hYG (sub_nonneg.2 hγ1)]
    linarith

end Turnpike.Restrict
