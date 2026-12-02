module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Quadratic forms, dual ellipsoids and the central cut

Real symmetric matrices are compared through their quadratic forms `qf A u = uᵀ A u`, and an
ellipsoid is described dually, without inverses:
`Ell c A = {x | ∀ u, (uᵀ (x - c))² ≤ uᵀ A u}` (for positive definite `A` this is
`{x | (x - c)ᵀ A⁻¹ (x - c) ≤ 1}`). In this form an inflation of `A` enlarges the ellipsoid, a
small move of the center is absorbed by an inflation, and a ball of radius `ρ` inside `Ell c A`
forces `qf A u ≥ ρ² |u|²` (average the constraint at the two points `x ± ρ' u / |u|`).

The central cut along `g` replaces `A` by `κ (A - β (A g)(A g)ᵀ / gᵀ A g)` and moves the center by
`-τ A g / √(gᵀ A g)`, with the constants `τ = 1/(D+1)`, `β = 2/(D+1)`, `κ = D²/(D²-1)` of the
classical method in dimension `D > 1`. The containment of the half ellipsoid
(`mem_ell_cut`) reduces, after fixing a direction `u`, to an inequality between four reals
(`cut_scalar`): the constraint along `u + t g` for every `t` bounds the component of the point
orthogonal to `g` (a discriminant), and a two-term Cauchy–Schwarz inequality with the weights of
the new semi-axes concludes. The containment is dimension free, so any `D > 1` may be used.

The cut is monotone in the Loewner order (`qf_cutM_mono`): `uᵀ cut(A) u` is
`(1 - β) uᵀ A u + β min_t (u - t g)ᵀ A (u - t g)`. Its determinant is `(1 - β) det A`
(`det_cutM`, matrix determinant lemma). Finally `det_ge_of_qf_ge`: a symmetric matrix with
`qf A u ≥ c |u|²` has determinant at least `c^d` (its eigenvalues are at least `c`).
-/

@[expose] public section

namespace Background.Ellipsoid

open Matrix

variable {d : ℕ}

/-- The quadratic form `uᵀ A u`. -/
def qf (A : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) : ℝ := u ⬝ᵥ (A *ᵥ u)

/-- The dual description of the ellipsoid with center `c` and matrix `A`. -/
def Ell (c : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) : Set (Fin d → ℝ) :=
  {x | ∀ u, (u ⬝ᵥ (x - c)) ^ 2 ≤ qf A u}

theorem dotProduct_mulVec_comm {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (u v : Fin d → ℝ) : u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hA.eq]

theorem qf_add_smul {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (u g : Fin d → ℝ) (t : ℝ) :
    qf A (u + t • g) = qf A u + 2 * t * (u ⬝ᵥ (A *ᵥ g)) + t ^ 2 * qf A g := by
  unfold qf
  rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_mulVec_comm hA g u]
  simp only [smul_eq_mul]
  ring

theorem qf_smul (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) (u : Fin d → ℝ) :
    qf (t • A) u = t * qf A u := by
  simp [qf, smul_mulVec, dotProduct_smul]

theorem qf_add (A B : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    qf (A + B) u = qf A u + qf B u := by
  simp [qf, add_mulVec, dotProduct_add]

theorem qf_sub (A B : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    qf (A - B) u = qf A u - qf B u := by
  simp [qf, sub_mulVec, dotProduct_sub]

theorem qf_one (u : Fin d → ℝ) : qf (1 : Matrix (Fin d) (Fin d) ℝ) u = u ⬝ᵥ u := by
  simp [qf]

theorem vecMulVec_mulVec_self (w u : Fin d → ℝ) : vecMulVec w w *ᵥ u = (u ⬝ᵥ w) • w := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem qf_vecMulVec (w u : Fin d → ℝ) : qf (vecMulVec w w) u = (u ⬝ᵥ w) ^ 2 := by
  rw [qf, vecMulVec_mulVec_self, dotProduct_smul, smul_eq_mul]
  ring

/-- **Cauchy–Schwarz** for a positive semidefinite symmetric form. -/
theorem sq_le_qf_mul_qf {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (hpsd : ∀ u, 0 ≤ qf A u)
    (u g : Fin d → ℝ) : (u ⬝ᵥ (A *ᵥ g)) ^ 2 ≤ qf A u * qf A g := by
  have h (t : ℝ) := hpsd (u + t • g)
  simp only [qf_add_smul hA] at h
  generalize u ⬝ᵥ (A *ᵥ g) = b at h ⊢
  rcases (hpsd g).lt_or_eq with hg | hg
  · have := h (-b / qf A g)
    field_simp at this
    nlinarith [hpsd u]
  · -- the form vanishes on `g`, so `b = 0`
    rw [← hg] at h ⊢
    have hb : b = 0 := by
      by_contra hb
      have := h (-(qf A u + 1) / (2 * b))
      have e : 2 * (-(qf A u + 1) / (2 * b)) * b = -(qf A u + 1) := by field_simp
      nlinarith
    simp [hb]

theorem dotProduct_self_eq_norm_sq (u : Fin d → ℝ) :
    u ⬝ᵥ u = ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [dotProduct, sq]

/-- The dot product with a vector of entries bounded by `q` is at most `q √d |u|`, squared. -/
theorem sq_dotProduct_le_of_abs_le {u e : Fin d → ℝ} {q : ℝ} (he : ∀ i, |e i| ≤ q) :
    (u ⬝ᵥ e) ^ 2 ≤ d * q ^ 2 * (u ⬝ᵥ u) := by
  have h1 : |u ⬝ᵥ e| ≤ ∑ i, |u i| * q := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)
  have h2 : (∑ i, |u i|) ^ 2 ≤ d * ∑ i, |u i| ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ |u i|)
  have h3 : (u ⬝ᵥ e) ^ 2 ≤ (∑ i, |u i| * q) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [← Finset.sum_mul] at h3
  have h4 : u ⬝ᵥ u = ∑ i, |u i| ^ 2 := by simp [dotProduct, sq]
  rw [h4]
  nlinarith [sq_nonneg q]

/-! ### The central cut -/

/-- The final step of the scalar cut: a two-term Cauchy–Schwarz inequality with the weights
`D²/(D+1)²` and `D²/(D²-1)` of the new semi-axes. -/
theorem cut_weights {D a s X V : ℝ} (hD : 1 < D) (hs : s ≤ 0) (hs' : -1 ≤ s) (hV : 0 ≤ V)
    (hdisc : X ^ 2 ≤ V * (1 - s ^ 2)) :
    (a * (s + 1 / (D + 1)) + X) ^ 2 ≤ D ^ 2 / (D + 1) ^ 2 * a ^ 2 + D ^ 2 / (D ^ 2 - 1) * V := by
  have hD1 : 0 < D + 1 := by linarith
  have hD2 : 0 < D ^ 2 - 1 := by nlinarith
  have hbr : D ^ 2 / (D + 1) ^ 2 * (D ^ 2 / (D ^ 2 - 1)) - (s + 1 / (D + 1)) ^ 2 *
      (D ^ 2 / (D ^ 2 - 1)) - (1 - s ^ 2) * (D ^ 2 / (D + 1) ^ 2) =
      -(2 * D ^ 2 / ((D + 1) * (D ^ 2 - 1))) * (s * (s + 1)) := by
    field_simp
    ring
  have hfac : D ^ 2 / (D + 1) ^ 2 - (s + 1 / (D + 1)) ^ 2 = ((D - 1) / (D + 1) - s) * (1 + s) := by
    field_simp
    ring
  have hc : 0 < 2 * D ^ 2 / ((D + 1) * (D ^ 2 - 1)) := by positivity
  have hκ : 0 < D ^ 2 / (D ^ 2 - 1) := by positivity
  have hα : 0 < D ^ 2 / (D + 1) ^ 2 := by positivity
  have hq : 0 < (D - 1) / (D + 1) := div_pos (by linarith) hD1
  generalize D ^ 2 / (D + 1) ^ 2 = α2 at *
  generalize D ^ 2 / (D ^ 2 - 1) = κ at *
  generalize s + 1 / (D + 1) = e at *
  generalize 2 * D ^ 2 / ((D + 1) * (D ^ 2 - 1)) = c at *
  generalize (D - 1) / (D + 1) = r at *
  have hbr' : 0 ≤ α2 * κ - e ^ 2 * κ - (1 - s ^ 2) * α2 := by
    rw [hbr]
    have : s * (s + 1) ≤ 0 := by nlinarith
    nlinarith
  have hkey : (α2 - e ^ 2) * (α2 * a ^ 2 + κ * V - (a * e + X) ^ 2) =
      ((α2 - e ^ 2) * a - e * X) ^ 2 + α2 * (V * (1 - s ^ 2) - X ^ 2) +
        V * (α2 * κ - e ^ 2 * κ - (1 - s ^ 2) * α2) := by ring
  rcases hs'.lt_or_eq with hs'' | hs''
  · have hpos : 0 < α2 - e ^ 2 := by
      rw [hfac]
      apply mul_pos <;> linarith
    have : 0 ≤ (α2 - e ^ 2) * (α2 * a ^ 2 + κ * V - (a * e + X) ^ 2) := by
      rw [hkey]
      have := mul_nonneg hV hbr'
      nlinarith [sq_nonneg ((α2 - e ^ 2) * a - e * X)]
    nlinarith
  · -- `s = -1`: there `X = 0` and `e² = α2`
    subst hs''
    have hX0 : X = 0 := by
      have : X ^ 2 ≤ 0 := by nlinarith
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg X))
    have he2 : e ^ 2 = α2 := by
      have : α2 - e ^ 2 = 0 := by rw [hfac]; ring
      linarith
    rw [hX0, add_zero, mul_pow, he2]
    nlinarith

/-- The scalar core of the central cut. In the coordinates where the ellipsoid is the unit ball
and the cut is `x₁ ≤ 0`: `P = uᵀ y`, `Q = |u|²`, `a = u₁`, `s = y₁`; the hypothesis is the
constraint of `Ell` along `u + t g`. -/
theorem cut_scalar {D P Q a s : ℝ} (hD : 1 < D) (hs : s ≤ 0) (hs1 : s ^ 2 ≤ 1)
    (h : ∀ t : ℝ, (P + t * s) ^ 2 ≤ Q + 2 * t * a + t ^ 2) :
    (P + a / (D + 1)) ^ 2 ≤ D ^ 2 / (D ^ 2 - 1) * (Q - 2 / (D + 1) * a ^ 2) := by
  have hXV : (P - a * s) ^ 2 ≤ Q - a ^ 2 := by
    have := h (-a)
    nlinarith
  -- the discriminant of the constraint along `u + t g`
  have hdisc : (P - a * s) ^ 2 ≤ (Q - a ^ 2) * (1 - s ^ 2) := by
    rcases hs1.lt_or_eq with hs1 | hs1
    · have hpos : 0 < 1 - s ^ 2 := by linarith
      have := h (-(a - P * s) / (1 - s ^ 2))
      have e : (P + -(a - P * s) / (1 - s ^ 2) * s) ^ 2 - (Q + 2 * (-(a - P * s) / (1 - s ^ 2)) *
          a + (-(a - P * s) / (1 - s ^ 2)) ^ 2) = ((1 - s ^ 2) * (P ^ 2 - Q) + (a - P * s) ^ 2) /
          (1 - s ^ 2) := by
        field_simp
        ring
      have h' : ((1 - s ^ 2) * (P ^ 2 - Q) + (a - P * s) ^ 2) / (1 - s ^ 2) ≤ 0 := by
        rw [← e]; linarith
      have h'' : (1 - s ^ 2) * (P ^ 2 - Q) + (a - P * s) ^ 2 ≤ 0 := by
        have := (div_le_iff₀ hpos).mp h'
        simpa using this
      nlinarith
    · -- `s² = 1`: the constraint is affine in `t`, so its slope vanishes and `P = a s`
      have hslope : a = P * s := by
        by_contra hne
        have hk : (a - P * s) ≠ 0 := sub_ne_zero.mpr hne
        have := h ((Q - P ^ 2 + 1) / (-2 * (a - P * s)))
        have e : 2 * ((Q - P ^ 2 + 1) / (-2 * (a - P * s))) * (a - P * s) =
            -(Q - P ^ 2 + 1) := by
          field_simp
        nlinarith
      have hX0 : P - a * s = 0 := by
        rw [hslope]
        linear_combination (-P) * hs1
      rw [hX0, hs1]
      simp
  have hD1 : 0 < D + 1 := by linarith
  have hD2 : 0 < D ^ 2 - 1 := by nlinarith
  have key := cut_weights (a := a) hD hs (by nlinarith) ((sq_nonneg _).trans hXV) hdisc
  have htarget : (P + a / (D + 1)) ^ 2 = (a * (s + 1 / (D + 1)) + (P - a * s)) ^ 2 := by ring
  have hrhs : D ^ 2 / (D ^ 2 - 1) * (Q - 2 / (D + 1) * a ^ 2) =
      D ^ 2 / (D + 1) ^ 2 * a ^ 2 + D ^ 2 / (D ^ 2 - 1) * (Q - a ^ 2) := by
    field_simp
    ring
  rw [htarget, hrhs]
  exact key

/-- The cut matrix `A - (β / gᵀ A g) (A g)(A g)ᵀ`. -/
noncomputable def cutM (β : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (g : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  A - (β / qf A g) • vecMulVec (A *ᵥ g) (A *ᵥ g)

theorem qf_cutM (β : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (g u : Fin d → ℝ) :
    qf (cutM β A g) u = qf A u - β / qf A g * (u ⬝ᵥ (A *ᵥ g)) ^ 2 := by
  rw [cutM, qf_sub, qf_smul, qf_vecMulVec]

theorem isSymm_cutM {β : ℝ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (g : Fin d → ℝ) :
    (cutM β A g).IsSymm := by
  unfold cutM
  refine hA.sub (IsSymm.smul ?_ _)
  ext i j
  simp [vecMulVec_apply, mul_comm]

/-- **The central cut.** A point of `Ell c A` on the kept side of the cut along `g` lies in the
new ellipsoid. -/
theorem mem_ell_cut {D : ℝ} (hD : 1 < D) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    {g c x : Fin d → ℝ} (hγ : 0 < qf A g) (hx : x ∈ Ell c A) (hcut : g ⬝ᵥ (x - c) ≤ 0) :
    x ∈ Ell (c - (1 / ((D + 1) * √(qf A g))) • (A *ᵥ g))
      ((D ^ 2 / (D ^ 2 - 1)) • cutM (2 / (D + 1)) A g) := by
  intro u
  set γ := qf A g with hγdef
  have hsq : 0 < √γ := Real.sqrt_pos.mpr hγ
  have hsq2 : √γ ^ 2 = γ := Real.sq_sqrt hγ.le
  set y := x - c
  set P := u ⬝ᵥ y
  set a := u ⬝ᵥ (A *ᵥ g) / √γ
  set s := g ⬝ᵥ y / √γ
  have hlhs : u ⬝ᵥ (x - (c - (1 / ((D + 1) * √γ)) • (A *ᵥ g))) = P + a / (D + 1) := by
    have : x - (c - (1 / ((D + 1) * √γ)) • (A *ᵥ g)) = y + (1 / ((D + 1) * √γ)) • (A *ᵥ g) := by
      simp only [y]; abel
    rw [this, dotProduct_add, dotProduct_smul, smul_eq_mul]
    simp only [a, P]
    field_simp
  have hrhs : qf ((D ^ 2 / (D ^ 2 - 1)) • cutM (2 / (D + 1)) A g) u =
      D ^ 2 / (D ^ 2 - 1) * (qf A u - 2 / (D + 1) * a ^ 2) := by
    rw [qf_smul, qf_cutM]
    simp only [a, div_pow, hsq2]
    ring
  rw [hlhs, hrhs]
  refine cut_scalar hD (div_nonpos_of_nonpos_of_nonneg hcut hsq.le) ?_ fun t ↦ ?_
  · have := hx g
    simp only [div_pow, hsq2]
    rw [div_le_one hγ]
    exact this
  · have := hx (u + (t / √γ) • g)
    rw [qf_add_smul hA, add_dotProduct, smul_dotProduct, smul_eq_mul] at this
    have e1 : u ⬝ᵥ (x - c) + t / √γ * g ⬝ᵥ (x - c) = P + t * s := by
      simp only [P, s, y]; field_simp
    have e2 : qf A u + 2 * (t / √γ) * u ⬝ᵥ (A *ᵥ g) + (t / √γ) ^ 2 * qf A g =
        qf A u + 2 * t * a + t ^ 2 := by
      have h1 : (t / √γ) ^ 2 * qf A g = t ^ 2 := by
        rw [div_pow, hsq2, ← hγdef]; field_simp
      rw [h1]
      simp only [a]
      ring
    rw [e1, e2] at this
    exact this

/-- Young's inequality in the form used for perturbations. -/
theorem sq_add_le_young {X Y ε : ℝ} (hε : 0 < ε) :
    (X + Y) ^ 2 ≤ (1 + ε) * X ^ 2 + (1 + 1 / ε) * Y ^ 2 := by
  have h : 0 ≤ (ε * X - Y) ^ 2 / ε := div_nonneg (sq_nonneg _) hε.le
  have e : (1 + ε) * X ^ 2 + (1 + 1 / ε) * Y ^ 2 - (X + Y) ^ 2 = (ε * X - Y) ^ 2 / ε := by
    field_simp
    ring
  linarith

/-- **Perturbation.** Moving the center by `δ₁`, small in the metric of `A`, and by `δ₂`, small
entrywise, is absorbed by a matrix `Y` dominating `(1 + ε)³ A + (1 + 1/ε) d q² I`. -/
theorem mem_ell_perturb {c x δ₁ δ₂ : Fin d → ℝ} {A Y : Matrix (Fin d) (Fin d) ℝ} {ε q : ℝ}
    (hε : 0 < ε) (hx : x ∈ Ell c A) (hpsd : ∀ u, 0 ≤ qf A u)
    (hδ₁ : ∀ u, (u ⬝ᵥ δ₁) ^ 2 ≤ ε ^ 2 * qf A u) (hδ₂ : ∀ i, |δ₂ i| ≤ q)
    (hY : ∀ u, (1 + ε) ^ 3 * qf A u + (1 + 1 / ε) * (d * q ^ 2 * (u ⬝ᵥ u)) ≤ qf Y u) :
    x ∈ Ell (c + δ₁ + δ₂) Y := by
  intro u
  have e : u ⬝ᵥ (x - (c + δ₁ + δ₂)) = (u ⬝ᵥ (x - c) + -(u ⬝ᵥ δ₁)) + -(u ⬝ᵥ δ₂) := by
    simp only [dotProduct_sub, dotProduct_add]; ring
  rw [e]
  have h1 := sq_add_le_young (X := u ⬝ᵥ (x - c) + -(u ⬝ᵥ δ₁)) (Y := -(u ⬝ᵥ δ₂)) hε
  have h2 := sq_add_le_young (X := u ⬝ᵥ (x - c)) (Y := -(u ⬝ᵥ δ₁)) hε
  have h3 := sq_dotProduct_le_of_abs_le (u := u) hδ₂
  have hS := hx u
  have hS0 := hpsd u
  have h4 := hδ₁ u
  have hY' := hY u
  rw [neg_sq] at h1 h2
  have h5 : (1 + 1 / ε) * (u ⬝ᵥ δ₁) ^ 2 ≤ (1 + 1 / ε) * (ε ^ 2 * qf A u) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  have h6 : (1 + 1 / ε) * (ε ^ 2 * qf A u) = (ε + ε ^ 2) * qf A u := by field_simp; ring
  have h7 : (1 + ε) * (u ⬝ᵥ (x - c) + -(u ⬝ᵥ δ₁)) ^ 2 ≤ (1 + ε) * ((1 + ε) ^ 2 * qf A u) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith
  have h8 : (1 + 1 / ε) * (u ⬝ᵥ δ₂) ^ 2 ≤ (1 + 1 / ε) * (d * q ^ 2 * (u ⬝ᵥ u)) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  nlinarith

/-- A matrix with entries bounded by `q` has quadratic form at most `d q |u|²` in size. -/
theorem abs_qf_le_of_abs_le {E : Matrix (Fin d) (Fin d) ℝ} {q : ℝ} (hE : ∀ i j, |E i j| ≤ q)
    (u : Fin d → ℝ) : |qf E u| ≤ d * q * (u ⬝ᵥ u) := by
  have h1 : |qf E u| ≤ ∑ i, ∑ j, |u i| * |u j| * q := by
    simp only [qf, dotProduct, mulVec, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_mul]
    calc |u i| * (|E i j| * |u j|) = (|u i| * |u j|) * |E i j| := by ring
      _ ≤ (|u i| * |u j|) * q := mul_le_mul_of_nonneg_left (hE i j) (by positivity)
  have hq : ∀ i j, |u i| * |u j| * q ≤ (u i ^ 2 + u j ^ 2) / 2 * q := by
    intro i j
    have hq0 : 0 ≤ q := (abs_nonneg _).trans (hE i j)
    refine mul_le_mul_of_nonneg_right ?_ hq0
    nlinarith [sq_nonneg (|u i| - |u j|), sq_abs (u i), sq_abs (u j)]
  have h2 : ∑ i, ∑ j, (u i ^ 2 + u j ^ 2) / 2 * q = d * q * (u ⬝ᵥ u) := by
    simp only [dotProduct, add_div, add_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.sum_div]
    simp only [sq]
    ring
  calc |qf E u| ≤ _ := h1
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hq i j
    _ = _ := h2

/-! ### Monotonicity and determinant of the cut -/

/-- `uᵀ A u - (uᵀ A g)² / gᵀ A g` is the minimum of the form along the line `u - t g`. -/
theorem qf_sub_le_qf_sub_smul {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) {g : Fin d → ℝ}
    (hγ : 0 < qf A g) (u : Fin d → ℝ) (t : ℝ) :
    qf A u - (u ⬝ᵥ (A *ᵥ g)) ^ 2 / qf A g ≤ qf A (u + (-t) • g) := by
  rw [qf_add_smul hA]
  have : 0 ≤ (t * qf A g - u ⬝ᵥ (A *ᵥ g)) ^ 2 / qf A g := div_nonneg (sq_nonneg _) hγ.le
  have e : (t * qf A g - u ⬝ᵥ (A *ᵥ g)) ^ 2 / qf A g =
      t ^ 2 * qf A g - 2 * t * (u ⬝ᵥ (A *ᵥ g)) + (u ⬝ᵥ (A *ᵥ g)) ^ 2 / qf A g := by
    field_simp
    ring
  nlinarith

theorem qf_eq_qf_sub_smul {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) {g : Fin d → ℝ}
    (hγ : 0 < qf A g) (u : Fin d → ℝ) :
    qf A (u + (-(u ⬝ᵥ (A *ᵥ g) / qf A g)) • g) = qf A u - (u ⬝ᵥ (A *ᵥ g)) ^ 2 / qf A g := by
  rw [qf_add_smul hA]
  field_simp
  ring

/-- **Monotonicity of the cut** in the Loewner order. -/
theorem qf_cutM_mono {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) {g : Fin d → ℝ} (hgA : 0 < qf A g) (hgB : 0 < qf B g)
    (hAB : ∀ u, qf A u ≤ qf B u) (u : Fin d → ℝ) : qf (cutM β A g) u ≤ qf (cutM β B g) u := by
  rw [qf_cutM, qf_cutM]
  have h1 := qf_sub_le_qf_sub_smul hA hgA u (u ⬝ᵥ (B *ᵥ g) / qf B g)
  have h2 := hAB (u + (-(u ⬝ᵥ (B *ᵥ g) / qf B g)) • g)
  rw [qf_eq_qf_sub_smul hB hgB] at h2
  have h3 := hAB u
  have e1 : qf A u - β / qf A g * (u ⬝ᵥ (A *ᵥ g)) ^ 2 =
      (1 - β) * qf A u + β * (qf A u - (u ⬝ᵥ (A *ᵥ g)) ^ 2 / qf A g) := by
    field_simp; ring
  have e2 : qf B u - β / qf B g * (u ⬝ᵥ (B *ᵥ g)) ^ 2 =
      (1 - β) * qf B u + β * (qf B u - (u ⬝ᵥ (B *ᵥ g)) ^ 2 / qf B g) := by
    field_simp; ring
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hβ1)
  have := mul_le_mul_of_nonneg_left (h1.trans h2) hβ0
  linarith

/-- The cut commutes with scaling. -/
theorem cutM_smul (β : ℝ) {m : ℝ} (hm : m ≠ 0) (B : Matrix (Fin d) (Fin d) ℝ) (g : Fin d → ℝ) :
    cutM β (m • B) g = m • cutM β B g := by
  unfold cutM
  rw [qf_smul, smul_mulVec, smul_sub]
  congr 1
  ext i j
  simp only [Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : qf B g = 0
  · simp [h]
  · field_simp

/-- **Matrix determinant lemma** for the cut: `det (cutM β B g) = (1 - β) det B`. -/
theorem det_cutM (β : ℝ) {B : Matrix (Fin d) (Fin d) ℝ} {g : Fin d → ℝ}
    (hγ : qf B g ≠ 0) : (cutM β B g).det = (1 - β) * B.det := by
  have e : cutM β B g = B * (1 + replicateCol Unit (-(β / qf B g) • g) *
      replicateRow Unit (B *ᵥ g)) := by
    rw [mul_add, mul_one, cutM, sub_eq_add_neg, ← vecMulVec_eq, mul_vecMulVec, mulVec_smul,
      ← neg_smul]
    congr 1
    ext i j
    simp only [Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, det_mul, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul]
  have : (B *ᵥ g) ⬝ᵥ g = qf B g := by rw [qf, dotProduct_comm]
  rw [this]
  field_simp
  ring

/-! ### Balls and determinants -/

/-- A symmetric matrix whose form is at least `c |u|²` has determinant at least `c^d`. -/
theorem pow_le_det_of_qf_ge {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u, c * (u ⬝ᵥ u) ≤ qf A u) : c ^ d ≤ A.det := by
  have hH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  rw [hH.det_eq_prod_eigenvalues]
  have hev : ∀ i, c ≤ hH.eigenvalues i := by
    intro i
    rw [hH.eigenvalues_eq]
    have hn := hH.eigenvectorBasis.orthonormal.1 i
    have h1 : ⇑(hH.eigenvectorBasis i) ⬝ᵥ ⇑(hH.eigenvectorBasis i) = 1 := by
      rw [dotProduct_self_eq_norm_sq, WithLp.toLp_ofLp, hn, one_pow]
    have := h ⇑(hH.eigenvectorBasis i)
    rw [h1, mul_one] at this
    simpa [qf] using this
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  calc c ^ d = ∏ _i : Fin d, c := by simp
    _ ≤ ∏ i, hH.eigenvalues i := Finset.prod_le_prod₀ (fun _ _ ↦ hc) fun i _ ↦ hev i

/-- **A ball inside an ellipsoid** of radius `ρ` forces `qf A u ≥ ρ² |u|²`. -/
theorem qf_ge_of_ball {c : Fin d → ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ y ∈ Metric.ball x ρ, ⇑y ∈ Ell c A) (u : Fin d → ℝ) :
    ρ ^ 2 * (u ⬝ᵥ u) ≤ qf A u := by
  set N := u ⬝ᵥ u
  set n := ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖
  have hN : N = n ^ 2 := dotProduct_self_eq_norm_sq u
  rcases (norm_nonneg (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))).lt_or_eq with hn | hn
  · -- the constraint at `x ± t u / |u|`, averaged
    have key : ∀ t, 0 < t → t < ρ → t ^ 2 * N ≤ qf A u := by
      intro t ht htρ
      have hpm : ∀ σ : ℝ, σ ^ 2 = 1 → (u ⬝ᵥ (⇑x - c) + σ * t * n) ^ 2 ≤ qf A u := by
        intro σ hσ
        have hy : x + (σ * t / n) • (WithLp.toLp 2 u) ∈ Metric.ball x ρ := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_div, abs_mul, abs_of_pos ht, abs_of_pos hn]
          have : |σ| = 1 := by
            have := sq_abs σ; rw [hσ] at this
            nlinarith [abs_nonneg σ]
          rw [this]
          field_simp
          exact htρ
        have := h _ hy u
        have e : u ⬝ᵥ (⇑(x + (σ * t / n) • WithLp.toLp 2 u) - c) =
            u ⬝ᵥ (⇑x - c) + σ * t * n := by
          have : ⇑(x + (σ * t / n) • WithLp.toLp 2 u) = ⇑x + (σ * t / n) • u := rfl
          rw [this, add_sub_right_comm, dotProduct_add, dotProduct_smul, smul_eq_mul]
          rw [show u ⬝ᵥ u = N from rfl, hN]
          field_simp
        rwa [e] at this
      have h1 := hpm 1 (by norm_num)
      have h2 := hpm (-1) (by norm_num)
      rw [hN]
      nlinarith
    by_contra hlt
    push Not at hlt
    have hQ : 0 ≤ qf A u := (mul_nonneg (sq_nonneg _) (by rw [hN]; positivity)).trans
      (key (ρ / 2) (by linarith) (by linarith))
    have hNpos : 0 < N := by rw [hN]; positivity
    set r := √(qf A u / N)
    have hr : r < ρ := by
      rw [Real.sqrt_lt' hρ, div_lt_iff₀ hNpos]
      linarith
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have := key ((r + ρ) / 2) (by linarith) (by linarith)
    have hr2 : r ^ 2 = qf A u / N := Real.sq_sqrt (div_nonneg hQ hNpos.le)
    have : r ^ 2 * N < ((r + ρ) / 2) ^ 2 * N := by
      apply mul_lt_mul_of_pos_right _ hNpos
      nlinarith
    rw [hr2, div_mul_cancel₀ _ hNpos.ne'] at this
    linarith
  · have hu : u = 0 := by
      have : (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)) = 0 := norm_eq_zero.mp hn.symm
      simpa using congrArg WithLp.ofLp this
    simp [hu, N, qf]

end Background.Ellipsoid
