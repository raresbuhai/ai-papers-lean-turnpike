module

public import Turnpike.DefsM
public import Turnpike.LiftM.Expand
public import Mathlib.Analysis.Matrix.Order

/-!
# Real residues from the semidefinite system, for multisets

Lemma 4.2 for the system `InSliceM` (`hasSimpleRealResidues_bGPolyM`, and
`hasSimpleRealResidues_of_inSliceM` without the assumption `L > 0`): for a real positive
semidefinite `G` in `InSliceM`, the differential `b_G / (x h) dx` has at most simple poles and real
residues at the roots of `h`.

The proof is the one for sets of points (residues scale by the positive real `c_L`). Write
`G = Bᵀ B` (`exists_gram_of_posSemidef`) and let `R_ℓ = ∑_i B_{ℓi} q_i`. On realizable inputs
`c_L = h(0) = P(0) · lead(P) > 0` (`cL_pos`), so every root `α` of `h` is nonzero. Let `e ≥ 1` be
its multiplicity and write `h = (x - α)^e h₁` with `h₁(α) ≠ 0`. In the coefficients of
`R_ℓ(α + s, ᾱ + t)` (`Turnpike.LiftM.Expand`), the identity `N_G = h(z) h(w)` makes every `R_ℓ`
vanish to total order `e` at `(α, ᾱ)`. The identity `c_L J_G = b_G(z) h(w)`, read at the shifted
point (`derivCoeff_cc_mul`), then gives `[s^k] b_G(α + s) · conj(h₁(α)) = 0` for `k < e - 1`, so
`(x - α)^{e - 1}` divides `b_G`, and `[s^{e - 1}] b_G(α + s) · conj(h₁(α)) = c_L α r` with `r`
real (`Turnpike.LiftM.Local`). Writing `b_G = (x - α)^{e - 1} b₁`, the residue is
`b₁(α) / (α h₁(α)) = c_L r / |h₁(α)|²`, which is real.

The trace condition and the centering of `b_G` are not needed, and neither is `L > 0`.
-/

public section

namespace Turnpike.LiftM

open Finset Polynomial ComplexConjugate Turnpike.Lift
open scoped MatrixOrder

/-- A real positive semidefinite matrix is a Gram matrix: `G_{ij} = ∑_ℓ B_{ℓi} B_{ℓj}`. -/
theorem exists_gram_of_posSemidef {n : Type*} [Fintype n] {G : Matrix n n ℝ}
    (hG : G.PosSemidef) : ∃ B : Matrix n n ℝ, ∀ i j, G i j = ∑ l, B l i * B l j := by
  classical
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hG.nonneg
  exact ⟨B, fun i j ↦ by simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply]⟩

/-- On realizable inputs `c_L = h(0) = P(0) · lead(P)` is positive. -/
theorem cL_pos {D : List ℕ} (hD : ∃ P, IsRealizingM D P) : 0 < cL D := by
  obtain ⟨P, hnn, h0, -, -, hP⟩ := hD
  have hP0 : P ≠ 0 := fun h ↦ by simp [h] at h0
  have hlc : 0 < P.leadingCoeff :=
    lt_of_le_of_ne (hnn _) (leadingCoeff_ne_zero.2 hP0).symm
  rw [cL, ← hP, mul_coeff_zero, coeff_zero_reverse]
  exact mul_pos h0 hlc

/-- Expanding `p = (x - α)^e q` at `α`: `p(α + s) = s^e q(α + s)`. -/
theorem taylor_eq_X_pow_mul {p q : ℂ[X]} {α : ℂ} {e : ℕ} (h : p = (X - C α) ^ e * q) :
    taylor α p = X ^ e * taylor α q := by
  subst h
  simp

/-- The coefficient `[s^e]` of `p(α + s)` for `p = (x - α)^e q` is `q(α)`. -/
theorem coeff_taylor_of_eq_mul {p q : ℂ[X]} {α : ℂ} {e : ℕ} (h : p = (X - C α) ^ e * q) :
    (taylor α p).coeff e = q.eval α := by
  rw [taylor_eq_X_pow_mul h, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, taylor_coeff_zero]

variable {D : List ℕ} {κ : Type*} [Fintype κ] {G : Matrix (Idx D) (Idx D) ℝ}
  {B : Matrix κ (Idx D) ℝ}

/-- The identity `c J_G = p(z) h(w)` at the shifted point, for a real constant `c` and a real
polynomial `p`. -/
theorem derivCoeff_cc_mul (hB : ∀ i j, G i j = ∑ l, B l i * B l j) {c : ℝ} {p : ℝ[X]}
    (hJ : ∀ a b, c * JG D G a b = p.coeff a * ((hPoly D).coeff b : ℝ)) (α : ℂ) (A B' : ℕ) :
    (c : ℂ) * derivCoeff (cc D B α) α A B' =
      (taylor α (p.map (algebraMap ℝ ℂ))).coeff A * (taylor (conj α) (hC D)).coeff B' := by
  set K := 2 * diam D + (hC D).natDegree + (p.map (algebraMap ℝ ℂ)).natDegree + 1
  have hK : (hC D).natDegree < K := by omega
  have hK' : (p.map (algebraMap ℝ ℂ)).natDegree < K := by omega
  rw [derivCoeff_cc_eq_sum hB, sum_pairs_eq_sum_range _ α A B' (by omega : 2 * diam D < K),
    coeff_taylor_eq_sum hK', coeff_taylor_eq_sum hK, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ ↦ ?_
  have := congrArg (fun x : ℝ ↦ (x : ℂ)) (hJ a b)
  simp only [JG, Complex.ofReal_sum, apply_ite (fun x : ℝ ↦ (x : ℂ)), Complex.ofReal_zero,
    Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_sub, Complex.ofReal_natCast] at this
  rw [← mul_assoc, this, hC, coeff_map, coeff_map]
  simp only [eq_intCast, Complex.coe_algebraMap]
  ring

/-- **Lemma 4.2 for multisets**, without the assumption `L > 0`: for every real positive
semidefinite `G` in `InSliceM`, the differential `b_G / (x h) dx` has at most simple poles and
real residues. -/
theorem hasSimpleRealResidues_of_inSliceM {D : List ℕ} (hD : ∃ P, IsRealizingM D P)
    {G : Matrix (Idx D) (Idx D) ℝ} (hG : InSliceM D G) (hpsd : G.PosSemidef) :
    HasSimpleRealResidues (hC D) ((bGPoly D G).map (algebraMap ℝ ℂ)) := by
  obtain ⟨B, hB⟩ := exists_gram_of_posSemidef hpsd
  have hcL := cL_pos hD
  have hcL' : ((cL D : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hcL.ne'
  have hJ : ∀ a b, ((cL D : ℝ)) * JG D G a b = (bGPoly D G).coeff a * ((hPoly D).coeff b : ℝ) :=
    hG.2.2.1
  have h0 : (hC D).coeff 0 = ((cL D : ℝ) : ℂ) := by simp [hC, coeff_map, cL]
  have hne : hC D ≠ 0 := fun h ↦ hcL' (by rw [← h0, h, coeff_zero])
  have hreal : ∀ a, conj ((hC D).coeff a) = (hC D).coeff a := fun a ↦ by simp [hC, coeff_map]
  intro α hα
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [IsRoot, ← coeff_zero_eq_eval_zero, h0] at hα
    exact hcL' hα
  set e := (hC D).rootMultiplicity α with he_def
  have he : 0 < e := (rootMultiplicity_pos hne).2 hα
  set h₁ := hC D /ₘ (X - C α) ^ e with hh₁
  have hfac : hC D = (X - C α) ^ e * h₁ := (pow_mul_divByMonic_rootMultiplicity_eq _ _).symm
  have hη : h₁.eval α ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero α hne
  have hH' : (taylor (conj α) (hC D)).coeff e = conj (h₁.eval α) := by
    rw [coeff_taylor_conj hreal, coeff_taylor_of_eq_mul hfac]
  -- Every `R_ℓ` vanishes to total order `e` at `(α, ᾱ)`.
  have hc := eq_zero_of_normCoeff (c := cc D B α) (e := e) fun d hd ↦ by
    rw [normCoeff_cc hB hG.2.1, taylor_eq_X_pow_mul hfac, coeff_X_pow_mul', ite_eq_right (by omega),
      zero_mul]
  -- The low Taylor coefficients of `b_G` at `α` vanish.
  have hblow : ∀ k, k + 1 < e →
      (taylor α ((bGPoly D G).map (algebraMap ℝ ℂ))).coeff k = 0 := fun k hk ↦ by
    have := congrArg (((cL D : ℝ) : ℂ) * ·) (derivCoeff_eq_zero hc α hk)
    simp only [mul_zero] at this
    rw [derivCoeff_cc_mul hB hJ, hH'] at this
    exact (mul_eq_zero.1 this).resolve_right ((_root_.map_ne_zero _).2 hη)
  have hdvd : (X - C α) ^ (e - 1) ∣ (bGPoly D G).map (algebraMap ℝ ℂ) := by
    have h1 : X ^ (e - 1) ∣ taylor α ((bGPoly D G).map (algebraMap ℝ ℂ)) :=
      X_pow_dvd_iff.2 fun d hd ↦ hblow d (by omega)
    have h2 := map_dvd (taylorAlgHom (-α)) h1
    simpa [taylor_taylor, sub_eq_add_neg] using h2
  refine ⟨hdvd, ?_⟩
  -- The residue.
  obtain ⟨b₁, hb₁⟩ := hdvd
  obtain ⟨r, hr⟩ := exists_derivCoeff_pred hc α he
  have hr' := congrArg (((cL D : ℝ) : ℂ) * ·) hr
  rw [derivCoeff_cc_mul hB hJ, hH', coeff_taylor_of_eq_mul hb₁] at hr'
  have hres : residue (hC D) ((bGPoly D G).map (algebraMap ℝ ℂ)) α =
      (((cL D : ℝ) * r / Complex.normSq (h₁.eval α) : ℝ) : ℂ) := by
    rw [residue, ← he_def, hb₁, mul_divByMonic_cancel_left _ ((monic_X_sub_C α).pow _), ← hh₁,
      Complex.ofReal_div, ← Complex.mul_conj, Complex.ofReal_mul,
      div_eq_div_iff (mul_ne_zero hα0 hη) (mul_ne_zero hη ((_root_.map_ne_zero _).2 hη))]
    linear_combination h₁.eval α * hr'
  rw [hres, Complex.ofReal_im]

-- The interface assumes `L > 0`, which the proof does not need.
set_option linter.unusedVariables false in
/-- **Lemma 4.2 for multisets.** For every real positive semidefinite `G` in `InSliceM`, the
differential `b_G / (x h) dx` has at most simple poles and real residues. -/
theorem hasSimpleRealResidues_bGPolyM {D : List ℕ} (hD : ∃ P, IsRealizingM D P)
    (hL : 0 < diam D) {G : Matrix (Idx D) (Idx D) ℝ} (hG : InSliceM D G) (hpsd : G.PosSemidef) :
    HasSimpleRealResidues (hC D) ((bGPoly D G).map (algebraMap ℝ ℂ)) :=
  hasSimpleRealResidues_of_inSliceM hD hG hpsd

end Turnpike.LiftM
