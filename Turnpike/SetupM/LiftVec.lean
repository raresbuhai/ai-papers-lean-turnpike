module

public import Turnpike.SetupM.Realizing
public import Turnpike.Setup.LiftVec

/-!
# The lifted vector of a realizing polynomial with multiplicities (Lemma 4.1)

For a realizing polynomial `P = ∑ m_u x^u`, the vector `v_P = liftVec D P` is the coefficient
vector of `R(z, w) = P(z) P^#(w)`, now with nonnegative integer entries. For `G = v_P v_Pᵀ` every
coefficient formula factors into a product of two coefficients of products of polynomials, as
for sets (`Setup.sum_four_factor`):

* `N_G = R R^* = h(z) h(w)`, since `P P^# = h`;
* `J_G = (D_z R) R^* - R (D_z R^*) = b_P(z) h(w)`;
* `b_G = J_G(z, 0) = c_L b_P`, since `P^#(0) P(0) = m_L m_0 = c_L`; hence
  `c_L J_G = b_G(z) h(w)`;
* `tr G = |v_P|² = (∑ m_u²) (∑ (P^#)_v²) = sZero²`;
* `b_G = c_L b_P` is centered.

So `v_P v_Pᵀ ∈ 𝒜` (`inSliceM_liftVec`) with `b_{v_P v_Pᵀ} = c_L b_P` (`bGPoly_liftVecM`). The
computation is done over `ℤ` and transferred to `ℚ` by `inSliceM_map_iff_of_injective`.
-/

public section

namespace Turnpike.SetupM

open Polynomial Finset Matrix Setup Setup.IsRealizing

variable {D : List ℕ}

/-! ### Commuting with ring homomorphisms -/

variable {R : Type*} [CommRing R] {S : Type*} [CommRing S] (f : R →+* S)

/-- Membership in `𝒜` is preserved and reflected by injective ring homomorphisms. -/
theorem inSliceM_map_iff_of_injective (hf : Function.Injective f)
    (G : Matrix (Idx D) (Idx D) R) : InSliceM D (G.map f) ↔ InSliceM D G := by
  unfold InSliceM
  rw [isSymm_map_iff f hf, bGPoly_map_hom, isCentered_map_iff f hf, trace_map_hom]
  simp only [NG_map, JG_map, coeff_map]
  refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ (and_congr ?_ Iff.rfl)))
  · refine forall₂_congr fun a b ↦ ?_
    rw [show ((hPoly D).coeff a : S) * ((hPoly D).coeff b : S) =
      f (((hPoly D).coeff a : R) * ((hPoly D).coeff b : R)) by simp]
    exact hf.eq_iff
  · refine forall₂_congr fun a b ↦ ?_
    rw [show ((cL D : ℤ) : S) * f (JG D G a b) = f (((cL D : ℤ) : R) * JG D G a b) by simp,
      show f ((bGPoly D G).coeff a) * ((hPoly D).coeff b : S) =
        f ((bGPoly D G).coeff a * ((hPoly D).coeff b : R)) by simp]
    exact hf.eq_iff
  · rw [show ((sZero D : S)) ^ 2 = f ((sZero D : R) ^ 2) by simp]
    exact hf.eq_iff

/-- Membership in `𝒜` does not depend on whether a rational matrix is viewed over `ℚ` or `ℝ`. -/
theorem inSliceM_map_real_iff (G : Matrix (Idx D) (Idx D) ℚ) :
    InSliceM D (G.map (fun q : ℚ ↦ (q : ℝ))) ↔ InSliceM D G :=
  inSliceM_map_iff_of_injective (Rat.castHom ℝ) (Rat.castHom ℝ).injective G

/-- Scaling preserves centered polynomials. -/
theorem isCentered_C_mul {b : R[X]} (c : R) (hb : IsCentered D b) : IsCentered D (C c * b) := by
  obtain ⟨hsupp, hsym, h0, hL⟩ := hb
  refine ⟨fun a ha ↦ hsupp a fun h ↦ ha (by rw [coeff_C_mul, h, mul_zero]), fun a ha ↦ ?_, ?_, ?_⟩
  · rw [coeff_C_mul, coeff_C_mul, hsym a ha]
  · rw [coeff_C_mul, h0, mul_zero]
  · rw [coeff_C_mul, hL, mul_zero]

/-! ### Lemma 4.1 -/

namespace IsRealizingM

variable {P : ℤ[X]}

theorem NG_liftVec_int (hP : IsRealizingM D P) (a b : ℕ) :
    NG D (vecMulVec (liftVec D P : Idx D → ℤ) (liftVec D P)) a b =
      (hPoly D).coeff a * (hPoly D).coeff b := by
  have h := sum_idx_idx (D := D) fun u w s t ↦ if u + t = a ∧ w + s = b then
    P.coeff u * P.reverse.coeff w * (P.coeff s * P.reverse.coeff t) else 0
  simp only [NG, vecMulVec_liftVec_apply]
  rw [h]
  have key : ∀ u w s t : ℕ, (if u + t = a ∧ w + s = b then
      P.coeff u * P.reverse.coeff w * (P.coeff s * P.reverse.coeff t) else 0) =
      (if u + t = a then (1 : ℤ) * (P.coeff u * P.reverse.coeff t) else 0) *
        (if w + s = b then (1 : ℤ) * (P.reverse.coeff w * P.coeff s) else 0) := by
    intro u w s t
    by_cases h1 : u + t = a <;> by_cases h2 : w + s = b <;> simp only [h1, h2] <;> simp
    ring
  simp_rw [key]
  rw [sum_four_factor, ← coeff_mul_eq_sum_candSet (fun k ↦ mem_candSet_of_coeff_ne_zero hP)
    (fun k ↦ mem_candSet_of_coeff_reverse_ne_zero hP), ← coeff_mul_eq_sum_candSet
    (fun k ↦ mem_candSet_of_coeff_reverse_ne_zero hP) (fun k ↦ mem_candSet_of_coeff_ne_zero hP)]
  simp only [one_mul]
  rw [← coeff_mul, ← coeff_mul, mul_comm P.reverse P, hP.2.2.2.2]

theorem JG_liftVec_int (hP : IsRealizingM D P) (a b : ℕ) :
    JG D (vecMulVec (liftVec D P : Idx D → ℤ) (liftVec D P)) a b =
      (bPoly P).coeff a * (hPoly D).coeff b := by
  have h := sum_idx_idx (D := D) fun u w s t ↦ if u + t = a ∧ w + s = b then
    ((u : ℤ) - (t : ℤ)) * (P.coeff u * P.reverse.coeff w * (P.coeff s * P.reverse.coeff t))
    else 0
  simp only [JG, vecMulVec_liftVec_apply]
  rw [h]
  have key : ∀ u w s t : ℕ, (if u + t = a ∧ w + s = b then
      ((u : ℤ) - (t : ℤ)) * (P.coeff u * P.reverse.coeff w * (P.coeff s * P.reverse.coeff t))
      else 0) =
      (if u + t = a then ((u : ℤ) - (t : ℤ)) * (P.coeff u * P.reverse.coeff t) else 0) *
        (if w + s = b then (1 : ℤ) * (P.reverse.coeff w * P.coeff s) else 0) := by
    intro u w s t
    by_cases h1 : u + t = a <;> by_cases h2 : w + s = b <;> simp only [h1, h2] <;> simp
    ring
  simp_rw [key]
  rw [sum_four_factor, ← coeff_mul_eq_sum_candSet (fun k ↦ mem_candSet_of_coeff_ne_zero hP)
    (fun k ↦ mem_candSet_of_coeff_reverse_ne_zero hP), ← coeff_mul_eq_sum_candSet
    (fun k ↦ mem_candSet_of_coeff_reverse_ne_zero hP) (fun k ↦ mem_candSet_of_coeff_ne_zero hP)]
  simp only [one_mul]
  rw [← coeff_bPoly, ← coeff_mul, mul_comm P.reverse P, hP.2.2.2.2]

theorem bGPoly_liftVec_int (hP : IsRealizingM D P) :
    bGPoly D (vecMulVec (liftVec D P : Idx D → ℤ) (liftVec D P)) = C (cL D) * bPoly P := by
  ext a
  have h := sum_idx_idx (D := D) fun u w s t ↦ if w = 0 ∧ s = 0 ∧ u + t = a then
    ((u : ℤ) - (t : ℤ)) * (P.coeff u * P.reverse.coeff w * (P.coeff s * P.reverse.coeff t))
    else 0
  rw [coeff_bGPoly]
  simp only [vecMulVec_liftVec_apply]
  rw [h]
  have key : ∀ u w s t : ℕ, (if w = 0 ∧ s = 0 ∧ u + t = a then
      ((u : ℤ) - (t : ℤ)) * (P.coeff u * P.reverse.coeff w * (P.coeff s * P.reverse.coeff t))
      else 0) =
      (if u + t = a then ((u : ℤ) - (t : ℤ)) * (P.coeff u * P.reverse.coeff t) else 0) *
        (if s = 0 then (if w = 0 then P.reverse.coeff w * P.coeff s else 0) else 0) := by
    intro u w s t
    by_cases h1 : u + t = a <;> by_cases h2 : w = 0 <;> by_cases h3 : s = 0 <;>
      simp only [h1, h2, h3] <;> simp
    ring
  simp_rw [key]
  rw [sum_four_factor, ← coeff_mul_eq_sum_candSet (fun k ↦ mem_candSet_of_coeff_ne_zero hP)
    (fun k ↦ mem_candSet_of_coeff_reverse_ne_zero hP)]
  simp only [sum_ite_eq', zero_mem_candSet, ite_true]
  rw [← coeff_bPoly, coeff_reverse_of_le hP (Nat.zero_le _), Nat.sub_zero, coeff_C_mul,
    cL_eq hP]
  ring

theorem trace_liftVec_int (hP : IsRealizingM D P) :
    (vecMulVec (liftVec D P : Idx D → ℤ) (liftVec D P)).trace = (sZero D : ℤ) ^ 2 := by
  rw [Matrix.trace]
  simp only [Matrix.diag, vecMulVec_liftVec_apply]
  rw [sum_idx (fun u w ↦ P.coeff u * P.reverse.coeff w * (P.coeff u * P.reverse.coeff w))]
  have key : ∀ u w : ℕ, P.coeff u * P.reverse.coeff w * (P.coeff u * P.reverse.coeff w) =
      (P.coeff u * P.coeff u) * (P.reverse.coeff w * P.reverse.coeff w) := fun u w ↦ by ring
  simp_rw [key]
  rw [← sum_mul_sum, sum_sq hP, sum_sq_reverse hP, sq]

theorem inSliceM_liftVec_int (hP : IsRealizingM D P) :
    InSliceM D (vecMulVec (liftVec D P : Idx D → ℤ) (liftVec D P)) := by
  refine ⟨?_, fun a b ↦ ?_, fun a b ↦ ?_, ?_, ?_⟩
  · ext i j
    simp [vecMulVec_apply, mul_comm]
  · simpa using NG_liftVec_int hP a b
  · rw [bGPoly_liftVec_int hP, coeff_C_mul]
    simp only [Int.cast_id]
    rw [JG_liftVec_int hP a b]
    ring
  · simpa using trace_liftVec_int hP
  · rw [bGPoly_liftVec_int hP]
    exact isCentered_C_mul _ (isCentered_bPoly_int hP)

/-- **Lemma 4.1**: `v_P v_Pᵀ ∈ 𝒜`. -/
theorem inSliceM_liftVec (hP : IsRealizingM D P) :
    InSliceM D (vecMulVec (liftVec D P) (liftVec D P) : Matrix (Idx D) (Idx D) ℚ) := by
  rw [vecMulVec_liftVec_rat, inSliceM_map_iff_of_injective _ (RingHom.injective_int _)]
  exact inSliceM_liftVec_int hP

/-- **Lemma 4.1**: `b_{v_P v_Pᵀ} = c_L b_P`. -/
theorem bGPoly_liftVecM (hP : IsRealizingM D P) :
    bGPoly D (vecMulVec (liftVec D P) (liftVec D P) : Matrix (Idx D) (Idx D) ℚ) =
      C ((cL D : ℤ) : ℚ) * (bPoly P).map (Int.castRingHom ℚ) := by
  rw [vecMulVec_liftVec_rat, bGPoly_map_hom, bGPoly_liftVec_int hP, Polynomial.map_mul, map_C]
  rfl

end IsRealizingM

end Turnpike.SetupM
