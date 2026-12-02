module

public import Turnpike.Setup.Bridge

/-!
# The lifted vector of a realizing polynomial (Lemma 4.1, second part)

For a realizing polynomial `P`, the vector `v_P = liftVec D P` is the coefficient vector of
`R(z, w) = P(z) P^#(w)` on the monomials `z^u w^v`, `(u, v) ∈ C × C` (the sites of `P` and of
`P^#` lie in `C`). For `G = v_P v_Pᵀ` every coefficient formula factors into a product of two
coefficients of products of polynomials (`sum_four_factor`):

* `N_G = R R^* = h(z) h(w)`, since `P P^# = h`;
* `J_G = (D_z R) R^* - R (D_z R^*) = b_P(z) h(w)`;
* `b_G = J_G(z, 0) = b_P`, since the constant terms of `P` and `P^#` are `1`;
* `tr G = |v_P|² = (∑ P_u) (∑ P^#_v) = n²`;

so `v_P v_Pᵀ ∈ 𝒜` (`inSlice_liftVec`) with `b_{v_P v_Pᵀ} = b_P` (`bGPoly_liftVec`). The computation
is done over `ℤ` and transferred to `ℚ` by `inSlice_map_iff_of_injective`: every condition of `𝒜`
and the polynomial `b_G` commute with injective ring homomorphisms (in particular `ℚ → ℝ`:
`inSlice_map_real_iff`, `bGPoly_map_real`).
-/

public section

namespace Turnpike.Setup

open Polynomial Finset Matrix

variable {D : List ℕ}

/-! ### Sums over the index set -/

theorem sum_idx {M : Type*} [AddCommMonoid M] (F : ℕ → ℕ → M) :
    ∑ i : Idx D, F i.1 i.2 = ∑ u ∈ candSet D, ∑ w ∈ candSet D, F u w := by
  rw [Fintype.sum_prod_type, ← sum_coe_sort (candSet D)]
  exact sum_congr rfl fun u _ ↦ sum_coe_sort (candSet D) (F u)

theorem sum_idx_idx {M : Type*} [AddCommMonoid M] (F : ℕ → ℕ → ℕ → ℕ → M) :
    ∑ i : Idx D, ∑ j : Idx D, F i.1 i.2 j.1 j.2 =
      ∑ u ∈ candSet D, ∑ w ∈ candSet D, ∑ s ∈ candSet D, ∑ t ∈ candSet D, F u w s t := by
  rw [sum_idx (fun u w ↦ ∑ j : Idx D, F u w j.1 j.2)]
  exact sum_congr rfl fun u _ ↦ sum_congr rfl fun w _ ↦ sum_idx (F u w)

/-- A fourfold sum of products, factored. -/
theorem sum_four_factor {R : Type*} [CommSemiring R] (S : Finset ℕ) (A B : ℕ → ℕ → R) :
    ∑ u ∈ S, ∑ w ∈ S, ∑ s ∈ S, ∑ t ∈ S, A u t * B w s =
      (∑ u ∈ S, ∑ t ∈ S, A u t) * (∑ w ∈ S, ∑ s ∈ S, B w s) := by
  rw [sum_mul_sum]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun w _ ↦ ?_
  rw [sum_mul_sum]
  exact sum_comm

/-! ### Coefficients of `b_G` -/

variable {R : Type*} [CommRing R]

theorem coeff_bGPoly (G : Matrix (Idx D) (Idx D) R) (a : ℕ) :
    (bGPoly D G).coeff a = ∑ i, ∑ j,
      if (i.2 : ℕ) = 0 ∧ (j.1 : ℕ) = 0 ∧ (i.1 : ℕ) + (j.2 : ℕ) = a then
        (((i.1 : ℕ) : R) - ((j.2 : ℕ) : R)) * G i j else 0 := by
  simp only [bGPoly, finsetSum_coeff]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  by_cases h1 : (i.2 : ℕ) = 0 ∧ (j.1 : ℕ) = 0
  · rw [ite_eq_left h1, coeff_C_mul_X_pow]
    by_cases h2 : (i.1 : ℕ) + (j.2 : ℕ) = a
    · rw [ite_eq_left h2.symm, ite_eq_left ⟨h1.1, h1.2, h2⟩]
    · rw [ite_eq_right (Ne.symm h2), ite_eq_right fun h ↦ h2 h.2.2]
  · rw [ite_eq_right h1, ite_eq_right fun h ↦ h1 ⟨h.1, h.2.1⟩, coeff_zero]

/-! ### Commuting with ring homomorphisms -/

variable {S : Type*} [CommRing S] (f : R →+* S)

theorem NG_map (G : Matrix (Idx D) (Idx D) R) (a b : ℕ) :
    NG D (G.map f) a b = f (NG D G a b) := by
  simp only [NG, map_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

theorem JG_map (G : Matrix (Idx D) (Idx D) R) (a b : ℕ) :
    JG D (G.map f) a b = f (JG D G a b) := by
  simp only [JG, map_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

theorem bGPoly_map_hom (G : Matrix (Idx D) (Idx D) R) :
    bGPoly D (G.map f) = (bGPoly D G).map f := by
  simp only [bGPoly, Polynomial.map_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

theorem trace_map_hom {ι : Type*} [Fintype ι] (G : Matrix ι ι R) :
    (G.map f).trace = f G.trace := by
  simp [Matrix.trace, map_sum]

theorem isSymm_map_iff {ι : Type*} (hf : Function.Injective f) (G : Matrix ι ι R) :
    (G.map f).IsSymm ↔ G.IsSymm := by
  unfold Matrix.IsSymm
  rw [← transpose_map]
  exact (Matrix.map_injective hf).eq_iff

/-- Membership in `𝒜` is preserved and reflected by injective ring homomorphisms. -/
theorem inSlice_map_iff_of_injective (hf : Function.Injective f)
    (G : Matrix (Idx D) (Idx D) R) : InSlice D (G.map f) ↔ InSlice D G := by
  unfold InSlice
  rw [isSymm_map_iff f hf, bGPoly_map_hom, isCentered_map_iff f hf, trace_map_hom]
  simp only [NG_map, JG_map, coeff_map]
  refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ (and_congr ?_ Iff.rfl)))
  · refine forall₂_congr fun a b ↦ ?_
    rw [show ((hPoly D).coeff a : S) * ((hPoly D).coeff b : S) =
      f (((hPoly D).coeff a : R) * ((hPoly D).coeff b : R)) by simp]
    exact hf.eq_iff
  · refine forall₂_congr fun a b ↦ ?_
    rw [show f ((bGPoly D G).coeff a) * ((hPoly D).coeff b : S) =
      f ((bGPoly D G).coeff a * ((hPoly D).coeff b : R)) by simp]
    exact hf.eq_iff
  · rw [show ((numPoints D : S)) ^ 2 = f ((numPoints D : R) ^ 2) by simp]
    exact hf.eq_iff

/-- Membership in `𝒜` does not depend on whether a rational matrix is viewed over `ℚ` or `ℝ`. -/
theorem inSlice_map_real_iff (G : Matrix (Idx D) (Idx D) ℚ) :
    InSlice D (G.map (fun q : ℚ ↦ (q : ℝ))) ↔ InSlice D G :=
  inSlice_map_iff_of_injective (Rat.castHom ℝ) (Rat.castHom ℝ).injective G

/-- `b_G` commutes with `ℚ → ℝ`. -/
theorem bGPoly_map_real (G : Matrix (Idx D) (Idx D) ℚ) :
    bGPoly D (G.map (fun q : ℚ ↦ (q : ℝ))) = (bGPoly D G).map (algebraMap ℚ ℝ) := by
  rw [← bGPoly_map_hom]
  congr 1

/-! ### Lemma 4.1 -/

namespace IsRealizing

variable {P : ℤ[X]}

/-- The coefficient of `x^a` in `p q`, summed over pairs of exponents in `C`, when the supports of
`p` and `q` lie in `C`. -/
theorem coeff_mul_eq_sum_candSet {p q : ℤ[X]} (hp : ∀ k, p.coeff k ≠ 0 → k ∈ candSet D)
    (hq : ∀ k, q.coeff k ≠ 0 → k ∈ candSet D) (w : ℕ → ℕ → ℤ) (a : ℕ) :
    ∑ x ∈ antidiagonal a, w x.1 x.2 * (p.coeff x.1 * q.coeff x.2) =
      ∑ u ∈ candSet D, ∑ t ∈ candSet D,
        if u + t = a then w u t * (p.coeff u * q.coeff t) else 0 := by
  refine sum_antidiagonal_eq_sum_sum _ _ (fun u t ↦ w u t * (p.coeff u * q.coeff t))
    (fun i j h ↦ ⟨hp i fun h' ↦ h (by simp [h']), hq j fun h' ↦ h (by simp [h'])⟩) a

theorem vecMulVec_liftVec_apply (i j : Idx D) :
    vecMulVec (liftVec D P : Idx D → ℤ) (liftVec D P) i j =
      P.coeff i.1 * P.reverse.coeff i.2 * (P.coeff j.1 * P.reverse.coeff j.2) := by
  simp [vecMulVec_apply, liftVec]

theorem NG_liftVec_int (hP : IsRealizing D P) (a b : ℕ) :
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
  rw [← coeff_mul, ← coeff_mul, mul_comm P.reverse P, hP.2.2.2]

theorem JG_liftVec_int (hP : IsRealizing D P) (a b : ℕ) :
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
  rw [← coeff_bPoly, ← coeff_mul, mul_comm P.reverse P, hP.2.2.2]

theorem bGPoly_liftVec_int (hP : IsRealizing D P) :
    bGPoly D (vecMulVec (liftVec D P : Idx D → ℤ) (liftVec D P)) = bPoly P := by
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
  rw [← coeff_bPoly, coeff_reverse_of_le hP (Nat.zero_le _), Nat.sub_zero, coeff_diam hP, hP.2.1,
    mul_one, mul_one]

theorem trace_liftVec_int (hP : IsRealizing D P) :
    (vecMulVec (liftVec D P : Idx D → ℤ) (liftVec D P)).trace = (numPoints D : ℤ) ^ 2 := by
  rw [Matrix.trace]
  simp only [Matrix.diag, vecMulVec_liftVec_apply]
  rw [sum_idx (fun u w ↦ P.coeff u * P.reverse.coeff w * (P.coeff u * P.reverse.coeff w))]
  have key : ∀ u w : ℕ, P.coeff u * P.reverse.coeff w * (P.coeff u * P.reverse.coeff w) =
      P.coeff u * P.reverse.coeff w := by
    intro u w
    rcases hP.1 u with h1 | h1 <;> rcases coeff_reverse_eq_zero_or_one hP w with h2 | h2 <;>
      simp [h1, h2]
  simp_rw [key]
  rw [← sum_mul_sum, sum_candSet_coeff hP, sum_candSet_coeff_reverse hP, sq]

theorem inSlice_liftVec_int (hP : IsRealizing D P) :
    InSlice D (vecMulVec (liftVec D P : Idx D → ℤ) (liftVec D P)) := by
  refine ⟨?_, fun a b ↦ ?_, fun a b ↦ ?_, ?_, ?_⟩
  · ext i j
    simp [vecMulVec_apply, mul_comm]
  · simpa using NG_liftVec_int hP a b
  · rw [bGPoly_liftVec_int hP]
    simpa using JG_liftVec_int hP a b
  · simpa using trace_liftVec_int hP
  · rw [bGPoly_liftVec_int hP]
    exact isCentered_bPoly_int hP

theorem vecMulVec_liftVec_rat :
    (vecMulVec (liftVec D P) (liftVec D P) : Matrix (Idx D) (Idx D) ℚ) =
      (vecMulVec (liftVec D P : Idx D → ℤ) (liftVec D P)).map (Int.castRingHom ℚ) := by
  ext i j
  simp [vecMulVec_apply, liftVec]

/-- **Lemma 4.1**: `v_P v_Pᵀ ∈ 𝒜`. -/
theorem inSlice_liftVec (hP : IsRealizing D P) :
    InSlice D (vecMulVec (liftVec D P) (liftVec D P) : Matrix (Idx D) (Idx D) ℚ) := by
  rw [vecMulVec_liftVec_rat, inSlice_map_iff_of_injective _ (RingHom.injective_int _)]
  exact inSlice_liftVec_int hP

/-- **Lemma 4.1**: `b_{v_P v_Pᵀ} = b_P`. -/
theorem bGPoly_liftVec (hP : IsRealizing D P) :
    bGPoly D (vecMulVec (liftVec D P) (liftVec D P) : Matrix (Idx D) (Idx D) ℚ) =
      (bPoly P).map (Int.castRingHom ℚ) := by
  rw [vecMulVec_liftVec_rat, bGPoly_map_hom, bGPoly_liftVec_int hP]

end IsRealizing

end Turnpike.Setup
