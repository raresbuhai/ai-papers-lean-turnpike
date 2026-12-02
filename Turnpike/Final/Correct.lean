module

public import Turnpike.Final.Algorithm
public import Turnpike.LiftM.API
public import Turnpike.Roots.API

/-!
# Correctness of the algorithm

`turnpikeAlg D` lists every normalized realization of `D` exactly once, as the nondecreasing list
of its points (`enumerates_turnpikeAlg`).

* Soundness and the absence of repetitions come from the final exact check and the removal of
  duplicates.
* Completeness: a normalized realization is the multiset of sites of a realizing polynomial `P`
  (`exists_isRealizingM_of_isRealization`). If all distances vanish, its sites are `n` copies of
  `0`. Otherwise its lifted vector `v_P` has `v_P v_Pᵀ ∈ 𝒜` (Lemma 4.1), so the restriction
  succeeds and `v_P ∈ U` (Proposition 5.1), so `c_L b_P ∈ W` and `b_P ∈ W`. Every element of `W` is
  centered with simple real residues: `W` is spanned by `b_G`'s of rational positive semidefinite
  `G ∈ 𝒜` (Lemma 4.2), and such polynomials form a subspace (`isGood_of_mem_span`). Hence
  `dim W ≤ sBound D` and there are good roots (Proposition 6.4, via Theorem 6.3), and the
  decoder lists the sites of `P`.
-/

public section

open Background

namespace Turnpike.Final

open Polynomial Matrix SpanM

/-! ### Centered polynomials with simple real residues form a subspace -/

/-- `b` is centered and `b / (x h) dx` has at most simple poles and real residues. -/
def IsGood (D : List ℕ) (b : ℚ[X]) : Prop :=
  IsCentered D b ∧ HasSimpleRealResidues (hC D) (b.map (algebraMap ℚ ℂ))

theorem residue_add {h b₁ b₂ : ℂ[X]} {α : ℂ}
    (h₁ : (X - C α) ^ (h.rootMultiplicity α - 1) ∣ b₁)
    (h₂ : (X - C α) ^ (h.rootMultiplicity α - 1) ∣ b₂) :
    residue h (b₁ + b₂) α = residue h b₁ α + residue h b₂ α := by
  obtain ⟨q₁, rfl⟩ := h₁
  obtain ⟨q₂, rfl⟩ := h₂
  have hm := (monic_X_sub_C α).pow (h.rootMultiplicity α - 1)
  simp only [residue, ← mul_add, mul_divByMonic_cancel_left _ hm, eval_add, add_div]

theorem residue_C_mul {h b : ℂ[X]} {α : ℂ} (c : ℂ)
    (hb : (X - C α) ^ (h.rootMultiplicity α - 1) ∣ b) :
    residue h (C c * b) α = c * residue h b α := by
  obtain ⟨q, rfl⟩ := hb
  have hm := (monic_X_sub_C α).pow (h.rootMultiplicity α - 1)
  rw [residue, residue, mul_left_comm, mul_divByMonic_cancel_left _ hm,
    mul_divByMonic_cancel_left _ hm, eval_mul, eval_C, mul_div_assoc]

theorem isGood_zero (D : List ℕ) : IsGood D 0 := by
  exact ⟨⟨by simp, by simp, by simp, by simp⟩, fun α _ ↦ ⟨by simp, by simp [residue]⟩⟩

theorem isGood_add {D : List ℕ} {b₁ b₂ : ℚ[X]} (h₁ : IsGood D b₁) (h₂ : IsGood D b₂) :
    IsGood D (b₁ + b₂) := by
  obtain ⟨⟨s₁, y₁, z₁, w₁⟩, r₁⟩ := h₁
  obtain ⟨⟨s₂, y₂, z₂, w₂⟩, r₂⟩ := h₂
  refine ⟨⟨fun a ha ↦ ?_, fun a ha ↦ ?_, by simp [z₁, z₂], by simp [w₁, w₂]⟩, fun α hα ↦ ?_⟩
  · rw [coeff_add] at ha
    by_cases h : b₁.coeff a = 0
    · exact s₂ a (by rwa [h, zero_add] at ha)
    · exact s₁ a h
  · rw [coeff_add, coeff_add, y₁ a ha, y₂ a ha]
  · obtain ⟨d₁, i₁⟩ := r₁ α hα
    obtain ⟨d₂, i₂⟩ := r₂ α hα
    rw [Polynomial.map_add]
    refine ⟨dvd_add d₁ d₂, ?_⟩
    rw [residue_add d₁ d₂, Complex.add_im, i₁, i₂, add_zero]

theorem isGood_smul {D : List ℕ} {b : ℚ[X]} (c : ℚ) (hb : IsGood D b) : IsGood D (c • b) := by
  obtain ⟨⟨s, y, z, w⟩, r⟩ := hb
  refine ⟨⟨fun a ha ↦ ?_, fun a ha ↦ ?_, by simp [z], by simp [w]⟩, fun α hα ↦ ?_⟩
  · rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at ha
    exact s a (right_ne_zero_of_mul ha)
  · rw [AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply, y a ha]
  · obtain ⟨d, i⟩ := r α hα
    rw [smul_eq_C_mul, Polynomial.map_mul, map_C]
    refine ⟨dvd_mul_of_dvd_right d _, ?_⟩
    rw [residue_C_mul _ d, Complex.mul_im, i]
    simp

/-- Centered polynomials with simple real residues form a subspace. -/
theorem isGood_of_mem_span {D : List ℕ} {T : Set ℚ[X]} (hT : ∀ b ∈ T, IsGood D b) :
    ∀ b ∈ Submodule.span ℚ T, IsGood D b := by
  intro b hb
  induction hb using Submodule.span_induction with
  | mem x hx => exact hT x hx
  | zero => exact isGood_zero D
  | add x y _ _ hx hy => exact isGood_add hx hy
  | smul c x _ hx => exact isGood_smul c hx

/-! ### The span `W` -/

/-- `b_G` is centered with simple real residues for every rational positive semidefinite `G ∈ 𝒜`,
on realizable inputs with `L > 0` (Lemma 4.2). -/
theorem isGood_bGPoly {D : List ℕ} {P : ℤ[X]} (hP : IsRealizingM D P) (hL : 0 < diam D)
    {G : Matrix (Fin (dimM D)) (Fin (dimM D)) ℚ}
    (hG : InAff (dimM D) (sZero D ^ 2) (sliceSysM D) G)
    (hpsd : (G.map (fun q : ℚ ↦ (q : ℝ))).PosSemidef) :
    IsGood D (bGPoly D (onIdx G)) := by
  have hsl : InSliceM D (onIdx G) := (inAff_sliceSysM_iff D ℚ G).1 hG
  have hslR : InSliceM D ((onIdx G).map fun q : ℚ ↦ (q : ℝ)) := (inSliceM_map_iff _).2 hsl
  have hpsdR : ((onIdx G).map fun q : ℚ ↦ (q : ℝ)).PosSemidef := by
    rw [onIdx, ← submatrix_map]
    exact hpsd.submatrix _
  have hres := hasSimpleRealResidues_bGPolyM ⟨P, hP⟩ hL hslR hpsdR
  rw [bGPoly_map, Polynomial.map_map,
    RingHom.ext_rat ((algebraMap ℝ ℂ).comp (algebraMap ℚ ℝ)) (algebraMap ℚ ℂ)] at hres
  exact ⟨hsl.2.2.2.2, hres⟩

/-! ### Completeness -/

/-- The integer vector `v_P` on `Fin m`. -/
noncomputable def liftFlat (D : List ℕ) (P : ℤ[X]) : Fin (dimM D) → ℤ :=
  fun k ↦ liftVec (R := ℤ) D P ((idxEquiv D).symm k)

theorem onIdx_vecMulVec_liftFlat (D : List ℕ) (P : ℤ[X]) :
    onIdx (vecMulVec (fun k ↦ (liftFlat D P k : ℚ)) (fun k ↦ (liftFlat D P k : ℚ))) =
      vecMulVec (liftVec D P) (liftVec D P) := by
  ext i j
  simp [onIdx, vecMulVec, liftFlat, liftVec]

/-- A vector in the span of the rows of `B` is orthogonal to every vector orthogonal to them. -/
theorem dotProduct_eq_zero_of_mem_spanOf {m : ℕ} {B : ZMat} {y : Fin m → ℚ}
    (hy : y ∈ Restrict.spanOf m B) {x : Fin m → ℚ}
    (hx : ∀ w ∈ B, ∑ i, ((intVecOf m w i : ℤ) : ℚ) * x i = 0) : y ⬝ᵥ x = 0 := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨w, rfl⟩ := hz
    simpa [dotProduct] using hx _ (List.getElem_mem w.isLt)
  | zero => simp
  | add a b _ _ ha hb => rw [add_dotProduct, ha, hb, add_zero]
  | smul c a _ ha => rw [smul_dotProduct, ha, smul_zero]

theorem supportedOn_vecMulVec {m : ℕ} {B : ZMat} {y : Fin m → ℚ}
    (hy : y ∈ Restrict.spanOf m B) : SupportedOn B (vecMulVec y y) := by
  intro x hx
  ext i
  rw [vecMulVec_mulVec, dotProduct_eq_zero_of_mem_spanOf hy hx]
  simp

/-- The sites of a realizing polynomial are among the candidates. -/
theorem mem_candidates {D : List ℕ} {P : ℤ[X]} (hP : IsRealizingM D P) :
    sitesOf D P ∈ candidates D := by
  by_cases hL0 : diam D = 0
  · simp [candidates, hL0, sitesOf_of_diam_eq_zero hP hL0]
  have hL : 0 < diam D := Nat.pos_of_ne_zero hL0
  simp only [candidates, hL0, decide_false, Bool.false_eq_true, ↓reduceIte]
  set v : Fin (dimM D) → ℚ := fun k ↦ (liftFlat D P k : ℚ)
  have hA : InAff (dimM D) (sZero D ^ 2) (sliceSysM D) (vecMulVec v v) := by
    refine (inAff_sliceSysM_iff D ℚ _).2 ?_
    rw [show (vecMulVec v v).submatrix (idxEquiv D) (idxEquiv D) = onIdx (vecMulVec v v) from rfl,
      onIdx_vecMulVec_liftFlat]
    exact inSliceM_liftVec hP
  have hT : 0 < sZero D ^ 2 := pow_pos (by unfold sZero numPoints; omega) 2
  cases h : Restrict.restrict (dimM D) (sZero D ^ 2) (sliceSysM D) with
  | none => exact absurd hA (Restrict.restrict_none hT h (liftFlat D P))
  | some p =>
    obtain ⟨B, Gs⟩ := p
    obtain ⟨hU, hGs, hGsU, hGspd⟩ := Restrict.restrict_some hT h
    -- `b_P ∈ W`
    have hb0 := bGPoly_mem_polySpan hGs hGsU hA (supportedOn_vecMulVec (hU _ hA))
    rw [onIdx_vecMulVec_liftFlat, bGPoly_liftVecM hP] at hb0
    have hc : ((cL D : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (cL_pos hP).ne'
    have hb : (bPoly P).map (Int.castRingHom ℚ) ∈ polySpan (basisWM D B Gs) := by
      have : (bPoly P).map (Int.castRingHom ℚ) =
          (((cL D : ℤ) : ℚ)⁻¹) • (C ((cL D : ℤ) : ℚ) * (bPoly P).map (Int.castRingHom ℚ)) := by
        rw [smul_eq_C_mul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
      rw [this]
      exact Submodule.smul_mem _ _ hb0
    -- every element of `W` is centered with simple real residues
    have hres : ∀ b ∈ polySpan (basisWM D B Gs),
        IsCentered D b ∧ HasSimpleRealResidues (hC D) (b.map (algebraMap ℚ ℂ)) := by
      intro b hbW
      refine isGood_of_mem_span ?_ b (polySpan_basisWM_le hGs hGsU hGspd hbW)
      rintro b' ⟨G, hG, hpsd, rfl⟩
      exact isGood_bGPoly hP hL hG hpsd
    have hW := linearIndependent_basisWM D B Gs
    obtain ⟨hcap, hgood⟩ := goodRoots_of_residues hP hL hW hres
    simp only [candidatesPos, h, Option.elim_some]
    exact mem_decode hL hP hW hres hcap hgood hb

/-- **Completeness.** -/
theorem exists_mem_turnpikeAlg {D : List ℕ} {X : Multiset ℝ} (hX : IsRealization D X)
    (hN : IsNormalized X) : ∃ l ∈ turnpikeAlg D, X = sites l := by
  obtain ⟨P, hP, hXP⟩ := exists_isRealizingM_of_isRealization hX hN
  refine ⟨_, ?_, hXP⟩
  rw [turnpikeAlg, List.mem_eraseDupsBy_eq, List.mem_filter]
  exact ⟨mem_candidates hP, (checkSitesM_iff D _).2 ⟨pairwise_sitesOf D P, X, hX, hN, hXP⟩⟩

/-! ### Correctness -/

/-- An output of the algorithm passed the exact check. -/
theorem checkSitesM_of_mem_turnpikeAlg {D l : List ℕ} (hl : l ∈ turnpikeAlg D) :
    checkSitesM D l = true := by
  rw [turnpikeAlg, List.mem_eraseDupsBy_eq, List.mem_filter] at hl
  exact hl.2

/-- **Correctness**: `turnpikeAlg D` lists every normalized realization of `D` exactly once. -/
theorem enumerates_turnpikeAlg (D : List ℕ) : Enumerates D (turnpikeAlg D) := by
  refine ⟨fun l hl ↦ ((checkSitesM_iff D l).1 (checkSitesM_of_mem_turnpikeAlg hl)).1,
    List.nodup_eraseDupsBy_eq _, fun X ↦ ⟨fun ⟨hX, hN⟩ ↦ exists_mem_turnpikeAlg hX hN, ?_⟩⟩
  rintro ⟨l, hl, rfl⟩
  obtain ⟨-, Y, hY, hYN, hYl⟩ := (checkSitesM_iff D l).1 (checkSitesM_of_mem_turnpikeAlg hl)
  rw [← hYl]
  exact ⟨hY, hYN⟩

end Turnpike.Final
