module

public import Turnpike.SetupM.Realization
public import Turnpike.SetupM.LiftVec
public import Turnpike.SetupM.PolyTime

/-!
# Setting up for multisets of points

The statements of `Turnpike/SetupM/API.lean`, with the algorithms `sliceSysM` and `checkSitesM`
implemented as `Impl.sliceSysM` and `Impl.checkSitesM`.

* **Bridge** (`Turnpike/SetupM/Distances.lean`, `Turnpike/SetupM/Realization.lean`,
  `Turnpike/SetupM/Realizing.lean`): a realization has `numPoints D` points; a normalized
  realization consists of natural numbers and its site polynomial `∑ m_u x^u` is realizing, with
  the realization as its multiset of sites; the sites lie in `C`; `c_L > 0`; `b_P` is centered;
  `b_P + 𝒟h = 2 (𝒟P) P^#`.
* **Lemma 4.1** (`Turnpike/SetupM/LiftVec.lean`): `v_P v_Pᵀ ∈ 𝒜` with `b_{v_P v_Pᵀ} = c_L b_P`,
  and `𝒜` commutes with `ℚ → ℝ`.
* **The system and the check** (`Turnpike/SetupM/SliceSys.lean`, `Turnpike/SetupM/Check.lean`).
* **Polynomial time** (`Turnpike/SetupM/PolyTime.lean`).
-/

public section

namespace Turnpike.SetupM

open Polynomial Matrix Turing.MultiTapeTM

/-! ### Bridge -/

/-- A realization has `numPoints D` points. -/
theorem card_eq_numPoints {D : List ℕ} {X : Multiset ℝ} (hX : IsRealization D X) :
    Multiset.card X = numPoints D :=
  card_of_isRealization hX

/-- Every normalized realization is the multiset of sites of a realizing polynomial. -/
theorem exists_isRealizingM_of_isRealization {D : List ℕ} {X : Multiset ℝ}
    (hX : IsRealization D X) (hN : IsNormalized X) :
    ∃ P, IsRealizingM D P ∧ X = sites (sitesOf D P) :=
  exists_isRealizingM_listPoly hX hN

/-- The sites of a polynomial are listed in nondecreasing order. -/
theorem pairwise_sitesOf (D : List ℕ) (P : ℤ[X]) : (sitesOf D P).Pairwise (· ≤ ·) :=
  sitesOf_pairwise D P

/-- When all distances vanish, the realizing polynomial is the constant `n`. -/
theorem sitesOf_of_diam_eq_zero {D : List ℕ} {P : ℤ[X]} (hP : IsRealizingM D P)
    (hL : diam D = 0) : sitesOf D P = List.replicate (numPoints D) 0 :=
  sitesOf_eq_replicate hP hL

/-- The sites of a realizing polynomial are candidate sites. -/
theorem mem_candSet_of_coeff_ne_zeroM {D : List ℕ} {P : ℤ[X]} (hP : IsRealizingM D P) {k : ℕ}
    (hk : P.coeff k ≠ 0) : k ∈ candSet D :=
  IsRealizingM.mem_candSet_of_coeff_ne_zero hP hk

/-- `c_L = h(0)` is positive when a realizing polynomial exists. -/
theorem cL_pos {D : List ℕ} {P : ℤ[X]} (hP : IsRealizingM D P) : 0 < cL D :=
  IsRealizingM.cL_pos hP

/-- `b_P` is centered. -/
theorem isCentered_bPolyM {D : List ℕ} {P : ℤ[X]} (hP : IsRealizingM D P) :
    IsCentered D ((bPoly P).map (Int.castRingHom ℚ)) :=
  IsRealizingM.isCentered_bPoly hP

/-- `b_P + 𝒟h = 2 (𝒟P) P^#`, so `a = (b_P + 𝒟h)/2` satisfies `a P = h 𝒟P`. -/
theorem bPoly_add_dOp_hPolyM {D : List ℕ} {P : ℤ[X]} (hP : IsRealizingM D P) :
    bPoly P + dOp (hPoly D) = 2 * (dOp P * P.reverse) :=
  IsRealizingM.bPoly_add_dOp_hPoly hP

/-! ### Lemma 4.1 for multisets -/

/-- **Lemma 4.1**: `v_P v_Pᵀ ∈ 𝒜`. -/
theorem inSliceM_liftVec {D : List ℕ} {P : ℤ[X]} (hP : IsRealizingM D P) :
    InSliceM D (vecMulVec (liftVec D P) (liftVec D P) : Matrix (Idx D) (Idx D) ℚ) :=
  IsRealizingM.inSliceM_liftVec hP

/-- `b_G` of `v_P v_Pᵀ` is `c_L b_P`. -/
theorem bGPoly_liftVecM {D : List ℕ} {P : ℤ[X]} (hP : IsRealizingM D P) :
    bGPoly D (vecMulVec (liftVec D P) (liftVec D P) : Matrix (Idx D) (Idx D) ℚ) =
      C ((cL D : ℤ) : ℚ) * (bPoly P).map (Int.castRingHom ℚ) :=
  IsRealizingM.bGPoly_liftVecM hP

/-- Membership in `𝒜` does not depend on whether a rational matrix is viewed over `ℚ` or `ℝ`. -/
theorem inSliceM_map_iff {D : List ℕ} (G : Matrix (Idx D) (Idx D) ℚ) :
    InSliceM D (G.map (fun q : ℚ ↦ (q : ℝ))) ↔ InSliceM D G :=
  inSliceM_map_real_iff G

/-! ### Instance data as computations -/

/-- The diameter, in polynomial time. -/
theorem diam_polytime : ComputableInPolyTime diam (encList encNat) encNat :=
  Setup.diam_polytime

/-- The equations `sliceSysM D` cut out `InSliceM`. -/
theorem inAff_sliceSysM_iff (D : List ℕ) (K : Type) [Field K] [CharZero K]
    (G : Matrix (Fin ((candSet D).card * (candSet D).card))
      (Fin ((candSet D).card * (candSet D).card)) K) :
    InAff ((candSet D).card * (candSet D).card) (sZero D ^ 2) (Impl.sliceSysM D) G ↔
      InSliceM D (G.submatrix (idxEquiv D) (idxEquiv D)) :=
  inAff_sliceSysM D K G

/-! ### The final check -/

/-- `checkSitesM D l` accepts exactly the lists of the points of the normalized realizations of
`D`, in nondecreasing order. -/
theorem checkSitesM_iff (D l : List ℕ) :
    Impl.checkSitesM D l = true ↔
      l.Pairwise (· ≤ ·) ∧ ∃ X : Multiset ℝ, IsRealization D X ∧ IsNormalized X ∧ X = sites l :=
  checkSitesM_eq_true_iff D l

end Turnpike.SetupM
