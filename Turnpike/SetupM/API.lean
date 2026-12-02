module

public import Turnpike.DefsM
public import Turnpike.Setup.API
public import Turnpike.SetupM.Main

/-!
# Setting up for multisets of points: interface

The bridge from realizations (multisets of points) to realizing polynomials with multiplicities,
Lemma 4.1 for the system `InSliceM`, the system as sparse equations, and the final exact check,
all with polynomial-time certificates. The instance data that does not change (`candList`,
`hSparse`, `bGFlat`, `numPoints`, `|C|`) is in `Turnpike/Setup/API.lean`.

Consumers import only this file; the proofs are in `Turnpike/SetupM/Main.lean`.
-/

@[expose] public section

open Background

namespace Turnpike

open Polynomial Matrix Turing.MultiTapeTM

/-! ### Bridge -/

/-- A realization has `numPoints D` points. -/
theorem card_eq_numPoints {D : List ℕ} {X : Multiset ℝ} (hX : IsRealization D X) :
    Multiset.card X = numPoints D :=
  SetupM.card_eq_numPoints hX

/-- Every normalized realization is the multiset of sites of a realizing polynomial. -/
theorem exists_isRealizingM_of_isRealization {D : List ℕ} {X : Multiset ℝ}
    (hX : IsRealization D X) (hN : IsNormalized X) :
    ∃ P, IsRealizingM D P ∧ X = sites (sitesOf D P) :=
  SetupM.exists_isRealizingM_of_isRealization hX hN

theorem pairwise_sitesOf (D : List ℕ) (P : ℤ[X]) : (sitesOf D P).Pairwise (· ≤ ·) :=
  SetupM.pairwise_sitesOf D P

/-- When all distances vanish, the realizing polynomial is the constant `n`. -/
theorem sitesOf_of_diam_eq_zero {D : List ℕ} {P : ℤ[X]} (hP : IsRealizingM D P)
    (hL : diam D = 0) : sitesOf D P = List.replicate (numPoints D) 0 :=
  SetupM.sitesOf_of_diam_eq_zero hP hL

theorem mem_candSet_of_coeff_ne_zeroM {D : List ℕ} {P : ℤ[X]} (hP : IsRealizingM D P) {k : ℕ}
    (hk : P.coeff k ≠ 0) : k ∈ candSet D :=
  SetupM.mem_candSet_of_coeff_ne_zeroM hP hk

theorem cL_pos {D : List ℕ} {P : ℤ[X]} (hP : IsRealizingM D P) : 0 < cL D :=
  SetupM.cL_pos hP

theorem isCentered_bPolyM {D : List ℕ} {P : ℤ[X]} (hP : IsRealizingM D P) :
    IsCentered D ((bPoly P).map (Int.castRingHom ℚ)) :=
  SetupM.isCentered_bPolyM hP

/-- `b_P + 𝒟h = 2 (𝒟P) P^#`, so `a = (b_P + 𝒟h)/2` satisfies `a P = h 𝒟P`. -/
theorem bPoly_add_dOp_hPolyM {D : List ℕ} {P : ℤ[X]} (hP : IsRealizingM D P) :
    bPoly P + dOp (hPoly D) = 2 * (dOp P * P.reverse) :=
  SetupM.bPoly_add_dOp_hPolyM hP

/-! ### Lemma 4.1 for multisets -/

theorem inSliceM_liftVec {D : List ℕ} {P : ℤ[X]} (hP : IsRealizingM D P) :
    InSliceM D (vecMulVec (liftVec D P) (liftVec D P) : Matrix (Idx D) (Idx D) ℚ) :=
  SetupM.inSliceM_liftVec hP

/-- `b_G` of `v_P v_Pᵀ` is `c_L b_P`. -/
theorem bGPoly_liftVecM {D : List ℕ} {P : ℤ[X]} (hP : IsRealizingM D P) :
    bGPoly D (vecMulVec (liftVec D P) (liftVec D P) : Matrix (Idx D) (Idx D) ℚ) =
      C ((cL D : ℤ) : ℚ) * (bPoly P).map (Int.castRingHom ℚ) :=
  SetupM.bGPoly_liftVecM hP

theorem inSliceM_map_iff {D : List ℕ} (G : Matrix (Idx D) (Idx D) ℚ) :
    InSliceM D (G.map (fun q : ℚ ↦ (q : ℝ))) ↔ InSliceM D G :=
  SetupM.inSliceM_map_iff G

/-! ### Instance data as computations -/

theorem diam_polytime : ComputableInPolyTime diam (encList encNat) encNat :=
  SetupM.diam_polytime

theorem sZero_polytime : ComputableInPolyTime sZero (encList encNat) encUnary :=
  SetupM.sZero_polytime

theorem sBound_polytime : ComputableInPolyTime sBound (encList encNat) encUnary :=
  SetupM.sBound_polytime

/-- The system `InSliceM` as sparse equations on `|C|² × |C|²` matrices, numbered by
`idxEquiv`. -/
def sliceSysM (D : List ℕ) : MatSys := SetupM.Impl.sliceSysM D

theorem inAff_sliceSysM_iff (D : List ℕ) (K : Type) [Field K] [CharZero K]
    (G : Matrix (Fin ((candSet D).card * (candSet D).card))
      (Fin ((candSet D).card * (candSet D).card)) K) :
    InAff ((candSet D).card * (candSet D).card) (sZero D ^ 2) (sliceSysM D) G ↔
      InSliceM D (G.submatrix (idxEquiv D) (idxEquiv D)) :=
  SetupM.inAff_sliceSysM_iff D K G

theorem sliceSysM_polytime : ComputableInPolyTime sliceSysM (encList encNat) encMatSys :=
  SetupM.sliceSysM_polytime

/-! ### The final check -/

/-- Whether `l` lists, in nondecreasing order, the points of a normalized realization of `D`. -/
def checkSitesM (D l : List ℕ) : Bool := SetupM.Impl.checkSitesM D l

theorem checkSitesM_iff (D l : List ℕ) :
    checkSitesM D l = true ↔
      l.Pairwise (· ≤ ·) ∧ ∃ X : Multiset ℝ, IsRealization D X ∧ IsNormalized X ∧ X = sites l :=
  SetupM.checkSitesM_iff D l

theorem checkSitesM_polytime :
    ComputableInPolyTime (fun p : List ℕ × List ℕ ↦ checkSitesM p.1 p.2)
      (encPair (encList encNat) (encList encNat)) encBool :=
  SetupM.checkSitesM_polytime

end Turnpike
