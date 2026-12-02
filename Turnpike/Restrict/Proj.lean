module

public import Turnpike.Restrict.Chart
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# The basis matrix and the projector

The current basis `D` (a list of integer vectors) as an `m × d` rational matrix `bmat m D`
(columns `cols m D k`, the vectors whose span is `Restrict.spanOf m D`). Its Gram matrix is
`gram` (`matOf_gram`). When the columns are linearly independent, `Bᵀ B` is invertible
(`isUnit_det_gram`) and `proj m D` computes the orthogonal projector `B (Bᵀ B)⁻¹ Bᵀ` onto their
span (`matOf_proj`), which is symmetric and idempotent, fixes `B`, has trace `d` and kills
`ker Bᵀ` (`projMat_*`).
-/

@[expose] public section

open Background

namespace Turnpike.Restrict

open Matrix

/-- The basis vectors, as rational vectors of length `m`. -/
def cols (m : ℕ) (D : ZMat) (k : Fin D.length) : Fin m → ℚ :=
  fun i ↦ ((intVecOf m D[k] i : ℤ) : ℚ)

/-- The basis as an `m × d` matrix (its columns are the basis vectors). -/
def bmat (m : ℕ) (D : ZMat) : Matrix (Fin m) (Fin D.length) ℚ := Matrix.of fun i k ↦ cols m D k i

/-- The projector `B (Bᵀ B)⁻¹ Bᵀ`. -/
noncomputable def projMat {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℚ) : Matrix (Fin m) (Fin m) ℚ :=
  B * (Bᵀ * B)⁻¹ * Bᵀ

theorem bq_eq {m : ℕ} (D : ZMat) (k : Fin D.length) (i : Fin m) : bq D k i = bmat m D i k := by
  simp [bq, entZ, bmat, cols, intVecOf]

theorem matOf_gram (m : ℕ) (D : ZMat) :
    matOf D.length D.length (gram m D) = (bmat m D)ᵀ * bmat m D := by
  rw [gram, matOf_tab]
  funext k l
  simp only [Matrix.of_apply, sumR_eq, Matrix.mul_apply, transpose_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [bq_eq D k i, bq_eq D l i]

theorem bmat_mulVec (m : ℕ) (D : ZMat) (y : Fin D.length → ℚ) :
    bmat m D *ᵥ y = ∑ k, y k • cols m D k := by
  funext i
  simp [mulVec, dotProduct, bmat, Finset.sum_apply, mul_comm]

/-- With independent columns, the Gram matrix is invertible. -/
theorem isUnit_det_gram {m : ℕ} {D : ZMat} (hD : LinearIndependent ℚ (cols m D)) :
    IsUnit ((bmat m D)ᵀ * bmat m D).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨y, hy, hAy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hy
  have h1 : (bmat m D *ᵥ y) ⬝ᵥ (bmat m D *ᵥ y) = 0 := by
    have : y ⬝ᵥ (((bmat m D)ᵀ * bmat m D) *ᵥ y) = (bmat m D *ᵥ y) ⬝ᵥ (bmat m D *ᵥ y) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    rw [← this, hAy, dotProduct_zero]
  have h2 : bmat m D *ᵥ y = 0 := by
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg
      ((bmat m D *ᵥ y) i))).1 h1 i (Finset.mem_univ i)
    simpa using this
  rw [bmat_mulVec] at h2
  funext k
  exact Fintype.linearIndependent_iff.1 hD y h2 k

/-- A column of `A⁻¹ Bᵀ` is what `solveCol` returns. -/
theorem atv_solveCol {m : ℕ} {D : ZMat} (hD : LinearIndependent ℚ (cols m D)) (j : Fin m)
    (k : Fin D.length) :
    atv (solveCol D (gram m D) j) k = (((bmat m D)ᵀ * bmat m D)⁻¹ * (bmat m D)ᵀ) k j := by
  set A := (bmat m D)ᵀ * bmat m D
  have hA := isUnit_det_gram hD
  have hb : vecOf D.length (vec D.length fun k ↦ bq D k j) = fun k ↦ bmat m D j k := by
    rw [vecOf_vec]; funext k; exact bq_eq D k j
  have hmat : (matOf D.length D.length (gram m D)).map (Rat.cast : ℚ → ℚ) = A := by
    rw [matOf_gram]; funext a b; simp [A]
  have hcol : (A⁻¹ * (bmat m D)ᵀ) k j = (A⁻¹ *ᵥ fun k ↦ bmat m D j k) k := by
    simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [hcol]
  unfold solveCol
  cases hch : LinAlg.chart D.length D.length (gram m D) (vec D.length fun k ↦ bq D k j) with
  | none =>
    exfalso
    apply LinAlg.chart_none hch ℚ (A⁻¹ *ᵥ fun k ↦ bmat m D j k)
    unfold LinAlg.Solves
    rw [hmat, hb, mulVec_mulVec, mul_nonsing_inv _ hA, one_mulVec]
    funext k; simp
  | some ch =>
    obtain ⟨x₀, dirs, free⟩ := ch
    have hsol := ((LinAlg.chart_some hch).2.2.2.2.2.2.2 ℚ (vecOf D.length x₀)).2
      ⟨0, by funext i; simp [vecOf]⟩
    unfold LinAlg.Solves at hsol
    rw [hmat, hb] at hsol
    simp only [Option.elim]
    have : vecOf D.length x₀ = A⁻¹ *ᵥ fun k ↦ bmat m D j k := by
      have h2 : vecOf D.length x₀ = A⁻¹ *ᵥ (A *ᵥ vecOf D.length x₀) := by
        rw [mulVec_mulVec, nonsing_inv_mul _ hA, one_mulVec]
      rw [h2]
      congr 1
    exact congrFun this k

/-- **The projector.** -/
theorem matOf_proj {m : ℕ} {D : ZMat} (hD : LinearIndependent ℚ (cols m D)) :
    matOf m m (proj m D) = projMat (bmat m D) := by
  rw [proj, projOf, matOf_tab, projMat, Matrix.mul_assoc]
  funext i j
  rw [Matrix.of_apply, sumR_eq, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hZ : ent (projCols m D (gram m D)) j k =
      (((bmat m D)ᵀ * bmat m D)⁻¹ * (bmat m D)ᵀ) k j := by
    have h1 : (projCols m D (gram m D)).getD j [] = solveCol D (gram m D) j := by
      rw [projCols, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
    rw [ent, h1, ← atv, atv_solveCol hD j k]
  rw [bq_eq D k i, hZ]

/-! ### Properties of the projector -/

section projector

variable {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℚ) (hA : IsUnit (Bᵀ * B).det)
include hA

omit hA in
theorem projMat_transpose : (projMat B)ᵀ = projMat B := by
  rw [projMat, transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv,
    transpose_mul, transpose_transpose, Matrix.mul_assoc]

theorem projMat_mul_self : projMat B * projMat B = projMat B := by
  rw [projMat]
  have : B * (Bᵀ * B)⁻¹ * Bᵀ * (B * (Bᵀ * B)⁻¹ * Bᵀ) =
      B * ((Bᵀ * B)⁻¹ * (Bᵀ * B)) * (Bᵀ * B)⁻¹ * Bᵀ := by simp only [Matrix.mul_assoc]
  rw [this, nonsing_inv_mul _ hA, Matrix.mul_one]

theorem projMat_mul_B : projMat B * B = B := by
  rw [projMat, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hA, Matrix.mul_one]

theorem trace_projMat : (projMat B).trace = d := by
  rw [projMat, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, nonsing_inv_mul _ hA,
    trace_one, Fintype.card_fin]

theorem projMat_mulVec_of_mem (y : Fin d → ℚ) : projMat B *ᵥ (B *ᵥ y) = B *ᵥ y := by
  rw [mulVec_mulVec, projMat_mul_B B hA]

omit hA in
theorem projMat_mulVec_of_perp (x : Fin m → ℚ) (hx : Bᵀ *ᵥ x = 0) : projMat B *ᵥ x = 0 := by
  rw [projMat, ← mulVec_mulVec, hx, mulVec_zero]

end projector

/-- The projector over another field. -/
theorem projMat_map_props {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℚ) (hA : IsUnit (Bᵀ * B).det)
    (K : Type*) [Field K] [CharZero K] :
    ((projMat B).map (Rat.cast : ℚ → K))ᵀ = (projMat B).map (Rat.cast : ℚ → K) ∧
      (projMat B).map (Rat.cast : ℚ → K) * (projMat B).map (Rat.cast : ℚ → K) =
        (projMat B).map (Rat.cast : ℚ → K) ∧
      ((projMat B).map (Rat.cast : ℚ → K)).trace = d := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← transpose_map, projMat_transpose B]
  · rw [← Rat.coe_castHom, ← Matrix.map_mul, projMat_mul_self B hA]
  · have := trace_projMat B hA
    simp only [trace, diag, Matrix.map_apply] at this ⊢
    rw [← Rat.cast_sum, this, Rat.cast_natCast]

end Turnpike.Restrict
