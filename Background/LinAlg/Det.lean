module

public import Background.LinAlg.Basic

/-!
# Determinants and inverses of rational matrices

`detAlg n A` computes the determinant of the `n × n` matrix read off `A`: it scales row `i` by
the product `rowDen n (A i)` of the denominators of its entries, which makes every entry an
integer (`intRow`), runs cslib-frontier's division-free integer determinant
`Cslib.Circuits.Rational.detRows` on the result, and divides by the product of the scales
(`detAlg_eq`). `invAlg n A` computes the inverse by the adjugate formula: entry `(i, j)` is the
determinant of `A` with row `j` replaced by the `i`-th unit row, divided by `det A`
(`invAlg_eq`; Mathlib's convention `A⁻¹ = 0` for singular `A` matches `q / 0 = 0`).

Both algorithms are compositions of polynomial-time operations (`detAlg_polytime`,
`invAlg_polytime`), so no size bookkeeping is needed: the sizes of the integer entries are bounded
by the sizes of the input entries, and the rationals are kept in lowest terms.
-/

@[expose] public section

namespace Background.LinAlg.Impl

open Turing.MultiTapeTM Matrix Cslib.Circuits.Rational

attribute [local fun_prop] Background.Arith.int_prod'

/-! ### Specifications -/

/-- The determinant of the `n × n` matrix read off `A`. -/
noncomputable def det (n : ℕ) (A : QMat) : ℚ := (matOf n n A).det

/-- The inverse of the `n × n` matrix read off `A` (Mathlib's convention: `0` if singular). -/
noncomputable def inv (n : ℕ) (A : QMat) : QMat := listOfMat (matOf n n A)⁻¹

/-! ### The determinant -/

/-- The product of the denominators of the first `n` entries of a row. -/
def rowDen (n : ℕ) (r : QVec) : ℤ := ((List.range n).map fun j ↦ ((qget r j).den : ℤ)).prod

/-- The first `n` entries of a row times `rowDen n r`, which are integers. -/
def intRow (n : ℕ) (r : QVec) : List ℤ :=
  (List.range n).map fun j ↦ (qget r j * (rowDen n r : ℚ)).num

/-- The determinant of the `n × n` matrix read off `A`, by clearing denominators row by row and
the division-free integer determinant. -/
def detAlg (n : ℕ) (A : QMat) : ℚ :=
  (detRows ((List.range n).map fun i ↦ intRow n (rget A i)) : ℚ) /
    (((List.range n).map fun i ↦ rowDen n (rget A i)).prod : ℚ)

theorem rowDen_pos (n : ℕ) (r : QVec) : 0 < rowDen n r := by
  unfold rowDen
  refine List.prod_pos fun z hz ↦ ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hz
  exact_mod_cast (qget r j).den_pos

theorem den_dvd_rowDen {n j : ℕ} (r : QVec) (hj : j < n) :
    ((qget r j).den : ℤ) ∣ rowDen n r :=
  List.dvd_prod (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)

/-- A rational times a multiple of its denominator is an integer. -/
theorem num_mul_cast_of_dvd (q : ℚ) {d : ℤ} (hd : (q.den : ℤ) ∣ d) :
    ((q * (d : ℚ)).num : ℚ) = q * d := by
  obtain ⟨k, rfl⟩ := hd
  have h : q * (((q.den : ℤ) * k : ℤ) : ℚ) = ((q.num * k : ℤ) : ℚ) := by
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  rw [h, Rat.num_intCast]

theorem cast_rowEntry_intRows {n : ℕ} (A : QMat) (i j : Fin n) :
    ((rowEntry ((List.range n).map fun i ↦ intRow n (rget A i)) i j : ℤ) : ℚ) =
      (rowDen n (rget A i) : ℚ) * matOf n n A i j := by
  have hi : (i : ℕ) < ((List.range n).map fun i ↦ intRow n (rget A i)).length := by simp
  have hj : (j : ℕ) < (intRow n (rget A i)).length := by simp [intRow]
  simp only [rowEntry, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some, List.getElem_map, List.getElem_range]
  simp only [intRow, List.getElem?_map, List.getElem?_range j.isLt, Option.map_some,
    Option.getD_some]
  rw [num_mul_cast_of_dvd _ (den_dvd_rowDen _ j.isLt), mul_comm]
  rfl

/-- `detAlg` computes the determinant. -/
theorem detAlg_eq (n : ℕ) (A : QMat) : detAlg n A = det n A := by
  set N := (List.range n).map fun i ↦ intRow n (rget A i)
  have hN : detRows N = (Matrix.of fun i j : Fin n ↦ rowEntry N i j).det :=
    detRows_eq_det_of_rowEntry _ (by simp [N]) fun _ _ ↦ rfl
  have hmap : (Matrix.of fun i j : Fin n ↦ rowEntry N i j).map (Int.castRingHom ℚ) =
      Matrix.diagonal (fun i : Fin n ↦ (rowDen n (rget A i) : ℚ)) * matOf n n A := by
    ext i j
    rw [Matrix.diagonal_mul]
    exact cast_rowEntry_intRows A i j
  have hdet : (detRows N : ℚ) =
      (∏ i : Fin n, (rowDen n (rget A i) : ℚ)) * (matOf n n A).det := by
    rw [hN, show ((Matrix.of fun i j : Fin n ↦ rowEntry N i j).det : ℚ) =
      Int.castRingHom ℚ (Matrix.of fun i j : Fin n ↦ rowEntry N i j).det from rfl,
      RingHom.map_det, RingHom.mapMatrix_apply, hmap, Matrix.det_mul, Matrix.det_diagonal]
  have hprod : ((((List.range n).map fun i ↦ rowDen n (rget A i)).prod : ℤ) : ℚ) =
      ∏ i : Fin n, (rowDen n (rget A i) : ℚ) := by
    rw [prod_map_range]
    push_cast
    rfl
  have hne : (∏ i : Fin n, (rowDen n (rget A i) : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ by exact_mod_cast (rowDen_pos n _).ne'
  rw [detAlg, hdet, hprod, mul_div_cancel_left₀ _ hne, det]

/-! ### The inverse -/

/-- The `i`-th unit row of length `n`. -/
def unitRow (n i : ℕ) : QVec := (List.range n).map fun l ↦ if l = i then 1 else 0

/-- The first `n` rows of `A`, with row `j` replaced by `r`. -/
def replRow (n : ℕ) (A : QMat) (j : ℕ) (r : QVec) : QMat :=
  (List.range n).map fun k ↦ if k = j then r else rget A k

/-- The inverse of the `n × n` matrix read off `A`, by the adjugate formula. -/
def invAlg (n : ℕ) (A : QMat) : QMat :=
  (List.range n).map fun i ↦ (List.range n).map fun j ↦
    detAlg n (replRow n A j (unitRow n i)) / detAlg n A

theorem matOf_replRow_unitRow (n : ℕ) (A : QMat) (i j : Fin n) :
    matOf n n (replRow n A j (unitRow n i)) = (matOf n n A).updateRow j (Pi.single i 1) := by
  ext k l
  rw [matOf_apply, ent, replRow, rget_map_range _ k.isLt, Matrix.updateRow_apply]
  by_cases hk : k = j
  · subst hk
    simp only [ite_true, unitRow, qget_map_range _ l.isLt, Pi.single_apply, Fin.val_inj]
  · have hk' : (k : ℕ) ≠ j := fun h ↦ hk (Fin.ext h)
    simp only [hk, hk', ite_false]
    rfl

/-- `invAlg` computes the inverse. -/
theorem invAlg_eq (n : ℕ) (A : QMat) : invAlg n A = inv n A := by
  rw [inv, listOfMat, invAlg]
  refine (ofFn_eq_map_range _ _ fun i ↦ ?_).symm
  refine ofFn_eq_map_range _ _ fun j ↦ ?_
  rw [detAlg_eq, detAlg_eq, det, det, matOf_replRow_unitRow, Matrix.inv_def, Matrix.smul_apply,
    Matrix.adjugate_apply, Ring.inverse_eq_inv', smul_eq_mul, div_eq_mul_inv, mul_comm]

/-! ### Certificates -/

variable {α : Type} {input : α ↪ List Bool}

theorem detAlg_polytime : ComputableInPolyTime (fun p : ℕ × QMat ↦ detAlg p.1 p.2)
    (encPair encUnary encQMat) encQ := by
  unfold detAlg intRow rowDen
  fun_prop

/-- The determinant of a computed matrix of computed dimension. -/
@[fun_prop]
theorem detAlg' {n : α → ℕ} {A : α → QMat} (hn : ComputableInPolyTime n input encUnary)
    (hA : ComputableInPolyTime A input encQMat) :
    ComputableInPolyTime (fun a ↦ detAlg (n a) (A a)) input encQ :=
  detAlg_polytime.comp' (g := fun a ↦ (n a, A a)) (hn.prod hA)

theorem invAlg_polytime : ComputableInPolyTime (fun p : ℕ × QMat ↦ invAlg p.1 p.2)
    (encPair encUnary encQMat) encQMat := by
  unfold invAlg replRow unitRow
  fun_prop

/-- The inverse of a computed matrix of computed dimension. -/
@[fun_prop]
theorem invAlg' {n : α → ℕ} {A : α → QMat} (hn : ComputableInPolyTime n input encUnary)
    (hA : ComputableInPolyTime A input encQMat) :
    ComputableInPolyTime (fun a ↦ invAlg (n a) (A a)) input encQMat :=
  invAlg_polytime.comp' (g := fun a ↦ (n a, A a)) (hn.prod hA)

end Background.LinAlg.Impl
