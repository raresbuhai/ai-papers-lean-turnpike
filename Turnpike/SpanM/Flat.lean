module

public import Turnpike.SpanM.Charts

/-!
# The directions of `𝒜_U` as solutions of a linear system

An `m × m` matrix is a vector on its `m²` entries, the entry `(i, j)` at `j + m i`
(`finProdFinEquiv`): `Hmat m x` reads a vector as a matrix and `flatV m X` writes a matrix as a
vector. A row `matRow m f` of a linear system on the entries pairs with `x` to
`∑ f i j (Hmat m x)_ij` (`rowDot_matRow`).

* `solves_dirRows_iff`: the solutions of the homogeneous system `dirRows m eqs B` are the
  matrices that are symmetric, have trace zero, satisfy the homogeneous parts of the equations
  `eqs` (`linE e X = 0`) and are supported on `U` (`SupportedOn B X`), i.e. the directions `𝓛`
  of `𝒜_U`. Support is decided on the spanning set `nullVecs` of `U^⊥`
  (`supportedOn_iff`).
* `bGLin D`: the linear map `x ↦ b(Hmat x)`, which sends the vectors of `dirVecs` to the
  polynomials of `gens`.
-/

@[expose] public section

open Background

namespace Turnpike.SpanM.Impl

open Matrix Polynomial

/-! ### Flattening -/

/-- A vector on the `m²` entries, read as an `m × m` matrix. -/
def Hmat (m : ℕ) (x : Fin (m * m) → ℚ) : Matrix (Fin m) (Fin m) ℚ :=
  fun i j ↦ x (finProdFinEquiv (i, j))

/-- An `m × m` matrix, written as a vector on its entries. -/
def flatV (m : ℕ) (X : Matrix (Fin m) (Fin m) ℚ) : Fin (m * m) → ℚ :=
  fun c ↦ X (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2

@[simp]
theorem Hmat_flatV (m : ℕ) (X : Matrix (Fin m) (Fin m) ℚ) : Hmat m (flatV m X) = X := by
  ext i j
  simp [Hmat, flatV]

theorem Hmat_add (m : ℕ) (x y : Fin (m * m) → ℚ) : Hmat m (x + y) = Hmat m x + Hmat m y := rfl

theorem Hmat_smul (m : ℕ) (c : ℚ) (x : Fin (m * m) → ℚ) : Hmat m (c • x) = c • Hmat m x := rfl

theorem matOf_unflat (m : ℕ) (v : QVec) : matOf m m (unflat m v) = Hmat m (vecOf (m * m) v) := by
  ext i j
  simp only [matOf, unflat, Hmat, vecOf, finProdFinEquiv_apply_val]
  rw [getD_map_range _ _ i.isLt, getD_map_range _ _ j.isLt]

theorem div_mod_finProdFinEquiv {m : ℕ} (i j : Fin m) :
    (finProdFinEquiv (i, j) : ℕ) / m = i ∧ (finProdFinEquiv (i, j) : ℕ) % m = j := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h ↦ (h ▸ i).elim0
  simp only [finProdFinEquiv_apply_val]
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt j.isLt, zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]

/-- A row on the entries pairs with a vector to the corresponding sum over the matrix. -/
theorem rowDot_matRow (m : ℕ) (f : ℕ → ℕ → ℚ) (x : Fin (m * m) → ℚ) :
    ∑ c : Fin (m * m), (matRow m f).getD c 0 * x c = ∑ i : Fin m, ∑ j : Fin m,
      f i j * Hmat m x i j := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨h1, h2⟩ := div_mod_finProdFinEquiv i j
  simp only [matRow, Hmat]
  rw [getD_map_range _ _ (finProdFinEquiv (i, j)).isLt, h1, h2]

/-- The solutions of a homogeneous system given by a list of rows. -/
theorem solves_rows_iff {c : ℕ} (A : QMat) (x : Fin c → ℚ) :
    LinAlg.Solves A.length c A (zeroVec A.length) x ↔
      ∀ row ∈ A, ∑ j : Fin c, row.getD j 0 * x j = 0 := by
  rw [solves_iff, vecOf_zeroVec, funext_iff]
  simp only [mulVec, dotProduct, matOf, Pi.zero_apply]
  constructor
  · intro h row hrow
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hrow
    have := h ⟨r, hr⟩
    simpa [List.getD_eq_getElem?_getD, hr] using this
  · intro h r
    have := h A[r] (List.getElem_mem _)
    simpa [List.getD_eq_getElem?_getD, r.isLt] using this

/-! ### Single entries -/

/-- A single entry, `0` out of range. -/
theorem sum_ite_entry {m : ℕ} (X : Matrix (Fin m) (Fin m) ℚ) (a b : ℕ) (c : ℚ) :
    ∑ i : Fin m, ∑ j : Fin m, (if (i : ℕ) = a ∧ (j : ℕ) = b then c else 0) * X i j =
      c * entryD X a b := by
  unfold entryD
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨a, h.1⟩, Finset.sum_eq_single ⟨b, h.2⟩]
    · simp
    · intro j _ hj
      have : (j : ℕ) ≠ b := fun h' ↦ hj (Fin.ext h')
      simp [this]
    · simp
    · intro i _ hi
      have : (i : ℕ) ≠ a := fun h' ↦ hi (Fin.ext h')
      simp [this]
    · simp
  · rw [mul_zero]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have : ¬ ((i : ℕ) = a ∧ (j : ℕ) = b) := fun h' ↦ h ⟨h'.1 ▸ i.isLt, h'.2 ▸ j.isLt⟩
    simp [this]

/-- The linear form of a sparse equation (without its right side). -/
def linE {m : ℕ} (e : MatEq) (X : Matrix (Fin m) (Fin m) ℚ) : ℚ :=
  (e.1.map fun p ↦ p.2 * entryD X p.1.1 p.1.2).sum

theorem holds_iff {m : ℕ} (e : MatEq) (X : Matrix (Fin m) (Fin m) ℚ) :
    e.Holds X ↔ linE e X = e.2 := by
  simp [MatEq.Holds, linE]

theorem linE_eq_sum {m : ℕ} (e : MatEq) (X : Matrix (Fin m) (Fin m) ℚ) :
    linE e X = ∑ i : Fin m, ∑ j : Fin m, eqCoeff e i j * X i j := by
  obtain ⟨l, r⟩ := e
  unfold linE eqCoeff
  dsimp only
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons, ih, ← sum_ite_entry X p.1.1 p.1.2 p.2,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hiff : p.1 = ((i : ℕ), (j : ℕ)) ↔ (i : ℕ) = p.1.1 ∧ (j : ℕ) = p.1.2 := by
      rw [Prod.ext_iff]
      exact ⟨fun h ↦ ⟨h.1.symm, h.2.symm⟩, fun h ↦ ⟨h.1.symm, h.2.symm⟩⟩
    by_cases h : p.1 = ((i : ℕ), (j : ℕ))
    · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.sum_cons,
        ite_eq_left (hiff.1 h), add_mul]
    · rw [List.filter_cons_of_neg (by simpa using h), ite_eq_right (fun h' ↦ h (hiff.2 h')),
        zero_mul, zero_add]

theorem linE_add_smul {m : ℕ} (e : MatEq) (X Y : Matrix (Fin m) (Fin m) ℚ) (t : ℚ) :
    linE e (X + t • Y) = linE e X + t * linE e Y := by
  simp only [linE_eq_sum, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem linE_sub {m : ℕ} (e : MatEq) (X Y : Matrix (Fin m) (Fin m) ℚ) :
    linE e (X - Y) = linE e X - linE e Y := by
  have := linE_add_smul e X Y (-1)
  rw [neg_one_smul, ← sub_eq_add_neg] at this
  rw [this]
  ring

/-! ### The orthogonal complement of `U` -/

/-- Orthogonality to the rows of `B`, as a homogeneous system. -/
theorem perp_iff_solves {m : ℕ} (B : ZMat) (x : Fin m → ℚ) :
    (∀ w ∈ B, ∑ i, ((intVecOf m w i : ℤ) : ℚ) * x i = 0) ↔
      LinAlg.Solves B.length m (B.map (List.map fun z : ℤ ↦ (z : ℚ))) (zeroVec B.length) x := by
  have h := solves_rows_iff (B.map (List.map fun z : ℤ ↦ (z : ℚ))) x
  rw [List.length_map] at h
  rw [h, List.forall_mem_map]
  refine forall₂_congr fun w _ ↦ ?_
  refine Eq.congr_left (Finset.sum_congr rfl fun i _ ↦ ?_)
  congr 1
  simp only [intVecOf, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[(i : ℕ)]? <;> simp

theorem perp_of_mem_nullVecs {m : ℕ} {B : ZMat} {v : QVec} (hv : v ∈ nullVecs m B) :
    ∀ w ∈ B, ∑ i, ((intVecOf m w i : ℤ) : ℚ) * vecOf m v i = 0 :=
  (perp_iff_solves B _).2 (solves_of_mem_chartVecs hv)

theorem mem_span_nullVecs {m : ℕ} {B : ZMat} {x : Fin m → ℚ}
    (hx : ∀ w ∈ B, ∑ i, ((intVecOf m w i : ℤ) : ℚ) * x i = 0) :
    x ∈ Submodule.span ℚ (vecOf m '' {v | v ∈ nullVecs m B}) :=
  mem_span_chartVecs ((perp_iff_solves B x).1 hx)

/-- Support on `U` is decided on the spanning set `nullVecs` of `U^⊥`. -/
theorem supportedOn_iff {m : ℕ} (B : ZMat) (X : Matrix (Fin m) (Fin m) ℚ) :
    SupportedOn B X ↔ ∀ d ∈ nullVecs m B, X *ᵥ vecOf m d = 0 := by
  constructor
  · exact fun h d hd ↦ h _ (perp_of_mem_nullVecs hd)
  · intro h x hx
    have hle : Submodule.span ℚ (vecOf m '' {v | v ∈ nullVecs m B}) ≤
        LinearMap.ker (Matrix.mulVecLin X) := by
      rw [Submodule.span_le]
      rintro _ ⟨d, hd, rfl⟩
      exact h d hd
    exact hle (mem_span_nullVecs hx)

/-! ### The system `dirRows` -/

/-- The directions `𝓛` of `𝒜_U`, for `𝒜` cut out by `eqs`. -/
def InDir {m : ℕ} (eqs : MatSys) (B : ZMat) (X : Matrix (Fin m) (Fin m) ℚ) : Prop :=
  X.IsSymm ∧ X.trace = 0 ∧ (∀ e ∈ eqs, linE e X = 0) ∧ SupportedOn B X

theorem sum_symRow {m : ℕ} (X : Matrix (Fin m) (Fin m) ℚ) (a b : ℕ) :
    ∑ i : Fin m, ∑ j : Fin m, ((if (i : ℕ) = a ∧ (j : ℕ) = b then 1 else 0) -
      (if (i : ℕ) = b ∧ (j : ℕ) = a then 1 else 0)) * X i j = entryD X a b - entryD X b a := by
  simp only [sub_mul, Finset.sum_sub_distrib, sum_ite_entry, one_mul]

theorem sum_traceRow {m : ℕ} (X : Matrix (Fin m) (Fin m) ℚ) :
    ∑ i : Fin m, ∑ j : Fin m, (if (i : ℕ) = (j : ℕ) then 1 else 0) * X i j = X.trace := by
  unfold Matrix.trace Matrix.diag
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have : (i : ℕ) ≠ j := fun h ↦ hj (Fin.ext h).symm
    simp [this]
  · simp

theorem sum_suppRow {m : ℕ} (X : Matrix (Fin m) (Fin m) ℚ) (d : QVec) (a : Fin m) :
    ∑ i : Fin m, ∑ j : Fin m, (if (i : ℕ) = a then d.getD j 0 else 0) * X i j =
      (X *ᵥ vecOf m d) a := by
  rw [Finset.sum_eq_single a]
  · simp [mulVec, dotProduct, vecOf, mul_comm]
  · intro i _ hi
    have : (i : ℕ) ≠ a := fun h ↦ hi (Fin.ext h)
    simp [this]
  · simp

theorem isSymm_iff_entryD {m : ℕ} (X : Matrix (Fin m) (Fin m) ℚ) :
    X.IsSymm ↔ ∀ a ∈ List.range m, ∀ b ∈ List.range m, entryD X a b - entryD X b a = 0 := by
  simp only [List.mem_range, sub_eq_zero]
  constructor
  · intro h a ha b hb
    simp only [entryD, ha, hb, and_self, dite_true]
    have := congrFun (congrFun h ⟨b, hb⟩) ⟨a, ha⟩
    rwa [Matrix.transpose_apply] at this
  · intro h
    ext a b
    have := h b b.isLt a a.isLt
    simpa [entryD] using this

/-- **The directions of `𝒜_U`** are the solutions of `dirRows m eqs B`. -/
theorem solves_dirRows_iff (m : ℕ) (eqs : MatSys) (B : ZMat) (x : Fin (m * m) → ℚ) :
    LinAlg.Solves (dirRows m eqs B).length (m * m) (dirRows m eqs B)
      (zeroVec (dirRows m eqs B).length) x ↔ InDir eqs B (Hmat m x) := by
  rw [solves_rows_iff]
  unfold InDir
  simp only [dirRows, symRows, suppRows, List.mem_append, List.mem_cons, List.mem_map,
    List.mem_flatMap]
  rw [supportedOn_iff, isSymm_iff_entryD, ← sum_traceRow]
  constructor
  · intro h
    refine ⟨fun a ha b hb ↦ ?_, ?_, fun e he ↦ ?_, fun d hd ↦ ?_⟩
    · have := h _ (Or.inl ⟨a, ha, b, hb, rfl⟩)
      rwa [rowDot_matRow, sum_symRow] at this
    · have := h _ (Or.inr (Or.inl rfl))
      rwa [traceRow, rowDot_matRow] at this
    · have := h _ (Or.inr (Or.inr (Or.inl ⟨e, he, rfl⟩)))
      rwa [eqRow, rowDot_matRow, ← linE_eq_sum] at this
    · ext a
      have := h _ (Or.inr (Or.inr (Or.inr ⟨d, hd, a, List.mem_range.2 a.isLt, rfl⟩)))
      rwa [rowDot_matRow, sum_suppRow] at this
  · rintro ⟨hs, ht, he, hd⟩ row hrow
    rcases hrow with ⟨a, ha, b, hb, rfl⟩ | rfl | ⟨e, hmem, rfl⟩ | ⟨d, hdm, a, ha, rfl⟩
    · rw [rowDot_matRow, sum_symRow]
      exact hs a ha b hb
    · rwa [traceRow, rowDot_matRow]
    · rw [eqRow, rowDot_matRow, ← linE_eq_sum]
      exact he e hmem
    · rw [rowDot_matRow, sum_suppRow (a := ⟨a, List.mem_range.1 ha⟩)]
      rw [hd d hdm]
      rfl

/-! ### The linear map `x ↦ b(Hmat x)` -/

theorem bGPoly_add (D : List ℕ) (G G' : Matrix (Idx D) (Idx D) ℚ) :
    bGPoly D (G + G') = bGPoly D G + bGPoly D G' := by
  simp only [bGPoly, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp [mul_add, add_mul]

theorem bGPoly_smul (D : List ℕ) (c : ℚ) (G : Matrix (Idx D) (Idx D) ℚ) :
    bGPoly D (c • G) = c • bGPoly D G := by
  simp only [bGPoly, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · simp only [Matrix.smul_apply, smul_eq_mul, Polynomial.smul_eq_C_mul, C_mul]
    ring
  · simp

/-- The linear map `x ↦ b(Hmat x)`. -/
noncomputable def bGLin (D : List ℕ) : (Fin (dimM D * dimM D) → ℚ) →ₗ[ℚ] ℚ[X] where
  toFun x := bGPoly D (onIdx (Hmat (dimM D) x))
  map_add' x y := by
    have : onIdx (D := D) (Hmat (dimM D) (x + y)) =
        onIdx (Hmat (dimM D) x) + onIdx (Hmat (dimM D) y) := rfl
    rw [this, bGPoly_add]
  map_smul' c x := by
    have : onIdx (D := D) (Hmat (dimM D) (c • x)) = c • onIdx (Hmat (dimM D) x) := rfl
    rw [this, bGPoly_smul, RingHom.id_apply]

theorem bGLin_apply (D : List ℕ) (x : Fin (dimM D * dimM D) → ℚ) :
    bGLin D x = bGPoly D (onIdx (Hmat (dimM D) x)) := rfl

theorem bGLin_vecOf (D : List ℕ) (v : QVec) :
    bGLin D (vecOf (dimM D * dimM D) v) = sparsePoly (bGFlat D (unflat (dimM D) v)) := by
  rw [sparsePoly_bGFlat, bGLin_apply, ← matOf_unflat]

end Turnpike.SpanM.Impl
