module

public import Background.LinAlg.Chart
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# A positive-semidefiniteness test with a negative direction

`psdTest n M` decides whether the symmetric matrix `M` (read as `n × n`) is positive semidefinite,
and otherwise returns a rational `u` with `uᵀ M u < 0`. It is symmetric elimination with every
Schur complement computed in closed form from `M`:

* For a list `S` of pivots on which `M` is positive definite (`PDOn`), the *lift* of a vector `w`
  (`liftV`) is `w` minus the vector supported on `S` that cancels `(M w)_S`: it solves
  `M_{SS} z = (M w)_S` with the inverse of the pivot block. The lift `u` satisfies
  `(M u)_s = 0` for `s ∈ S` (`isLift_liftV`), so for every `y` supported on `S`,
  `(u + y)ᵀ M (u + y) = uᵀ M u + yᵀ M y ≥ uᵀ M u` (`IsLift.le_quad`). The Schur complement on the
  other indices is the bilinear form of the lifts of unit vectors (`schur`).
* One pass over the indices (`psdPass`) adds `i` to `S` when the Schur complement entry `(i, i)`
  is positive, which keeps `M` positive definite on `S` (`PDOn.snoc`). Entries skipped stay
  nonpositive as `S` grows, since lifts relative to a larger `S` have smaller forms
  (`IsLift.le_of_subset`); this is the invariant `PassInv`.
* At the end, a negative diagonal Schur entry gives a negative direction (the lift of a unit
  vector); otherwise all diagonal entries vanish, and a nonzero off-diagonal entry `s` at `(i, j)`
  gives the negative direction `uᵢ - s uⱼ` with `(uᵢ - s uⱼ)ᵀ M (uᵢ - s uⱼ) = -2 s²`; if the Schur
  complement vanishes, `M` is positive semidefinite (`psd_of_schur`). This gives
  `posSemidef_of_psdTest` and `neg_of_psdTest`.

The pass is a left fold whose state is a sublist of the indices, and everything else is a
composition of polynomial-time operations (`psdTest_polytime`).
-/

@[expose] public section

namespace Background.LinAlg.Impl

open Turing.MultiTapeTM Matrix

/-! ### The algorithm -/

/-- The bilinear form `uᵀ M v` of the `n × n` matrix read off `M`. -/
def bil (n : ℕ) (M : QMat) (u v : QVec) : ℚ :=
  ((List.range n).map fun i ↦ qget u i * dotN n (rget M i) v).sum

/-- The lift of `w` off the pivots `S`: `w` minus the vector supported on `S` that cancels
`(M w)_S`. -/
def liftV (n : ℕ) (M : QMat) (S : List ℕ) (w : QVec) : QVec :=
  (List.range n).map fun j ↦ qget w j -
    qget (solVec n (invAlg S.length (block M S S)) S (S.map fun a ↦ dotN n (rget M a) w)) j

/-- The lift of the `i`-th unit vector. -/
def liftE (n : ℕ) (M : QMat) (S : List ℕ) (i : ℕ) : QVec := liftV n M S (unitRow n i)

/-- Entry `(i, j)` of the Schur complement of the pivots `S`. -/
def schur (n : ℕ) (M : QMat) (S : List ℕ) (i j : ℕ) : ℚ :=
  bil n M (liftE n M S i) (liftE n M S j)

/-- One step of the pass: pivot on `i` if its Schur complement entry is positive. -/
def psdStep (p : ℕ × QMat) (S : List ℕ) (i : ℕ) : List ℕ :=
  if 0 < schur p.1 p.2 S i i then S ++ [i] else S

/-- The pivots chosen by one pass over the indices. -/
def psdPass (n : ℕ) (M : QMat) : List ℕ := (List.range n).foldl (psdStep (n, M)) []

/-- The indices below `n` outside `S`. -/
def freeIdx (n : ℕ) (S : List ℕ) : List ℕ := (List.range n).filter fun i ↦ i ∉ S

/-- All ordered pairs of elements of `T`. -/
def pairs (T : List ℕ) : List (ℕ × ℕ) := T.flatMap fun i ↦ T.map fun j ↦ (i, j)

/-- The vector `u - s v` (first `n` entries). -/
def combV (n : ℕ) (u v : QVec) (s : ℚ) : QVec :=
  (List.range n).map fun k ↦ qget u k - s * qget v k

/-- The negative direction from a nonzero off-diagonal Schur entry. -/
def pairVec (n : ℕ) (M : QMat) (S : List ℕ) (p : ℕ × ℕ) : QVec :=
  combV n (liftE n M S p.1) (liftE n M S p.2) (schur n M S p.1 p.2)

/-- The final test on the Schur complement of the pivots `S`. -/
def psdWith (n : ℕ) (M : QMat) (S : List ℕ) : Option QVec :=
  ((freeIdx n S).find? fun i ↦ decide (schur n M S i i < 0)).elim
    (((pairs (freeIdx n S)).find? fun p ↦ decide (schur n M S p.1 p.2 ≠ 0)).elim none
      fun p ↦ some (pairVec n M S p))
    fun i ↦ some (liftE n M S i)

/-- For a symmetric `n × n` matrix `M`: `none` if `M` is positive semidefinite, otherwise
`some u` with `uᵀ M u < 0`. -/
def psdTest (n : ℕ) (M : QMat) : Option QVec := psdWith n M (psdPass n M)

/-! ### Lifts -/

section Lifts

variable {n : ℕ} {M : QMat}

/-- `x` vanishes off `S`. -/
def Supp (S : List ℕ) (x : Fin n → ℚ) : Prop := ∀ j : Fin n, (j : ℕ) ∉ S → x j = 0

/-- `M` is positive definite on the vectors supported on `S`. -/
def PDOn (n : ℕ) (M : QMat) (S : List ℕ) : Prop :=
  ∀ x : Fin n → ℚ, Supp S x → x ≠ 0 → 0 < x ⬝ᵥ (matOf n n M *ᵥ x)

/-- `u` agrees with `w` off `S`, and `(M u)_s = 0` for `s ∈ S`. -/
def IsLift (n : ℕ) (M : QMat) (S : List ℕ) (w u : Fin n → ℚ) : Prop :=
  (∀ j : Fin n, (j : ℕ) ∉ S → u j = w j) ∧ ∀ j : Fin n, (j : ℕ) ∈ S → (matOf n n M *ᵥ u) j = 0

theorem bil_eq (n : ℕ) (M : QMat) (u v : QVec) :
    bil n M u v = vecOf n u ⬝ᵥ (matOf n n M *ᵥ vecOf n v) := by
  rw [bil, sum_map_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dotN_eq]
  rfl

theorem vecOf_unitRow (n i : ℕ) :
    vecOf n (unitRow n i) = fun j : Fin n ↦ if (j : ℕ) = i then 1 else 0 := by
  funext j
  rw [vecOf_apply, unitRow, qget_map_range _ j.isLt]

theorem dotProduct_mulVec_comm {A : Matrix (Fin n) (Fin n) ℚ} (hA : A.IsSymm)
    (u v : Fin n → ℚ) : u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]

theorem IsLift.quad_add {S : List ℕ} {w u y : Fin n → ℚ} (hM : (matOf n n M).IsSymm)
    (hu : IsLift n M S w u) (hy : Supp S y) :
    (u + y) ⬝ᵥ (matOf n n M *ᵥ (u + y)) =
      u ⬝ᵥ (matOf n n M *ᵥ u) + y ⬝ᵥ (matOf n n M *ᵥ y) := by
  have hyu : y ⬝ᵥ (matOf n n M *ᵥ u) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : (j : ℕ) ∈ S
    · rw [hu.2 j hj, mul_zero]
    · rw [hy j hj, zero_mul]
  have huy : u ⬝ᵥ (matOf n n M *ᵥ y) = 0 := by rw [dotProduct_mulVec_comm hM, hyu]
  simp only [mulVec_add, add_dotProduct, dotProduct_add, hyu, huy]
  ring

/-- A lift minimizes the quadratic form among the vectors that agree with it off `S`. -/
theorem IsLift.le_quad {S : List ℕ} {w u x : Fin n → ℚ} (hM : (matOf n n M).IsSymm)
    (hPD : PDOn n M S) (hu : IsLift n M S w u) (hx : Supp S (x - w)) :
    u ⬝ᵥ (matOf n n M *ᵥ u) ≤ x ⬝ᵥ (matOf n n M *ᵥ x) := by
  have hy : Supp S (x - u) := fun j hj ↦ by
    have := hx j hj
    simp only [Pi.sub_apply] at this ⊢
    rw [hu.1 j hj, this]
  have h := hu.quad_add hM hy
  rw [add_sub_cancel] at h
  rw [h, le_add_iff_nonneg_right]
  by_cases h0 : x - u = 0
  · rw [h0, mulVec_zero, dotProduct_zero]
  · exact (hPD _ hy h0).le

theorem IsLift.le_of_subset {S S' : List ℕ} {w u u' : Fin n → ℚ} (hM : (matOf n n M).IsSymm)
    (hPD : PDOn n M S) (hu : IsLift n M S w u) (hu' : IsLift n M S' w u')
    (hsub : ∀ s ∈ S', s ∈ S) :
    u ⬝ᵥ (matOf n n M *ᵥ u) ≤ u' ⬝ᵥ (matOf n n M *ᵥ u') :=
  hu.le_quad hM hPD fun j hj ↦ by
    simp only [Pi.sub_apply]
    rw [hu'.1 j fun h ↦ hj (hsub _ h), sub_self]

/-- Pivoting on an index with a positive Schur complement entry keeps `M` positive definite on
the pivots. -/
theorem PDOn.snoc {S : List ℕ} {u : Fin n → ℚ} (hM : (matOf n n M).IsSymm) (hPD : PDOn n M S)
    {i : ℕ} (hi : i < n) (hu : IsLift n M S (fun j ↦ if (j : ℕ) = i then 1 else 0) u)
    (hpos : 0 < u ⬝ᵥ (matOf n n M *ᵥ u)) : PDOn n M (S ++ [i]) := by
  intro x hx hx0
  by_cases hxi : x ⟨i, hi⟩ = 0
  · refine hPD x (fun j hj ↦ ?_) hx0
    by_cases hji : (j : ℕ) = i
    · rw [show j = ⟨i, hi⟩ from Fin.ext hji]
      exact hxi
    · exact hx j (by simp [hj, hji])
  · have hx' : Supp S ((x ⟨i, hi⟩)⁻¹ • x - fun j : Fin n ↦ if (j : ℕ) = i then 1 else 0) := by
      intro j hj
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hji : (j : ℕ) = i
      · rw [show j = ⟨i, hi⟩ from Fin.ext hji, ite_eq_left rfl, inv_mul_cancel₀ hxi, sub_self]
      · rw [hx j (by simp [hj, hji]), ite_eq_right hji, mul_zero, sub_zero]
    have h := hu.le_quad hM hPD hx'
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
    by_contra hneg
    have h2 : (x ⟨i, hi⟩)⁻¹ * ((x ⟨i, hi⟩)⁻¹ * (x ⬝ᵥ (matOf n n M *ᵥ x))) ≤ 0 := by
      rw [← mul_assoc]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) (not_lt.mp hneg)
    linarith

/-- If the Schur complement of the pivots vanishes, `M` is positive semidefinite. -/
theorem psd_of_schur {S : List ℕ} (hM : (matOf n n M).IsSymm) (hPD : PDOn n M S)
    (lifts : Fin n → Fin n → ℚ)
    (hl : ∀ i : Fin n, IsLift n M S (fun j ↦ if j = i then 1 else 0) (lifts i))
    (h0 : ∀ i j : Fin n, (i : ℕ) ∉ S → (j : ℕ) ∉ S →
      lifts i ⬝ᵥ (matOf n n M *ᵥ lifts j) = 0)
    (x : Fin n → ℚ) : 0 ≤ x ⬝ᵥ (matOf n n M *ᵥ x) := by
  set cf : Fin n → ℚ := fun i ↦ if (i : ℕ) ∈ S then 0 else x i
  have hU : IsLift n M S cf (∑ i, cf i • lifts i) := by
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · rw [(hl j).1 j hj]
        simp
      · intro i _ hij
        by_cases hiS : (i : ℕ) ∈ S
        · simp [cf, hiS]
        · rw [(hl i).1 j hj]
          simp [Ne.symm hij]
      · simp
    · simp only [mulVec_sum, mulVec_smul, Finset.sum_apply, Pi.smul_apply, (hl _).2 j hj,
        smul_zero, Finset.sum_const_zero]
  have hx : Supp S (x - cf) := fun j hj ↦ by simp [cf, hj]
  have h := hU.le_quad hM hPD hx
  have hUU : (∑ i, cf i • lifts i) ⬝ᵥ (matOf n n M *ᵥ ∑ i, cf i • lifts i) = 0 := by
    simp only [mulVec_sum, mulVec_smul, dotProduct_sum, sum_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : (i : ℕ) ∈ S
    · simp [cf, hi]
    rw [Finset.sum_eq_zero fun j _ ↦ ?_, mul_zero]
    by_cases hj : (j : ℕ) ∈ S
    · simp [cf, hj]
    rw [h0 _ _ hj hi, mul_zero]
  linarith

end Lifts

/-! ### Computing lifts -/

section Compute

variable {n : ℕ} {M : QMat} {S : List ℕ}

/-- A matrix positive definite on the vectors supported on distinct pivots has an invertible
pivot block. -/
theorem isUnit_blockMat (hnd : S.Nodup) (hlt : ∀ s ∈ S, s < n) (hPD : PDOn n M S) :
    IsUnit (blockMat M S S) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨z, hz0, hz⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  have hS (m : Fin S.length) : nget S m < n := by
    rw [nget_eq_getElem m.isLt]
    exact hlt _ (List.getElem_mem _)
  have hsel (m : Fin S.length) (G : Fin n → ℚ) :
      ∑ j : Fin n, (if nget S m = (j : ℕ) then 1 else 0) * G j = G ⟨nget S m, hS m⟩ := by
    rw [Finset.sum_eq_single ⟨nget S m, hS m⟩ (fun j _ hj ↦ by
      rw [ite_eq_right (fun h ↦ hj (Fin.ext h.symm)), zero_mul]) (by simp)]
    simp
  set x : Fin n → ℚ := fun j ↦ ∑ m : Fin S.length, z m * (if nget S m = (j : ℕ) then 1 else 0)
  have hsupp : Supp S x := fun j hj ↦ Finset.sum_eq_zero fun m _ ↦ by
    rw [ite_eq_right, mul_zero]
    intro h
    apply hj
    rw [← h, nget_eq_getElem m.isLt]
    exact List.getElem_mem _
  have hxm (m : Fin S.length) : x ⟨nget S m, hS m⟩ = z m := by
    simp only [x]
    rw [Finset.sum_eq_single m]
    · simp
    · intro m' _ hm'
      rw [ite_eq_right, mul_zero]
      intro h
      apply hm'
      rw [nget_eq_getElem m'.isLt, nget_eq_getElem m.isLt] at h
      exact Fin.ext (hnd.getElem_inj_iff.mp h)
    · simp
  have hx0 : x ≠ 0 := by
    intro hx
    apply hz0
    funext m
    rw [← hxm m, hx]
    rfl
  have hdot (G : Fin n → ℚ) : x ⬝ᵥ G = ∑ m : Fin S.length, z m * G ⟨nget S m, hS m⟩ := by
    simp only [dotProduct, x, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← hsel m G, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hMx (i : Fin n) : (matOf n n M *ᵥ x) i = ∑ m : Fin S.length, z m * ent M i (nget S m) := by
    rw [show (matOf n n M *ᵥ x) i = x ⬝ᵥ (fun j ↦ matOf n n M i j) from dotProduct_comm _ _,
      hdot]
    rfl
  have hq : x ⬝ᵥ (matOf n n M *ᵥ x) = z ⬝ᵥ (blockMat M S S *ᵥ z) := by
    rw [hdot]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hMx]
    change _ = z m * ∑ m', blockMat M S S m m' * z m'
    congr 1
    exact Finset.sum_congr rfl fun m' _ ↦ mul_comm _ _
  exact (hPD x hsupp hx0).ne' (by rw [hq, hz, dotProduct_zero])

/-- `liftV` computes a lift. -/
theorem isLift_liftV (hnd : S.Nodup) (hlt : ∀ s ∈ S, s < n) (hPD : PDOn n M S) (w : QVec) :
    IsLift n M S (vecOf n w) (vecOf n (liftV n M S w)) := by
  have hB : matOf S.length S.length (invAlg S.length (block M S S)) = (blockMat M S S)⁻¹ :=
    matOf_inv_block rfl
  have hval (j : Fin n) : vecOf n (liftV n M S w) j = qget w j -
      qget (solVec n (invAlg S.length (block M S S)) S (S.map fun a ↦ dotN n (rget M a) w)) j := by
    rw [vecOf_apply, liftV, qget_map_range _ j.isLt]
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rw [hval, qget_solVec_of_notMem hj, sub_zero]
    rfl
  · obtain ⟨a, ha, hSa⟩ := List.getElem_of_mem hj
    have hsol := sum_solVec_of hnd hlt rfl (isUnit_blockMat hnd hlt hPD) hB
      (rhs := S.map fun a ↦ dotN n (rget M a) w) (by simp) ⟨a, ha⟩
    rw [nget_eq_getElem ha, hSa, qget_map _ ha, hSa, dotN_eq] at hsol
    change ∑ j' : Fin n, matOf n n M j j' * vecOf n (liftV n M S w) j' = 0
    simp only [hval, mul_sub, Finset.sum_sub_distrib, matOf_apply]
    rw [hsol, sub_eq_zero]
    rfl

end Compute

/-! ### The pass -/

section Pass

variable {n : ℕ} {M : QMat}

/-- The invariant of the pass after the indices below `i`. -/
structure PassInv (n : ℕ) (M : QMat) (i : ℕ) (S : List ℕ) : Prop where
  sub : S.Sublist (List.range i)
  pd : PDOn n M S
  nonpos : ∀ j < i, j ∉ S → schur n M S j j ≤ 0

theorem PassInv.nodup {i : ℕ} {S : List ℕ} (h : PassInv n M i S) : S.Nodup :=
  h.sub.nodup List.nodup_range

theorem PassInv.lt {i : ℕ} {S : List ℕ} (h : PassInv n M i S) (hi : i ≤ n) :
    ∀ s ∈ S, s < n :=
  fun _ hs ↦ (List.mem_range.mp (h.sub.subset hs)).trans_le hi

theorem isLift_liftE {S : List ℕ} (hnd : S.Nodup) (hlt : ∀ s ∈ S, s < n) (hPD : PDOn n M S)
    (i : ℕ) : IsLift n M S (fun j ↦ if (j : ℕ) = i then 1 else 0) (vecOf n (liftE n M S i)) := by
  have := isLift_liftV hnd hlt hPD (unitRow n i)
  rwa [vecOf_unitRow] at this

theorem schur_eq (n : ℕ) (M : QMat) (S : List ℕ) (i j : ℕ) :
    schur n M S i j =
      vecOf n (liftE n M S i) ⬝ᵥ (matOf n n M *ᵥ vecOf n (liftE n M S j)) :=
  bil_eq _ _ _ _

theorem passInv_foldl (hM : (matOf n n M).IsSymm) {i : ℕ} (hi : i ≤ n) :
    PassInv n M i ((List.range i).foldl (psdStep (n, M)) []) := by
  induction i with
  | zero =>
    refine ⟨List.Sublist.slnil, fun x hx hx0 ↦ (hx0 (funext fun j ↦ hx j (by simp))).elim,
      fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | succ i ih =>
    have h := ih (Nat.le_of_succ_le hi)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set S := (List.range i).foldl (psdStep (n, M)) []
    have hiS : i ∉ S := fun hmem ↦ (lt_irrefl i) (List.mem_range.mp (h.sub.subset hmem))
    have hlt := h.lt (Nat.le_of_succ_le hi)
    unfold psdStep
    split_ifs with hpos
    · have hPD' : PDOn n M (S ++ [i]) := h.pd.snoc hM hi (isLift_liftE h.nodup hlt h.pd i)
        (by rwa [← schur_eq])
      have hnd' : (S ++ [i]).Nodup := List.nodup_append.mpr ⟨h.nodup, List.nodup_singleton i,
        fun a ha b hb e ↦ hiS (by rw [← List.mem_singleton.mp hb, ← e]; exact ha)⟩
      have hlt' : ∀ s ∈ S ++ [i], s < n := by
        intro s hs
        rcases List.mem_append.mp hs with hs | hs
        · exact hlt s hs
        · rw [List.mem_singleton.mp hs]
          exact hi
      refine ⟨by rw [List.range_succ]; exact h.sub.append (List.Sublist.refl _), hPD',
        fun j hj hjS ↦ ?_⟩
      have hji : j ≠ i := fun e ↦ hjS (by simp [e])
      have hjS' : j ∉ S := fun e ↦ hjS (List.mem_append_left _ e)
      have hj' : j < i := by omega
      rw [schur_eq]
      refine ((isLift_liftE hnd' hlt' hPD' j).le_of_subset hM hPD'
        (isLift_liftE h.nodup hlt h.pd j) fun s hs ↦ List.mem_append_left _ hs).trans ?_
      rw [← schur_eq]
      exact h.nonpos j hj' hjS'
    · refine ⟨by rw [List.range_succ]; exact h.sub.trans (List.sublist_append_left _ _), h.pd,
        fun j hj hjS ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact h.nonpos j hj hjS
      · exact not_lt.mp hpos

theorem passInv_psdPass (hM : (matOf n n M).IsSymm) : PassInv n M n (psdPass n M) :=
  passInv_foldl hM le_rfl

end Pass

/-! ### Correctness -/

section Correct

variable {n : ℕ} {M : QMat}

theorem mem_freeIdx {S : List ℕ} {i : ℕ} : i ∈ freeIdx n S ↔ i < n ∧ i ∉ S := by
  simp [freeIdx]

theorem mem_pairs {T : List ℕ} {p : ℕ × ℕ} : p ∈ pairs T ↔ p.1 ∈ T ∧ p.2 ∈ T := by
  obtain ⟨i, j⟩ := p
  simp [pairs]

theorem vecOf_combV (n : ℕ) (u v : QVec) (s : ℚ) :
    vecOf n (combV n u v s) = vecOf n u - s • vecOf n v := by
  funext k
  rw [vecOf_apply, combV, qget_map_range _ k.isLt]
  rfl

/-- On a symmetric matrix, a `none` answer certifies positive semidefiniteness. -/
theorem posSemidef_of_psdTest (hM : (matOf n n M).IsSymm) (h : psdTest n M = none) :
    (matOf n n M).PosSemidef := by
  have hinv := passInv_psdPass hM
  set S := psdPass n M
  have hlt := hinv.lt le_rfl
  unfold psdTest psdWith at h
  cases h1 : (freeIdx n S).find? fun i ↦ decide (schur n M S i i < 0) with
  | some i => rw [h1] at h; simp at h
  | none =>
    rw [h1] at h
    cases h2 : (pairs (freeIdx n S)).find? fun p ↦ decide (schur n M S p.1 p.2 ≠ 0) with
    | some p => rw [h2] at h; simp at h
    | none =>
      have h0 (i j : Fin n) (hi : (i : ℕ) ∉ S) (hj : (j : ℕ) ∉ S) :
          vecOf n (liftE n M S i) ⬝ᵥ (matOf n n M *ᵥ vecOf n (liftE n M S j)) = 0 := by
        have := List.find?_eq_none.mp h2 ((i : ℕ), (j : ℕ))
          (mem_pairs.mpr ⟨mem_freeIdx.mpr ⟨i.isLt, hi⟩, mem_freeIdx.mpr ⟨j.isLt, hj⟩⟩)
        rw [← schur_eq]
        simpa using this
      rw [posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x ↦ ?_⟩
      · ext i j
        rw [conjTranspose_apply, star_trivial]
        exact hM.apply i j
      · rw [star_trivial]
        refine psd_of_schur hM hinv.pd (fun i ↦ vecOf n (liftE n M S i)) (fun i ↦ ?_) h0 x
        have := isLift_liftE hinv.nodup hlt hinv.pd i
        convert this using 3 with j
        simp [Fin.ext_iff]

/-- On a symmetric matrix, a `some u` answer is a negative direction. -/
theorem neg_of_psdTest (hM : (matOf n n M).IsSymm) {u : QVec} (h : psdTest n M = some u) :
    vecOf n u ⬝ᵥ (matOf n n M *ᵥ vecOf n u) < 0 := by
  have hinv := passInv_psdPass hM
  set S := psdPass n M
  unfold psdTest psdWith at h
  cases h1 : (freeIdx n S).find? fun i ↦ decide (schur n M S i i < 0) with
  | some i =>
    rw [h1] at h
    simp only [Option.elim_some, Option.some.injEq] at h
    subst h
    have := List.find?_some h1
    rw [decide_eq_true_eq, schur_eq] at this
    exact this
  | none =>
    rw [h1] at h
    cases h2 : (pairs (freeIdx n S)).find? fun p ↦ decide (schur n M S p.1 p.2 ≠ 0) with
    | none => rw [h2] at h; simp at h
    | some p =>
      rw [h2] at h
      simp only [Option.elim_some, Option.elim_none, Option.some.injEq] at h
      subst h
      have hne := List.find?_some h2
      rw [decide_eq_true_eq] at hne
      have hmem := mem_pairs.mp (List.mem_of_find?_eq_some h2)
      have hdiag (i : ℕ) (hi : i ∈ freeIdx n S) : schur n M S i i = 0 := by
        have h3 := List.find?_eq_none.mp h1 i hi
        simp only [decide_eq_true_eq, not_lt] at h3
        exact le_antisymm (hinv.nonpos i (mem_freeIdx.mp hi).1 (mem_freeIdx.mp hi).2) h3
      have h11 := hdiag _ hmem.1
      have h22 := hdiag _ hmem.2
      have h21 : schur n M S p.2 p.1 = schur n M S p.1 p.2 := by
        rw [schur_eq, schur_eq, dotProduct_mulVec_comm hM]
      rw [pairVec, vecOf_combV]
      simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      rw [← schur_eq, ← schur_eq, ← schur_eq, ← schur_eq, h11, h22, h21]
      nlinarith [sq_pos_of_ne_zero hne]

end Correct

/-! ### Certificates -/

section Certificates

variable {α : Type} {input : α ↪ List Bool}

theorem liftV_polytime : ComputableInPolyTime
    (fun p : (ℕ × QMat) × List ℕ × QVec ↦ liftV p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair (encPair encUnary encQMat) (encPair (encList encUnary) encQVec)) encQVec := by
  unfold liftV block dotN
  fun_prop

/-- The lift of a computed vector. -/
@[fun_prop]
theorem liftV' {n : α → ℕ} {M : α → QMat} {S : α → List ℕ} {w : α → QVec}
    (hn : ComputableInPolyTime n input encUnary)
    (hM : ComputableInPolyTime M input encQMat)
    (hS : ComputableInPolyTime S input (encList encUnary))
    (hw : ComputableInPolyTime w input encQVec) :
    ComputableInPolyTime (fun a ↦ liftV (n a) (M a) (S a) (w a)) input encQVec :=
  liftV_polytime.comp' (g := fun a ↦ ((n a, M a), S a, w a)) ((hn.prod hM).prod (hS.prod hw))

theorem schur_polytime : ComputableInPolyTime
    (fun p : ((ℕ × QMat) × List ℕ) × ℕ × ℕ ↦ schur p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
    (encPair (encPair (encPair encUnary encQMat) (encList encUnary)) (encPair encUnary encUnary))
    encQ := by
  unfold schur bil liftE unitRow dotN
  fun_prop

/-- A Schur complement entry of computed data. -/
@[fun_prop]
theorem schur' {n : α → ℕ} {M : α → QMat} {S : α → List ℕ} {i j : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hM : ComputableInPolyTime M input encQMat)
    (hS : ComputableInPolyTime S input (encList encUnary))
    (hi : ComputableInPolyTime i input encUnary)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a ↦ schur (n a) (M a) (S a) (i a) (j a)) input encQ :=
  schur_polytime.comp' (g := fun a ↦ (((n a, M a), S a), i a, j a))
    (((hn.prod hM).prod hS).prod (hi.prod hj))

theorem psdStep_polytime : ComputableInPolyTime
    (fun q : ((ℕ × QMat) × List ℕ) × ℕ ↦ psdStep q.1.1 q.1.2 q.2)
    (encPair (encPair (encPair encUnary encQMat) (encList encUnary)) encUnary)
    (encList encUnary) := by
  unfold psdStep
  fun_prop

theorem psdPass_polytime : ComputableInPolyTime (fun p : ℕ × QMat ↦ psdPass p.1 p.2)
    (encPair encUnary encQMat) (encList encUnary) := by
  have hlist : ComputableInPolyTime (fun p : ℕ × QMat ↦ List.range p.1)
      (encPair encUnary encQMat) (encList encUnary) := by
    fun_prop
  exact (ComputableInPolyTime.foldlWith_spec (par := fun p ↦ p) (step := psdStep)
    ComputableInPolyTime.id' hlist (ComputableInPolyTime.const [])
    psdStep_polytime (fun _ consumed state ↦ state.Sublist consumed) (fun _ ↦ List.Sublist.slnil)
    (fun x consumed state value _ h ↦ by
      unfold psdStep
      split_ifs
      · exact h.append_right _
      · exact h.trans (List.sublist_append_left _ _))
    hlist.polyBounded_length
    (fun x consumed state hpre h ↦
      length_encList_sublist encUnary (h.trans hpre.sublist))).1

/-- The pass on computed data. -/
@[fun_prop]
theorem psdPass' {n : α → ℕ} {M : α → QMat} (hn : ComputableInPolyTime n input encUnary)
    (hM : ComputableInPolyTime M input encQMat) :
    ComputableInPolyTime (fun a ↦ psdPass (n a) (M a)) input (encList encUnary) :=
  psdPass_polytime.comp' (g := fun a ↦ (n a, M a)) (hn.prod hM)

theorem psdWith_polytime : ComputableInPolyTime
    (fun p : (ℕ × QMat) × List ℕ ↦ psdWith p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encQMat) (encList encUnary)) (encOption encQVec) := by
  unfold psdWith pairVec combV pairs freeIdx liftE unitRow
  fun_prop

theorem psdTest_polytime : ComputableInPolyTime (fun p : ℕ × QMat ↦ psdTest p.1 p.2)
    (encPair encUnary encQMat) (encOption encQVec) := by
  have hn : ComputableInPolyTime (fun p : ℕ × QMat ↦ p.1) (encPair encUnary encQMat)
      encUnary := by fun_prop
  have hM : ComputableInPolyTime (fun p : ℕ × QMat ↦ p.2) (encPair encUnary encQMat)
      encQMat := by fun_prop
  exact psdWith_polytime.comp' (g := fun p : ℕ × QMat ↦ ((p.1, p.2), psdPass p.1 p.2))
    ((hn.prod hM).prod (psdPass' hn hM))

end Certificates

end Background.LinAlg.Impl
