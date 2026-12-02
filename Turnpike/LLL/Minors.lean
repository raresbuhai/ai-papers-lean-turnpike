module

public import Turnpike.LLL.LDL
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Gram–Schmidt data from leading minors

For a matrix `A : ℕ → ℕ → ℚ`, `delta A k` is the leading `k × k` minor `Δ_k` and `lam A i j` the
minor `λ_ij` on the rows `0, …, j` and the columns `0, …, j - 1, i`. If `A = L D Lᵀ` with `L`
unit lower triangular, both are products of triangular determinants:
`Δ_k = ∏_{t<k} D_t` (`IsLDL.delta_eq`) and `λ_ij = Δ_{j+1} L_ij` (`IsLDL.lam_eq`). Hence for a
positive definite `A` the factorization is unique and given by `gsD A j = Δ_{j+1} / Δ_j` and
`gsMu A i j = λ_ij / Δ_{j+1}` (`IsPD.ldl`): these are the exact formulas the algorithm evaluates
with integer determinants.

The second part translates to Mathlib matrices on `Fin n` (`toM`, `toV`, `ofV`): the quadratic
form is a dot product (`qf_eq_dot`), the Gram matrix of a basis is `Uᵀ A U` (`toM_congrM`), Gram
matrices compose (`congrM_congrM`), and a congruence by an invertible matrix keeps positive
definiteness (`IsPD.congrM`).
-/

@[expose] public section

namespace Turnpike.LLL

open Finset Matrix

/-- The leading principal minor `Δ_k = det (A_ab)_{a,b<k}`. -/
def delta (A : ℕ → ℕ → ℚ) (k : ℕ) : ℚ :=
  (Matrix.of fun a b : Fin k ↦ A a b).det

/-- The minor `λ_ij` on the rows `0, …, j` and the columns `0, …, j - 1, i`. -/
def lam (A : ℕ → ℕ → ℚ) (i j : ℕ) : ℚ :=
  (Matrix.of fun a b : Fin (j + 1) ↦ A a (if (b : ℕ) = j then i else b)).det

/-- The squared Gram–Schmidt lengths `g_j = Δ_{j+1} / Δ_j`. -/
def gsD (A : ℕ → ℕ → ℚ) (j : ℕ) : ℚ :=
  delta A (j + 1) / delta A j

/-- The Gram–Schmidt coefficients `μ_ij = λ_ij / Δ_{j+1}` (`j < i`), completed to a unit lower
triangular matrix. -/
def gsMu (A : ℕ → ℕ → ℚ) (i j : ℕ) : ℚ :=
  if j < i then lam A i j / delta A (j + 1) else if j = i then 1 else 0

variable {n : ℕ} {A L : ℕ → ℕ → ℚ} {D : ℕ → ℚ}

theorem IsLDL.det_lower (h : IsLDL n A L D) {k : ℕ} (hk : k ≤ n) :
    (Matrix.of fun a t : Fin k ↦ L a t).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (fun a t hat ↦ ?_)]
  · exact Finset.prod_eq_one fun a _ ↦ h.diag a (by omega)
  · exact h.upper a (by omega) t (by omega) (OrderDual.toDual_lt_toDual.mp hat)

/-- `Δ_k = ∏_{t<k} D_t`. -/
theorem IsLDL.delta_eq (h : IsLDL n A L D) {k : ℕ} (hk : k ≤ n) :
    delta A k = ∏ t ∈ range k, D t := by
  have hM : (Matrix.of fun a b : Fin k ↦ A a b) =
      (Matrix.of fun a t : Fin k ↦ L a t) * Matrix.diagonal (fun t : Fin k ↦ D t) *
        (Matrix.of fun a t : Fin k ↦ L a t)ᵀ := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.of_apply, Matrix.transpose_apply]
    rw [h.block hk a.isLt (by omega),
      ← Fin.sum_univ_eq_sum_range (fun t ↦ L a t * D t * L b t)]
  unfold delta
  rw [hM, det_mul, det_mul, det_diagonal, det_transpose, h.det_lower hk, one_mul, mul_one,
    Fin.prod_univ_eq_prod_range (fun t ↦ D t)]

/-- `λ_ij = Δ_{j+1} L_ij`. -/
theorem IsLDL.lam_eq (h : IsLDL n A L D) {i j : ℕ} (hi : i < n) (hj : j < n) :
    lam A i j = (∏ t ∈ range (j + 1), D t) * L i j := by
  set col : Fin (j + 1) → ℕ := fun b ↦ if (b : ℕ) = j then i else b with hcol_def
  have hcol : ∀ b, col b < n := fun b ↦ by
    simp only [hcol_def]
    split_ifs <;> omega
  have hM : (Matrix.of fun a b : Fin (j + 1) ↦ A a (col b)) =
      (Matrix.of fun a t : Fin (j + 1) ↦ L a t) * Matrix.diagonal (fun t : Fin (j + 1) ↦ D t) *
        (Matrix.of fun t b : Fin (j + 1) ↦ L (col b) t) := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.of_apply]
    rw [h.block (k := j + 1) (by omega) a.isLt (hcol b),
      ← Fin.sum_univ_eq_sum_range (fun t ↦ L a t * D t * L (col b) t)]
  have hN : (Matrix.of fun t b : Fin (j + 1) ↦ L (col b) t).det = L i j := by
    rw [Matrix.det_of_isUpperTriangular (fun t b hbt ↦ ?_)]
    · rw [Fin.prod_univ_castSucc]
      simp only [Matrix.of_apply, Fin.val_last, Fin.val_castSucc, hcol_def, ↓reduceIte]
      rw [Finset.prod_eq_one, one_mul]
      intro b _
      have hb : (b : ℕ) ≠ j := by omega
      simp only [hb, ↓reduceIte]
      exact h.diag b (by omega)
    · have hbt' : (b : ℕ) < t := hbt
      have hb : (b : ℕ) ≠ j := by omega
      simp only [Matrix.of_apply, hcol_def, hb, ↓reduceIte]
      exact h.upper b (by omega) t (by omega) hbt'
  change (Matrix.of fun a b : Fin (j + 1) ↦ A a (col b)).det = _
  rw [hM, det_mul, det_mul, det_diagonal,
    h.det_lower (by omega), one_mul, hN, Fin.prod_univ_eq_prod_range (fun t ↦ D t)]

theorem IsLDL.delta_pos (h : IsLDL n A L D) (hD : ∀ t < n, 0 < D t) {k : ℕ} (hk : k ≤ n) :
    0 < delta A k := by
  rw [h.delta_eq hk]
  exact prod_pos fun t ht ↦ hD t (by simp at ht; omega)

theorem IsLDL.gsD_eq (h : IsLDL n A L D) (hD : ∀ t < n, 0 < D t) {j : ℕ} (hj : j < n) :
    gsD A j = D j := by
  unfold gsD
  rw [h.delta_eq hj, h.delta_eq (by omega), prod_range_succ]
  have := (h.delta_eq (k := j) (by omega)) ▸ h.delta_pos hD (k := j) (by omega)
  field_simp

theorem IsLDL.gsMu_eq (h : IsLDL n A L D) (hD : ∀ t < n, 0 < D t) {i j : ℕ} (hi : i < n)
    (hj : j < n) : gsMu A i j = L i j := by
  unfold gsMu
  split_ifs with hji hji'
  · rw [h.lam_eq hi hj, h.delta_eq (by omega)]
    have := (h.delta_eq (k := j + 1) (by omega)) ▸ h.delta_pos hD (k := j + 1) (by omega)
    field_simp
  · subst hji'
    rw [h.diag j hj]
  · rw [h.upper i hi j hj (by omega)]

/-- **The Gram–Schmidt factorization.** A positive definite `A` is `gsMu A · diag (gsD A) ·
(gsMu A)ᵀ`. -/
theorem IsPD.ldl (hA : IsPD n A) : IsLDL n A (gsMu A) (gsD A) := by
  obtain ⟨L, D, h, hD⟩ := exists_ldl n A hA
  exact h.congr (fun a ha t ht ↦ h.gsMu_eq hD ha ht) (fun t ht ↦ h.gsD_eq hD ht)

theorem IsPD.gsD_pos (hA : IsPD n A) {t : ℕ} (ht : t < n) : 0 < gsD A t := by
  obtain ⟨L, D, h, hD⟩ := exists_ldl n A hA
  rw [h.gsD_eq hD ht]
  exact hD t ht

theorem IsPD.delta_pos (hA : IsPD n A) {k : ℕ} (hk : k ≤ n) : 0 < delta A k := by
  obtain ⟨L, D, h, hD⟩ := exists_ldl n A hA
  exact h.delta_pos hD hk

/-- The factorization is unique: any `L D Lᵀ` with `D > 0` is the Gram–Schmidt one. -/
theorem IsLDL.eq_gs (h : IsLDL n A L D) (hD : ∀ t < n, 0 < D t) :
    (∀ j < n, gsD A j = D j) ∧ ∀ i < n, ∀ j < n, gsMu A i j = L i j :=
  ⟨fun _ hj ↦ h.gsD_eq hD hj, fun _ hi _ hj ↦ h.gsMu_eq hD hi hj⟩

/-! ### Mathlib matrices -/

/-- The `n × n` Mathlib matrix of `M`. -/
def toM (n : ℕ) (M : ℕ → ℕ → ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun a b ↦ M a b

/-- The first `n` entries of `x`. -/
def toV (n : ℕ) (x : ℕ → ℚ) : Fin n → ℚ :=
  fun a ↦ x a

/-- A vector on `Fin n`, extended by `0`. -/
def ofV {n : ℕ} (v : Fin n → ℚ) : ℕ → ℚ :=
  fun c ↦ if h : c < n then v ⟨c, h⟩ else 0

@[simp]
theorem toV_ofV {n : ℕ} (v : Fin n → ℚ) : toV n (ofV v) = v := by
  funext a
  simp [toV, ofV]

theorem qf_eq_dot (n : ℕ) (A : ℕ → ℕ → ℚ) (x : ℕ → ℚ) :
    qf n A x = toV n x ⬝ᵥ (toM n A *ᵥ toV n x) := by
  simp only [qf, dotProduct, mulVec, toV, toM, Matrix.of_apply, Finset.sum_range, mul_sum]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  ring

theorem toM_congrM (n : ℕ) (U A : ℕ → ℕ → ℚ) :
    toM n (congrM n U A) = (toM n U)ᵀ * toM n A * toM n U := by
  ext a b
  simp only [toM, congrM, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Finset.sum_range, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The basis matrix with columns `∑_j B_cj U_ji`. -/
def mulM (n : ℕ) (B U : ℕ → ℕ → ℚ) (c i : ℕ) : ℚ :=
  ∑ j ∈ range n, B c j * U j i

theorem toM_mulM (n : ℕ) (B U : ℕ → ℕ → ℚ) : toM n (mulM n B U) = toM n B * toM n U := by
  ext a b
  simp [toM, mulM, Matrix.mul_apply, Finset.sum_range]

theorem toM_inj {n : ℕ} {M M' : ℕ → ℕ → ℚ} (h : toM n M = toM n M') {a b : ℕ} (ha : a < n)
    (hb : b < n) : M a b = M' a b :=
  congrFun (congrFun h ⟨a, ha⟩) ⟨b, hb⟩

/-- Gram matrices compose: the Gram matrix of `B U` is `Uᵀ (Bᵀ A B) U`. -/
theorem congrM_mulM (n : ℕ) (B U A : ℕ → ℕ → ℚ) {a b : ℕ} (ha : a < n) (hb : b < n) :
    congrM n (mulM n B U) A a b = congrM n U (congrM n B A) a b := by
  refine toM_inj ?_ ha hb
  rw [toM_congrM, toM_congrM, toM_congrM, toM_mulM, transpose_mul]
  simp only [Matrix.mul_assoc]

theorem qf_congrM (n : ℕ) (U A : ℕ → ℕ → ℚ) (x : ℕ → ℚ) :
    qf n (congrM n U A) x = qf n A (ofV (toM n U *ᵥ toV n x)) := by
  rw [qf_eq_dot, qf_eq_dot, toV_ofV, toM_congrM, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose]

/-- A congruence by an invertible matrix keeps positive definiteness. -/
theorem IsPD.congrM {U : ℕ → ℕ → ℚ} (hA : IsPD n A) (hU : (toM n U).det ≠ 0) :
    IsPD n (congrM n U A) := by
  refine ⟨fun a ha b hb ↦ ?_, fun x ⟨a, ha, hx⟩ ↦ ?_⟩
  · unfold LLL.congrM
    rw [sum_comm]
    refine sum_congr rfl fun c hc ↦ sum_congr rfl fun e he ↦ ?_
    rw [hA.1 e (mem_range.1 he) c (mem_range.1 hc)]
    ring
  · rw [qf_congrM]
    refine hA.2 _ ?_
    by_contra hall
    push Not at hall
    have h0 : toM n U *ᵥ toV n x = 0 := by
      funext c
      have := hall c c.isLt
      simpa [ofV] using this
    have := congrFun (eq_zero_of_mulVec_eq_zero hU h0) ⟨a, ha⟩
    exact hx (by simpa [toV] using this)

end Turnpike.LLL
