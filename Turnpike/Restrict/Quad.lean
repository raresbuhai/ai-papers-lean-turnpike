module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Abel

/-!
# Quadratic forms, projectors and the trace pairing

Elementary facts about the quadratic form `x ⬝ᵥ (G *ᵥ x)` of a square matrix over an ordered
field, used throughout the restriction algorithm:

* linearity in the matrix (`quad_add`, `quad_sub`, `quad_smul`, `quad_sum`) and the entrywise
  bound `|xᵀ H x| ≤ (∑ |H_ij|) xᵀ x` (`abs_quad_le`);
* orthogonal projectors `P` (symmetric and idempotent): `(P x)ᵀ G (P x) = xᵀ (Pᵀ G P) x`
  (`quad_mulVec`), `xᵀ P x = ‖P x‖²` (`quad_proj`), and matrices *supported* on the range of `P`
  (symmetric with `P G = G`, so `G P = G` and `P G P = G`: `mul_proj_of_supported`);
* positive semidefinite forms: nonnegative diagonal and `2 |Q_ij| ≤ Q_ii + Q_jj`
  (`two_mul_abs_le_of_psd`);
* the trace pairing `frob X H = ∑ X_ij H_ij` and its basic algebra (`frob_eq_trace`, …).
-/

@[expose] public section

namespace Turnpike.Restrict

open Matrix

variable {n : ℕ} {K : Type*} [Field K]

/-! ### Linearity -/

theorem quad_eq_sum (G : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    x ⬝ᵥ (G *ᵥ x) = ∑ i, ∑ j, x i * G i j * x j := by
  simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]

theorem quad_add (G H : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    x ⬝ᵥ ((G + H) *ᵥ x) = x ⬝ᵥ (G *ᵥ x) + x ⬝ᵥ (H *ᵥ x) := by
  rw [add_mulVec, dotProduct_add]

theorem quad_sub (G H : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    x ⬝ᵥ ((G - H) *ᵥ x) = x ⬝ᵥ (G *ᵥ x) - x ⬝ᵥ (H *ᵥ x) := by
  rw [sub_mulVec, dotProduct_sub]

theorem quad_smul (r : K) (G : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    x ⬝ᵥ ((r • G) *ᵥ x) = r * x ⬝ᵥ (G *ᵥ x) := by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem quad_sum {ι : Type*} (s : Finset ι) (G : ι → Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    x ⬝ᵥ ((∑ l ∈ s, G l) *ᵥ x) = ∑ l ∈ s, x ⬝ᵥ (G l *ᵥ x) := by
  rw [sum_mulVec, dotProduct_sum]

theorem quad_one (x : Fin n → K) : x ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) K) *ᵥ x) = x ⬝ᵥ x := by
  rw [one_mulVec]

theorem quad_vecMulVec (u x : Fin n → K) :
    x ⬝ᵥ (vecMulVec u u *ᵥ x) = (u ⬝ᵥ x) * (u ⬝ᵥ x) := by
  rw [quad_eq_sum]
  simp only [vecMulVec_apply, dotProduct, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem single_quad_single (Q : Matrix (Fin n) (Fin n) K) (i j : Fin n) (a b : K) :
    Pi.single i a ⬝ᵥ (Q *ᵥ Pi.single j b) = a * Q i j * b := by
  rw [single_dotProduct]
  simp only [mulVec, dotProduct_single]
  ring

theorem dot_mulVec_left (P : Matrix (Fin n) (Fin n) K) (x w : Fin n → K) :
    (P *ᵥ x) ⬝ᵥ w = x ⬝ᵥ (Pᵀ *ᵥ w) := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

theorem quad_mulVec (P G : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    (P *ᵥ x) ⬝ᵥ (G *ᵥ (P *ᵥ x)) = x ⬝ᵥ ((Pᵀ * G * P) *ᵥ x) := by
  rw [dot_mulVec_left, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- A matrix supported on the range of a symmetric `P` (symmetric with `P G = G`) also has
`G P = G`. -/
theorem mul_proj_of_supported {P G : Matrix (Fin n) (Fin n) K} (hPs : Pᵀ = P) (hGs : Gᵀ = G)
    (hG : P * G = G) : G * P = G := by
  have : (P * G)ᵀ = G := by rw [hG, hGs]
  rwa [transpose_mul, hGs, hPs] at this

theorem proj_mul_mul_proj {P G : Matrix (Fin n) (Fin n) K} (hPs : Pᵀ = P) (hGs : Gᵀ = G)
    (hG : P * G = G) : P * G * P = G := by
  rw [hG, mul_proj_of_supported hPs hGs hG]

/-- For a supported `G`, the quadratic form only sees the projection. -/
theorem quad_proj_supported {P G : Matrix (Fin n) (Fin n) K} (hPs : Pᵀ = P) (hGs : Gᵀ = G)
    (hG : P * G = G) (x : Fin n → K) :
    (P *ᵥ x) ⬝ᵥ (G *ᵥ (P *ᵥ x)) = x ⬝ᵥ (G *ᵥ x) := by
  rw [quad_mulVec, hPs, proj_mul_mul_proj hPs hGs hG]

/-- `xᵀ P x = ‖P x‖²` for an orthogonal projector. -/
theorem quad_proj {P : Matrix (Fin n) (Fin n) K} (hPs : Pᵀ = P) (hP : P * P = P)
    (x : Fin n → K) : x ⬝ᵥ (P *ᵥ x) = (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
  rw [dot_mulVec_left, hPs, mulVec_mulVec, hP]

/-! ### The trace pairing -/

/-- The trace pairing `⟨X, H⟩ = ∑ X_ij H_ij`. -/
def frob (X H : Matrix (Fin n) (Fin n) K) : K := ∑ i, ∑ j, X i j * H i j

theorem frob_eq_trace (X H : Matrix (Fin n) (Fin n) K) : frob X H = (Xᵀ * H).trace := by
  rw [frob, trace]
  exact Finset.sum_comm

theorem frob_comm (X H : Matrix (Fin n) (Fin n) K) : frob X H = frob H X := by
  simp only [frob, mul_comm]

theorem frob_add (X H H' : Matrix (Fin n) (Fin n) K) : frob X (H + H') = frob X H + frob X H' := by
  simp only [frob, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem frob_sub (X H H' : Matrix (Fin n) (Fin n) K) : frob X (H - H') = frob X H - frob X H' := by
  simp only [frob, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem frob_smul (X H : Matrix (Fin n) (Fin n) K) (r : K) : frob X (r • H) = r * frob X H := by
  simp only [frob, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem frob_smul_left (X H : Matrix (Fin n) (Fin n) K) (r : K) :
    frob (r • X) H = r * frob X H := by
  rw [frob_comm, frob_smul, frob_comm]

theorem frob_add_left (X X' H : Matrix (Fin n) (Fin n) K) :
    frob (X + X') H = frob X H + frob X' H := by
  rw [frob_comm, frob_add, frob_comm, frob_comm H]

theorem frob_sum {ι : Type*} (s : Finset ι) (X : Matrix (Fin n) (Fin n) K)
    (H : ι → Matrix (Fin n) (Fin n) K) : frob X (∑ l ∈ s, H l) = ∑ l ∈ s, frob X (H l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frob]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, frob_add, ih]

theorem frob_vecMulVec (Y : Matrix (Fin n) (Fin n) K) (v : Fin n → K) :
    frob Y (vecMulVec v v) = v ⬝ᵥ (Y *ᵥ v) := by
  rw [quad_eq_sum, frob]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp only [vecMulVec_apply]; ring

theorem frob_transpose (X H : Matrix (Fin n) (Fin n) K) : frob Xᵀ Hᵀ = frob X H := by
  simp only [frob, transpose_apply]; exact Finset.sum_comm

/-- `⟨P X P, H⟩ = ⟨X, P H P⟩` for a symmetric `P`. -/
theorem frob_proj {P : Matrix (Fin n) (Fin n) K} (hPs : Pᵀ = P)
    (X H : Matrix (Fin n) (Fin n) K) : frob (P * X * P) H = frob X (P * H * P) := by
  rw [frob_eq_trace, frob_eq_trace, transpose_mul, transpose_mul, hPs, Matrix.mul_assoc P,
    trace_mul_comm P]
  simp only [Matrix.mul_assoc]

theorem trace_eq_frob_proj {P Y : Matrix (Fin n) (Fin n) K} (hPs : Pᵀ = P) (hYs : Yᵀ = Y)
    (hY : P * Y = Y) : frob Y P = Y.trace := by
  rw [frob_eq_trace, hYs, mul_proj_of_supported hPs hYs hY]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Quadratic forms -/

theorem dot_self_nonneg (x : Fin n → K) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

theorem mul_self_le_dot_self (x : Fin n → K) (i : Fin n) : x i * x i ≤ x ⬝ᵥ x :=
  Finset.single_le_sum (f := fun k ↦ x k * x k) (fun k _ ↦ mul_self_nonneg (x k))
    (Finset.mem_univ i)

theorem abs_mul_abs_le_dot (x : Fin n → K) (i j : Fin n) : |x i| * |x j| ≤ x ⬝ᵥ x := by
  have hi := mul_self_le_dot_self x i
  have hj := mul_self_le_dot_self x j
  have h1 : |x i| * |x i| = x i * x i := abs_mul_abs_self _
  have h2 : |x j| * |x j| = x j * x j := abs_mul_abs_self _
  nlinarith [sq_nonneg (|x i| - |x j|)]

/-- The entrywise bound `|xᵀ H x| ≤ (∑ |H_ij|) xᵀ x`. -/
theorem abs_quad_le (H : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    |x ⬝ᵥ (H *ᵥ x)| ≤ (∑ i, ∑ j, |H i j|) * (x ⬝ᵥ x) := by
  rw [quad_eq_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_mul]
  have := abs_mul_abs_le_dot x i j
  have h0 : 0 ≤ |H i j| := abs_nonneg _
  nlinarith

/-- A lower bound by the entrywise bound. -/
theorem neg_quad_le (H : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    -((∑ i, ∑ j, |H i j|) * (x ⬝ᵥ x)) ≤ x ⬝ᵥ (H *ᵥ x) :=
  neg_le_of_abs_le (abs_quad_le H x)

/-! ### Projectors -/

theorem quad_proj_nonneg {P : Matrix (Fin n) (Fin n) K} (hPs : Pᵀ = P) (hP : P * P = P)
    (x : Fin n → K) : 0 ≤ x ⬝ᵥ (P *ᵥ x) := by
  rw [quad_proj hPs hP]; exact dot_self_nonneg _

/-- `xᵀ P x ≤ xᵀ x` for an orthogonal projector. -/
theorem quad_proj_le {P : Matrix (Fin n) (Fin n) K} (hPs : Pᵀ = P) (hP : P * P = P)
    (x : Fin n → K) : x ⬝ᵥ (P *ᵥ x) ≤ x ⬝ᵥ x := by
  have h1 : (1 - P)ᵀ = 1 - P := by rw [transpose_sub, transpose_one, hPs]
  have h2 : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hP]; abel
  have := quad_proj_nonneg h1 h2 x
  rw [quad_sub, quad_one] at this
  linarith

/-! ### Positive semidefinite forms -/

omit [IsStrictOrderedRing K] in
theorem diag_nonneg_of_psd {Q : Matrix (Fin n) (Fin n) K} (hQ : ∀ x, 0 ≤ x ⬝ᵥ (Q *ᵥ x))
    (i : Fin n) : 0 ≤ Q i i := by
  have := hQ (Pi.single i 1)
  rwa [single_quad_single, one_mul, mul_one] at this

/-- `2 |Q_ij| ≤ Q_ii + Q_jj` for a symmetric positive semidefinite `Q`. -/
theorem two_mul_abs_le_of_psd {Q : Matrix (Fin n) (Fin n) K} (hQs : Qᵀ = Q)
    (hQ : ∀ x, 0 ≤ x ⬝ᵥ (Q *ᵥ x)) (i j : Fin n) : 2 * |Q i j| ≤ Q i i + Q j j := by
  have hji : Q j i = Q i j := by
    have := congrFun (congrFun hQs i) j
    simpa [transpose_apply] using this
  have key : ∀ s : K, 0 ≤ Q i i + s * s * Q j j + 2 * s * Q i j := by
    intro s
    have := hQ (Pi.single i 1 + Pi.single j s)
    simp only [mulVec_add, add_dotProduct, dotProduct_add, single_quad_single, hji] at this
    linarith
  rcases le_total 0 (Q i j) with h | h
  · rw [abs_of_nonneg h]; linarith [key (-1)]
  · rw [abs_of_nonpos h]; linarith [key 1]

/-- The entries of a symmetric positive semidefinite matrix are bounded by its trace. -/
theorem abs_le_trace_of_psd {Q : Matrix (Fin n) (Fin n) K} (hQs : Qᵀ = Q)
    (hQ : ∀ x, 0 ≤ x ⬝ᵥ (Q *ᵥ x)) (i j : Fin n) : |Q i j| ≤ Q.trace := by
  have hdiag : ∀ k, Q k k ≤ Q.trace := fun k ↦
    Finset.single_le_sum (f := fun k ↦ Q k k) (fun k _ ↦ diag_nonneg_of_psd hQ k)
      (Finset.mem_univ k)
  have := two_mul_abs_le_of_psd hQs hQ i j
  linarith [hdiag i, hdiag j]

end Turnpike.Restrict
