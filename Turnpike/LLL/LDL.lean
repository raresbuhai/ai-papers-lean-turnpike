module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gram–Schmidt data as an `LDLᵀ` factorization

Square rational matrices are functions `ℕ → ℕ → ℚ` of which only the entries below a dimension
`n` matter; sums run over `Finset.range n`. For a positive definite such `A` (the Gram matrix of a
basis `b₀, …, b_{n-1}` in some inner product), the squared Gram–Schmidt lengths `g_t` and the
Gram–Schmidt coefficients `μ_{at}` are the factors of `A = L D Lᵀ` with `L = (μ_{at})` unit lower
triangular and `D = diag(g_t)` (`IsLDL`).

* `exists_ldl`: a positive definite matrix has such a factorization with `D > 0`, by induction on
  the dimension (pivot on `A₀₀ > 0` and factor the Schur complement).
* `IsLDL.qf_eq`, `IsLDL.le_qf`: `xᵀ A x = ∑ₜ D_t ((Lᵀx)_t)²`, hence `D_j x_j² ≤ xᵀ A x` when
  `x` vanishes beyond `j` (the squared length of the projection off the preceding span).
* `IsLDL.diag_eq`: `A_ii = D_i + ∑_{t<i} L_it² D_t`.
* `IsLDL.congrM`: a change of basis by a unit upper triangular `U` (size reduction) keeps `D` and
  replaces `L` by `Uᵀ L`.
-/

@[expose] public section

namespace Turnpike.LLL

open Finset

/-- The quadratic form `∑_{a,b<n} x_a A_ab x_b`. -/
def qf (n : ℕ) (A : ℕ → ℕ → ℚ) (x : ℕ → ℚ) : ℚ :=
  ∑ a ∈ range n, ∑ b ∈ range n, x a * A a b * x b

/-- `A` is symmetric below `n`. -/
def IsSymm (n : ℕ) (A : ℕ → ℕ → ℚ) : Prop :=
  ∀ a < n, ∀ b < n, A a b = A b a

/-- `A` is symmetric and positive definite below `n`. -/
def IsPD (n : ℕ) (A : ℕ → ℕ → ℚ) : Prop :=
  IsSymm n A ∧ ∀ x : ℕ → ℚ, (∃ a < n, x a ≠ 0) → 0 < qf n A x

/-- `A = L D Lᵀ` below `n`, with `L` unit lower triangular. -/
structure IsLDL (n : ℕ) (A L : ℕ → ℕ → ℚ) (D : ℕ → ℚ) : Prop where
  eq : ∀ a < n, ∀ b < n, A a b = ∑ t ∈ range n, L a t * D t * L b t
  diag : ∀ a < n, L a a = 1
  upper : ∀ a < n, ∀ t < n, a < t → L a t = 0

/-- The Schur complement of the entry `A₀₀`, with indices shifted down by one. -/
def schur (A : ℕ → ℕ → ℚ) (a b : ℕ) : ℚ :=
  A (a + 1) (b + 1) - A (a + 1) 0 * A 0 (b + 1) / A 0 0

/-- The congruence `Uᵀ A U` below `n`; for `U` a basis matrix (columns are the basis vectors) and
`A` an inner product, this is the Gram matrix of the basis. -/
def congrM (n : ℕ) (U A : ℕ → ℕ → ℚ) (a b : ℕ) : ℚ :=
  ∑ c ∈ range n, ∑ e ∈ range n, U c a * A c e * U e b

variable {n : ℕ} {A L : ℕ → ℕ → ℚ} {D : ℕ → ℚ}

theorem qf_single (A : ℕ → ℕ → ℚ) {a : ℕ} (ha : a < n) :
    qf n A (fun c ↦ if c = a then 1 else 0) = A a a := by
  simp [qf, ite_mul, mul_ite, Finset.sum_ite_eq', ha]

theorem IsPD.pos_diag (h : IsPD n A) {a : ℕ} (ha : a < n) : 0 < A a a := by
  have := h.2 (fun c ↦ if c = a then 1 else 0) ⟨a, ha, by simp⟩
  rwa [qf_single A ha] at this

/-- The quadratic form of the Schur complement is that of `A` at the lifted vector. -/
theorem qf_schur (A : ℕ → ℕ → ℚ) (hs : IsSymm (n + 1) A) (h0 : A 0 0 ≠ 0) (x : ℕ → ℚ) :
    qf (n + 1) A (fun c ↦ if c = 0 then -(∑ b ∈ range n, A 0 (b + 1) * x b) / A 0 0
      else x (c - 1)) = qf n (schur A) x := by
  set v := ∑ b ∈ range n, A 0 (b + 1) * x b with hv
  have hv' : ∑ a ∈ range n, x a * A (a + 1) 0 = v := by
    refine sum_congr rfl fun a ha ↦ ?_
    rw [hs (a + 1) (by simp at ha; omega) 0 (by omega), mul_comm]
  simp only [qf, sum_range_succ', ↓reduceIte, Nat.add_sub_cancel, Nat.succ_ne_zero]
  simp only [schur, mul_sub, sub_mul, sum_sub_distrib, sum_add_distrib]
  have e1 : ∑ a ∈ range n, x a * A (a + 1) 0 * (-v / A 0 0) = -(v * v) / A 0 0 := by
    rw [← sum_mul, hv']; ring
  have e2 : ∑ b ∈ range n, -v / A 0 0 * A 0 (b + 1) * x b = -(v * v) / A 0 0 := by
    simp_rw [mul_assoc]; rw [← mul_sum, ← hv]; ring
  have e3 : ∑ a ∈ range n, ∑ b ∈ range n, x a * (A (a + 1) 0 * A 0 (b + 1) / A 0 0) * x b =
      v * v / A 0 0 := by
    have hvv : v * v / A 0 0 = (∑ a ∈ range n, x a * A (a + 1) 0) *
        (∑ b ∈ range n, A 0 (b + 1) * x b) / A 0 0 := by rw [hv']
    rw [hvv, sum_mul_sum, sum_div]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [sum_div]
    refine sum_congr rfl fun b _ ↦ ?_
    ring
  rw [e1, e2, e3]
  field_simp
  ring

theorem schur_pd {A : ℕ → ℕ → ℚ} (h : IsPD (n + 1) A) : IsPD n (schur A) := by
  have hs := h.1
  have h0 : 0 < A 0 0 := h.pos_diag (Nat.succ_pos n)
  refine ⟨fun a ha b hb ↦ ?_, fun x ⟨a, ha, hx⟩ ↦ ?_⟩
  · simp only [schur]
    rw [hs (a + 1) (by omega) (b + 1) (by omega), hs (a + 1) (by omega) 0 (by omega),
      hs 0 (by omega) (b + 1) (by omega)]
    ring
  · rw [← qf_schur A hs h0.ne']
    exact h.2 _ ⟨a + 1, by omega, by simpa using hx⟩

/-- **Existence of the factorization.** A positive definite matrix is `L D Lᵀ` with `L` unit lower
triangular and `D > 0`. -/
theorem exists_ldl : ∀ (n : ℕ) (A : ℕ → ℕ → ℚ), IsPD n A →
    ∃ L D, IsLDL n A L D ∧ ∀ t < n, 0 < D t
  | 0, _, _ => ⟨fun _ _ ↦ 1, fun _ ↦ 1, ⟨by simp, by simp, by simp⟩, by simp⟩
  | n + 1, A, h => by
    obtain ⟨L', D', hL', hD'⟩ := exists_ldl n (schur A) (schur_pd h)
    have hs := h.1
    have h0 : 0 < A 0 0 := h.pos_diag (Nat.succ_pos n)
    refine ⟨fun a t ↦ if t = 0 then (if a = 0 then 1 else A a 0 / A 0 0)
        else (if a = 0 then 0 else L' (a - 1) (t - 1)),
      fun t ↦ if t = 0 then A 0 0 else D' (t - 1), ⟨fun a ha b hb ↦ ?_, fun a ha ↦ ?_,
        fun a ha t ht hat ↦ ?_⟩, fun t ht ↦ ?_⟩
    · rw [sum_range_succ']
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rcases a with _ | a <;> rcases b with _ | b
      · simp
      · simp only [↓reduceIte, Nat.succ_ne_zero, zero_mul, sum_const_zero, one_mul,
          zero_add]
        rw [hs 0 (by omega) (b + 1) hb]
        field_simp
      · simp only [↓reduceIte, Nat.succ_ne_zero, mul_zero, sum_const_zero, mul_one,
          zero_add, Nat.add_sub_cancel]
        field_simp
      · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [← hL'.eq a (by omega) b (by omega), schur, hs (b + 1) hb 0 (by omega)]
        field_simp
        ring
    · rcases a with _ | a
      · simp
      · simpa using hL'.diag a (by omega)
    · rcases t with _ | t
      · omega
      · rcases a with _ | a
        · simp
        · simpa using hL'.upper a (by omega) t (by omega) (by omega)
    · rcases t with _ | t
      · simpa using h0
      · simpa using hD' t (by omega)

/-- Only the first `k` columns of `L` meet the first `k` rows. -/
theorem IsLDL.block (h : IsLDL n A L D) {k a b : ℕ} (hk : k ≤ n) (ha : a < k) (hb : b < n) :
    A a b = ∑ t ∈ range k, L a t * D t * L b t := by
  rw [h.eq a (by omega) b hb, ← sum_range_add_sum_Ico _ hk, add_eq_left]
  refine sum_eq_zero fun t ht ↦ ?_
  rw [mem_Ico] at ht
  rw [h.upper a (by omega) t (by omega) (by omega), zero_mul, zero_mul]

theorem IsLDL.qf_eq (h : IsLDL n A L D) (x : ℕ → ℚ) :
    qf n A x = ∑ t ∈ range n, D t * (∑ a ∈ range n, L a t * x a) ^ 2 := by
  unfold qf
  calc ∑ a ∈ range n, ∑ b ∈ range n, x a * A a b * x b
      = ∑ a ∈ range n, ∑ b ∈ range n, ∑ t ∈ range n, x a * (L a t * D t * L b t) * x b := by
        refine sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ ?_
        rw [h.eq a (mem_range.1 ha) b (mem_range.1 hb), mul_sum, sum_mul]
    _ = ∑ t ∈ range n, ∑ a ∈ range n, ∑ b ∈ range n, x a * (L a t * D t * L b t) * x b :=
        (sum_congr rfl fun _ _ ↦ sum_comm).trans sum_comm
    _ = _ := by
        refine sum_congr rfl fun t _ ↦ ?_
        rw [sq, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun a _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun b _ ↦ ?_
        ring

/-- **Projection bound.** If `x` vanishes beyond `j`, then `D_j x_j² ≤ xᵀ A x`. -/
theorem IsLDL.le_qf (h : IsLDL n A L D) (hD : ∀ t < n, 0 ≤ D t) {j : ℕ} (hj : j < n)
    {x : ℕ → ℚ} (hx : ∀ t, j < t → t < n → x t = 0) : D j * x j ^ 2 ≤ qf n A x := by
  rw [h.qf_eq]
  have hsum : ∑ a ∈ range n, L a j * x a = x j := by
    rw [sum_eq_single j]
    · rw [h.diag j hj, one_mul]
    · intro a ha hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [h.upper a (mem_range.1 ha) j hj hlt, zero_mul]
      · rw [hx a hgt (mem_range.1 ha), mul_zero]
    · exact fun hj' ↦ absurd (mem_range.2 hj) hj'
  calc D j * x j ^ 2 = D j * (∑ a ∈ range n, L a j * x a) ^ 2 := by rw [hsum]
    _ ≤ _ := single_le_sum (f := fun t ↦ D t * (∑ a ∈ range n, L a t * x a) ^ 2)
        (fun t ht ↦ mul_nonneg (hD t (mem_range.1 ht)) (sq_nonneg _)) (mem_range.2 hj)

/-- The diagonal: `A_ii = D_i + ∑_{t<i} L_it² D_t`. -/
theorem IsLDL.diag_eq (h : IsLDL n A L D) {i : ℕ} (hi : i < n) :
    A i i = D i + ∑ t ∈ range i, L i t ^ 2 * D t := by
  rw [h.block (k := i + 1) (by omega) (by omega) hi, sum_range_succ, h.diag i hi]
  rw [add_comm]
  congr 1
  · ring
  · refine sum_congr rfl fun t _ ↦ ?_
    ring

/-- Agreement below `n` suffices. -/
theorem IsLDL.congr {L' : ℕ → ℕ → ℚ} {D' : ℕ → ℚ} (h : IsLDL n A L D)
    (hL : ∀ a < n, ∀ t < n, L' a t = L a t) (hD : ∀ t < n, D' t = D t) : IsLDL n A L' D' where
  eq a ha b hb := by
    rw [h.eq a ha b hb]
    refine sum_congr rfl fun t ht ↦ ?_
    rw [hL a ha t (mem_range.1 ht), hL b hb t (mem_range.1 ht), hD t (mem_range.1 ht)]
  diag a ha := by rw [hL a ha a ha, h.diag a ha]
  upper a ha t ht hat := by rw [hL a ha t ht, h.upper a ha t ht hat]

/-- **Change of basis.** For `U` unit upper triangular, `Uᵀ A U = (Uᵀ L) D (Uᵀ L)ᵀ`. -/
theorem IsLDL.congrM {U : ℕ → ℕ → ℚ} (h : IsLDL n A L D) (hU1 : ∀ a < n, U a a = 1)
    (hU0 : ∀ a < n, ∀ c < n, a < c → U c a = 0) :
    IsLDL n (congrM n U A) (fun a t ↦ ∑ c ∈ range n, U c a * L c t) D where
  eq a ha b hb := by
    unfold LLL.congrM
    calc ∑ c ∈ range n, ∑ e ∈ range n, U c a * A c e * U e b
        = ∑ c ∈ range n, ∑ e ∈ range n, ∑ t ∈ range n,
            U c a * (L c t * D t * L e t) * U e b := by
          refine sum_congr rfl fun c hc ↦ sum_congr rfl fun e he ↦ ?_
          rw [h.eq c (mem_range.1 hc) e (mem_range.1 he), mul_sum, sum_mul]
      _ = ∑ t ∈ range n, ∑ c ∈ range n, ∑ e ∈ range n,
            U c a * (L c t * D t * L e t) * U e b :=
          (sum_congr rfl fun _ _ ↦ sum_comm).trans sum_comm
      _ = _ := by
          refine sum_congr rfl fun t _ ↦ ?_
          rw [sum_mul, sum_mul_sum]
          refine sum_congr rfl fun c _ ↦ sum_congr rfl fun e _ ↦ ?_
          ring
  diag a ha := by
    rw [sum_eq_single a]
    · rw [hU1 a ha, h.diag a ha, one_mul]
    · intro c hc hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [h.upper c (mem_range.1 hc) a ha hlt, mul_zero]
      · rw [hU0 a ha c (mem_range.1 hc) hgt, zero_mul]
    · exact fun h' ↦ absurd (mem_range.2 ha) h'
  upper a ha t ht hat := by
    refine sum_eq_zero fun c hc ↦ ?_
    rcases le_or_gt c a with hle | hgt
    · rw [h.upper c (mem_range.1 hc) t ht (by omega), mul_zero]
    · rw [hU0 a ha c (mem_range.1 hc) hgt, zero_mul]

end Turnpike.LLL
