module

public import Turnpike.LLL.Minors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Swapping two adjacent basis vectors

Swapping the basis vectors `k` and `k + 1` permutes the Gram matrix (`swapM`). It keeps the
leading minors `Δ_t` with `t ≠ k + 1` (`delta_swapM`), since for `t ≤ k` the leading block is
untouched and for `t ≥ k + 2` it is conjugated by a transposition. The remaining minor satisfies

`Δ'_{k+1} ≤ Δ_k (g_{k+1} + μ_{k+1,k}² g_k)` (`delta_swapM_le`):

the new `k`-th squared Gram–Schmidt length is at most the squared length of the projection of
`b_{k+1}` off `b₀, …, b_{k-1}`, which is `g_{k+1} + μ² g_k`. We exhibit that projection: a vector
`y` with `y_{k+1} = 1`, `y_k = 0` whose coordinates below `k` solve the unit triangular system
`(Lᵀ y)_t = 0` (`IsLDL.exists_solve`), and apply the projection bound `IsLDL.le_qf` to the swapped
matrix.
-/

@[expose] public section

namespace Turnpike.LLL

open Finset Matrix

/-- The transposition of `k` and `k + 1`. -/
def swapIdx (k a : ℕ) : ℕ :=
  if a = k then k + 1 else if a = k + 1 then k else a

/-- The matrix `A` with the indices `k` and `k + 1` swapped. -/
def swapM (k : ℕ) (A : ℕ → ℕ → ℚ) (a b : ℕ) : ℚ :=
  A (swapIdx k a) (swapIdx k b)

variable {n : ℕ} {A L : ℕ → ℕ → ℚ} {D : ℕ → ℚ}

theorem swapIdx_swapIdx (k a : ℕ) : swapIdx k (swapIdx k a) = a := by
  unfold swapIdx
  split_ifs <;> omega

theorem swapIdx_lt {k a : ℕ} (hk : k + 1 < n) (ha : a < n) : swapIdx k a < n := by
  unfold swapIdx
  split_ifs <;> omega

theorem swapIdx_of_lt {k a : ℕ} (ha : a < k) : swapIdx k a = a := by
  unfold swapIdx
  split_ifs <;> omega

theorem sum_swapIdx {k : ℕ} (hk : k + 1 < n) (f : ℕ → ℚ) :
    ∑ a ∈ range n, f (swapIdx k a) = ∑ a ∈ range n, f a :=
  sum_nbij' (swapIdx k) (swapIdx k) (fun _ ha ↦ mem_range.2 (swapIdx_lt hk (mem_range.1 ha)))
    (fun _ ha ↦ mem_range.2 (swapIdx_lt hk (mem_range.1 ha))) (fun a _ ↦ swapIdx_swapIdx k a)
    (fun a _ ↦ swapIdx_swapIdx k a) (fun _ _ ↦ rfl)

theorem qf_swapM {k : ℕ} (hk : k + 1 < n) (A : ℕ → ℕ → ℚ) (x : ℕ → ℚ) :
    qf n (swapM k A) x = qf n A (fun a ↦ x (swapIdx k a)) := by
  unfold qf swapM
  calc ∑ a ∈ range n, ∑ b ∈ range n, x a * A (swapIdx k a) (swapIdx k b) * x b
      = ∑ a ∈ range n, ∑ b ∈ range n, x (swapIdx k a) *
          A (swapIdx k (swapIdx k a)) (swapIdx k b) * x b :=
        (sum_swapIdx hk (fun a ↦ ∑ b ∈ range n, x a * A (swapIdx k a) (swapIdx k b) * x b)).symm
    _ = _ := by
        refine sum_congr rfl fun a _ ↦ ?_
        rw [← sum_swapIdx hk]
        refine sum_congr rfl fun b _ ↦ ?_
        rw [swapIdx_swapIdx, swapIdx_swapIdx]

theorem IsPD.swapM (hA : IsPD n A) {k : ℕ} (hk : k + 1 < n) : IsPD n (swapM k A) := by
  refine ⟨fun a ha b hb ↦ hA.1 _ (swapIdx_lt hk ha) _ (swapIdx_lt hk hb), fun x ⟨a, ha, hx⟩ ↦ ?_⟩
  rw [qf_swapM hk]
  exact hA.2 _ ⟨swapIdx k a, swapIdx_lt hk ha, by rwa [swapIdx_swapIdx]⟩

/-- The transposition of `k` and `k + 1` in `Fin t`. -/
theorem val_swap {t k : ℕ} (hk1 : k + 1 < t) (a : Fin t) :
    ((Equiv.swap (⟨k, by omega⟩ : Fin t) ⟨k + 1, hk1⟩ a : Fin t) : ℕ) = swapIdx k a := by
  rw [Equiv.swap_apply_def]
  unfold swapIdx
  by_cases h1 : (a : ℕ) = k
  · have : a = ⟨k, by omega⟩ := Fin.ext h1
    simp [this]
  · by_cases h2 : (a : ℕ) = k + 1
    · have : a = ⟨k + 1, hk1⟩ := Fin.ext h2
      simp [this]
    · have h1' : a ≠ ⟨k, by omega⟩ := fun h ↦ h1 (by simp [h])
      have h2' : a ≠ ⟨k + 1, hk1⟩ := fun h ↦ h2 (by simp [h])
      simp [h1, h2, h1', h2']

/-- Swapping `k` and `k + 1` keeps every leading minor except `Δ_{k+1}`. -/
theorem delta_swapM (A : ℕ → ℕ → ℚ) {k t : ℕ} (ht : t ≠ k + 1) :
    delta (swapM k A) t = delta A t := by
  unfold delta swapM
  rcases le_or_gt t k with htk | htk
  · congr 1
    ext a b
    simp only [Matrix.of_apply]
    rw [swapIdx_of_lt (show (a : ℕ) < k by omega), swapIdx_of_lt (show (b : ℕ) < k by omega)]
  · have hk1 : k + 1 < t := by omega
    set e : Equiv.Perm (Fin t) := Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk1⟩ with he_def
    have he : ∀ a : Fin t, ((e a : Fin t) : ℕ) = swapIdx k a := val_swap hk1
    rw [← det_submatrix_equiv_self e (Matrix.of fun a b : Fin t ↦ A a b)]
    congr 1
    ext a b
    simp [he]

/-- Unit triangular systems are solvable: there is `y`, zero from `k` on, with
`∑_{a<k} L_at y_a = w_t` for `t < k`. -/
theorem IsLDL.exists_solve (h : IsLDL n A L D) {k : ℕ} (hk : k ≤ n) (w : ℕ → ℚ) :
    ∃ y : ℕ → ℚ, (∀ a, k ≤ a → y a = 0) ∧ ∀ t < k, ∑ a ∈ range k, L a t * y a = w t := by
  set M : Matrix (Fin k) (Fin k) ℚ := (Matrix.of fun a t : Fin k ↦ L a t)ᵀ with hM_def
  have hM : M.det = 1 := by rw [hM_def, det_transpose, h.det_lower hk]
  set z := M⁻¹ *ᵥ toV k w with hz_def
  have hz : M *ᵥ z = toV k w := by
    rw [hz_def, mulVec_mulVec, mul_nonsing_inv M (by rw [hM]; exact isUnit_one), one_mulVec]
  refine ⟨ofV z, fun a ha ↦ by
    simp only [ofV, show ¬ a < k by omega, ↓reduceDIte], fun t ht ↦ ?_⟩
  have := congrFun hz ⟨t, ht⟩
  simp only [mulVec, dotProduct, hM_def, transpose_apply, of_apply, toV] at this
  rw [Finset.sum_range]
  simpa [ofV] using this

/-- **The swap bound.** `Δ'_{k+1} ≤ Δ_k (g_{k+1} + μ_{k+1,k}² g_k)`. -/
theorem delta_swapM_le (hA : IsPD n A) {k : ℕ} (hk : k + 1 < n) :
    delta (swapM k A) (k + 1) ≤
      delta A k * (gsD A (k + 1) + gsMu A (k + 1) k ^ 2 * gsD A k) := by
  have hA' := hA.swapM hk
  have hL := hA.ldl
  have hL' := hA'.ldl
  obtain ⟨y, -, hy⟩ := hL.exists_solve (k := k) (by omega) (fun t ↦ -gsMu A (k + 1) t)
  set y' : ℕ → ℚ := fun a ↦ if a < k then y a else if a = k + 1 then 1 else 0 with hy'_def
  have hs : ∀ t < n, ∑ a ∈ range n, gsMu A a t * y' a =
      if t < k then 0 else gsMu A (k + 1) t := by
    intro t ht
    rw [← sum_range_add_sum_Ico _ (show k ≤ n by omega)]
    have h1 : ∑ a ∈ range k, gsMu A a t * y' a = ∑ a ∈ range k, gsMu A a t * y a :=
      sum_congr rfl fun a ha ↦ by simp [hy'_def, mem_range.1 ha]
    have h2 : ∑ a ∈ Ico k n, gsMu A a t * y' a = gsMu A (k + 1) t := by
      rw [sum_eq_single (k + 1)]
      · simp [hy'_def]
      · intro a ha hne
        simp only [mem_Ico] at ha
        simp [hy'_def, hne, show ¬ a < k by omega]
      · intro h
        exact absurd (mem_Ico.2 ⟨by omega, hk⟩) h
    rw [h1, h2]
    split_ifs with htk
    · rw [hy t htk]
      ring
    · rw [sum_eq_zero fun a ha ↦ by
        rw [hL.upper a (by simp at ha; omega) t ht (by simp at ha; omega), zero_mul], zero_add]
  have hq : qf n A y' = gsD A k * gsMu A (k + 1) k ^ 2 + gsD A (k + 1) := by
    rw [hL.qf_eq, sum_eq_add k (k + 1) (by omega)]
    · rw [hs k (by omega), hs (k + 1) hk]
      simp only [lt_irrefl, show ¬ k + 1 < k by omega, ↓reduceIte, hL.diag (k + 1) hk]
      ring
    · intro t ht hne
      rw [hs t (mem_range.1 ht)]
      split_ifs with htk
      · simp
      · rw [hL.upper (k + 1) hk t (mem_range.1 ht) (by omega)]
        simp
    · exact fun h ↦ absurd (mem_range.2 (by omega)) h
    · exact fun h ↦ absurd (mem_range.2 hk) h
  set x : ℕ → ℚ := fun a ↦ y' (swapIdx k a) with hx_def
  have hx : gsD (swapM k A) k * x k ^ 2 ≤ qf n (swapM k A) x := by
    refine hL'.le_qf (fun t ht ↦ (hA'.gsD_pos ht).le) (by omega) fun t ht htn ↦ ?_
    simp only [hx_def, hy'_def, swapIdx]
    split_ifs <;> first | rfl | omega
  have hxk : x k = 1 := by simp [hx_def, hy'_def, swapIdx]
  have hqx : qf n (swapM k A) x = qf n A y' := by
    rw [qf_swapM hk]
    congr 1
    funext a
    simp [hx_def, swapIdx_swapIdx]
  have hd : delta (swapM k A) (k + 1) = delta A k * gsD (swapM k A) k := by
    have hpos := hA'.delta_pos (k := k) (by omega)
    rw [delta_swapM A (show k ≠ k + 1 by omega)] at hpos
    unfold gsD
    rw [delta_swapM A (show k ≠ k + 1 by omega)]
    field_simp
  rw [hd]
  have hdpos := hA.delta_pos (k := k) (by omega)
  refine mul_le_mul_of_nonneg_left ?_ hdpos.le
  rw [hxk, one_pow, mul_one, hqx, hq] at hx
  linarith

end Turnpike.LLL
