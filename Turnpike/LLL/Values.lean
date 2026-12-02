module

public import Turnpike.LLL.Algorithm
public import Turnpike.LLL.Swap
public import Turnpike.LLL.Bounds

/-!
# What the list program computes

Value lemmas for the operations of `Turnpike.LLL.Impl`, read as rational matrices `qm A` (entry
`(a, b)` of the table `A`, cast to `ℚ`): the Gram matrix is `congrM` (`qm_gram`), the integer
determinants are the minors `delta`, `lam` (`getD_deltas`, `qm_lams`), size reduction multiplies
the basis by a unit upper triangular matrix (`qm_reduce`), and `swapCols` permutes columns
(`ent_swapCols`). The rounding recursion for the size-reduction coefficients is `coeffs_spec`.
-/

@[expose] public section

open Background

namespace Turnpike.LLL.Impl

open Finset Cslib Cslib.Circuits

/-- An integer table as a rational matrix. -/
def qm (A : ZMat) : ℕ → ℕ → ℚ := fun a b ↦ (ent A a b : ℚ)

theorem sum_map_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem getD_map_range {α : Type*} (n : ℕ) (f : ℕ → α) (x : α) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i x = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem ent_tab {r c : ℕ} (f : ℕ → ℕ → ℤ) {i j : ℕ} (hi : i < r) (hj : j < c) :
    ent (tabulateTable r c f) i j = f i j :=
  rowEntry_tabulateTable_of_lt f hi hj

theorem qm_gram (d : ℕ) (H B : ZMat) {a b : ℕ} (ha : a < d) (hb : b < d) :
    qm (gram d H B) a b = congrM d (qm B) (qm H) a b := by
  simp only [qm, gram, ent_tab _ ha hb, sum_map_range, congrM]
  push_cast
  rfl

theorem getD_deltas (d : ℕ) (A : ZMat) {k : ℕ} (hk : k ≤ d) :
    ((deltas d A).getD k 0 : ℚ) = delta (qm A) k := by
  have h1 : (deltas d A).getD k 0 = Rational.detRows (tabulateTable k k fun a b ↦ ent A a b) := by
    simp [deltas, List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hk]
  rw [h1, Rational.detRows_eq_det_of_rowEntry (Matrix.of fun a b : Fin k ↦ ent A a b)
    (length_tabulateTable ..) (fun a b ↦ rowEntry_tabulateTable_of_lt _ a.isLt b.isLt),
    ← delta_intCast]
  rfl

theorem qm_lams (d : ℕ) (A : ZMat) {i j : ℕ} (hi : i < d) (hj : j < d) :
    qm (lams d A) i j = lam (qm A) i j := by
  simp only [qm, lams, ent_tab _ hi hj]
  rw [Rational.detRows_eq_det_of_rowEntry
    (Matrix.of fun a b : Fin (j + 1) ↦ ent A a (if (b : ℕ) = j then i else b))
    (length_tabulateTable ..) (fun a b ↦ rowEntry_tabulateTable_of_lt _ a.isLt b.isLt),
    Int.cast_det]
  rfl

/-! ### The rounding recursion -/

theorem length_setAt (i : ℕ) (cs : List ℤ) (j : ℕ) (c : ℤ) : (setAt i cs j c).length = i := by
  simp [setAt]

theorem getD_setAt (i : ℕ) (cs : List ℤ) (j : ℕ) (c : ℤ) (t : ℕ) :
    (setAt i cs j c).getD t 0 = if t < i then (if t = j then c else cs.getD t 0) else 0 := by
  by_cases ht : t < i
  · simp [setAt, List.getD_eq_getElem?_getD, ht]
  · simp [setAt, List.getD_eq_getElem?_getD, ht]

/-- The rounding recursion: `c_t = round ((λ_it - ∑_{t<u<i} c_u λ_ut) / Δ_{t+1})`. -/
theorem coeffs_spec (Δ : List ℤ) (Λ : ZMat) (i : ℕ) :
    (coeffs Δ Λ i).length = i ∧ (∀ t, i ≤ t → (coeffs Δ Λ i).getD t 0 = 0) ∧
      ∀ t < i, (coeffs Δ Λ i).getD t 0 =
        rnd (ent Λ i t - ∑ u ∈ Ioo t i, (coeffs Δ Λ i).getD u 0 * ent Λ u t)
          (Δ.getD (t + 1) 0) := by
  set F : ℕ → List ℤ := fun m ↦ (List.range m).foldl (coeffStep (Δ, Λ, i)) (List.replicate i 0)
    with hF
  have hFs : ∀ m, F (m + 1) = coeffStep (Δ, Λ, i) (F m) m := fun m ↦ by
    simp only [hF, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have key : ∀ m ≤ i, (F m).length = i ∧ (∀ t, (t < i - m ∨ i ≤ t) → (F m).getD t 0 = 0) ∧
      ∀ t, i - m ≤ t → t < i → (F m).getD t 0 =
        rnd (ent Λ i t - ∑ u ∈ Ioo t i, (F m).getD u 0 * ent Λ u t) (Δ.getD (t + 1) 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨by simp [hF], fun t _ ↦ ?_, fun t h1 h2 ↦ by omega⟩
      simp only [hF, List.range_zero, List.foldl_nil, List.getD_eq_getElem?_getD,
        List.getElem?_replicate]
      split_ifs <;> rfl
    | succ m ih =>
      intro hm
      obtain ⟨hlen, hzero, hrec⟩ := ih (by omega)
      set j := i - 1 - m with hj
      have hstep : F (m + 1) = setAt i (F m) j (coeffAt Δ Λ i (F m) j) := by
        rw [hFs]
        rfl
      have hval : ∀ t, (F (m + 1)).getD t 0 =
          if t < i then (if t = j then coeffAt Δ Λ i (F m) j else (F m).getD t 0) else 0 := by
        intro t
        rw [hstep, getD_setAt]
      have hsum : ∀ t, j ≤ t → ∑ u ∈ Ioo t i, (F (m + 1)).getD u 0 * ent Λ u t =
          ∑ u ∈ Ioo t i, (F m).getD u 0 * ent Λ u t := by
        intro t ht
        refine sum_congr rfl fun u hu ↦ ?_
        rw [mem_Ioo] at hu
        rw [hval u]
        simp only [hu.2, show u ≠ j by omega, ↓reduceIte]
      refine ⟨by rw [hstep, length_setAt], fun t ht ↦ ?_, fun t h1 h2 ↦ ?_⟩
      · rw [hval t]
        split_ifs with h3 h4
        · omega
        · exact hzero t (by omega)
        · rfl
      · rw [hval t, hsum t (by omega)]
        simp only [h2, ↓reduceIte]
        split_ifs with h4
        · subst h4
          unfold coeffAt
          congr 2
          rw [sum_map_range]
          refine (sum_subset (fun u hu ↦ by simp at hu ⊢; omega) fun u hu hnot ↦ ?_).symm
          simp only [mem_range] at hu
          simp only [mem_Ioo, not_and, not_lt] at hnot
          rw [hzero u (Or.inl (by omega)), zero_mul]
        · exact hrec t (by omega) h2
  obtain ⟨h1, h2, h3⟩ := key i le_rfl
  exact ⟨h1, fun t ht ↦ h2 t (Or.inr ht), fun t ht ↦ h3 t (by omega) ht⟩

theorem ent_coeffTable (d : ℕ) (Δ : List ℤ) (Λ : ZMat) {i : ℕ} (hi : i < d) (t : ℕ) :
    ent (coeffTable d Δ Λ) i t = (coeffs Δ Λ i).getD t 0 := by
  simp [ent, rowEntry, coeffTable, List.getD_eq_getElem?_getD, hi]

/-! ### Size reduction, swaps, tests -/

/-- The unit upper triangular matrix of a size reduction with coefficient table `C`. -/
def redU (C : ZMat) (j i : ℕ) : ℚ := (if j = i then 1 else 0) - qm C i j

theorem qm_reduce (d : ℕ) (B C : ZMat) {k i : ℕ} (hk : k < d) (hi : i < d) :
    qm (reduce d B C) k i = mulM d (qm B) (redU C) k i := by
  simp only [qm, reduce, ent_tab _ hk hi, sum_map_range, mulM, redU, mul_sub, sum_sub_distrib,
    mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range, hi, ↓reduceIte]
  push_cast
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  ring

theorem ent_swapCols (d : ℕ) (B : ZMat) (k : ℕ) {a b : ℕ} (ha : a < d) (hb : b < d) :
    ent (swapCols d B k) a b = ent B a (swapIdx k b) :=
  ent_tab _ ha hb

theorem violation_none {d : ℕ} {Δ : List ℤ} {Λ : ZMat} (h : violation d Δ Λ = none) {k : ℕ}
    (hk : k + 1 < d) : violates Δ Λ k = false := by
  unfold violation at h
  rw [List.find?_eq_none] at h
  simpa using h k (List.mem_range.2 (by omega))

theorem violation_some {d : ℕ} {Δ : List ℤ} {Λ : ZMat} {k : ℕ} (h : violation d Δ Λ = some k) :
    k + 1 < d ∧ violates Δ Λ k = true := by
  unfold violation at h
  exact ⟨by have := List.mem_range.1 (List.mem_of_find?_eq_some h); omega, List.find?_some h⟩

theorem bounded_tab {d : ℕ} {M : ℤ} {f : ℕ → ℕ → ℤ} (h : ∀ a < d, ∀ b < d, |f a b| ≤ M) :
    bounded M (tabulateTable d d f) = true := by
  unfold bounded
  rw [List.all_eq_true]
  intro row hrow
  rw [List.all_eq_true]
  intro z hz
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hrow
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
  have := abs_le.mp (h a (List.mem_range.1 ha) b (List.mem_range.1 hb))
  simp [this.1, this.2]

theorem le_of_bounded {M : ℤ} {B : ZMat} (h : bounded M B = true) {row : List ℤ} (hrow : row ∈ B)
    {z : ℤ} (hz : z ∈ row) : |z| ≤ M := by
  simp only [bounded, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h row hrow z hz
  exact abs_le.mpr ⟨by linarith, h1⟩

end Turnpike.LLL.Impl
