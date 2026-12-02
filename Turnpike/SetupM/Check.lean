module

public import Turnpike.SetupM.Distances
public import Mathlib.Data.List.GetD

/-!
# The final check of a candidate multiset

`checkSitesM D l` tests that `l` is nondecreasing (`nondecreasing`, comparing all pairs of
positions), that it starts with `0`, and that the differences `l[j] - l[i]`, `i < j` (`diffs`),
are `D` up to order (`sameCounts`, comparing the numbers of occurrences of every entry). For a
nondecreasing list, `diffs l` is the list `natDists l` of distances of pairs of positions
(`diffs_eq_natDists`), whose multiset is the distance multiset of the points of `l`
(`distances_coe`). So the check accepts exactly the lists of the points of the normalized
realizations of `D`, in nondecreasing order and with multiplicity (`checkSitesM_eq_true_iff`).
-/

@[expose] public section

namespace Turnpike.SetupM

namespace Impl

/-- Whether `l` is nondecreasing, by comparing all pairs of positions. -/
def nondecreasing (l : List ℕ) : Bool :=
  (List.range l.length).all fun i ↦ (List.range l.length).all fun j ↦
    !decide (i < j) || decide (l.getD i 0 ≤ l.getD j 0)

/-- The differences `l[j] - l[i]`, `i < j`. -/
def diffs (l : List ℕ) : List ℕ :=
  (List.range l.length).flatMap fun i ↦ (l.drop (i + 1)).map fun y ↦ y - l.getD i 0

/-- Whether two lists are equal up to order, by comparing the numbers of occurrences. -/
def sameCounts (l l' : List ℕ) : Bool := (l ++ l').all fun x ↦ decide (l.count x = l'.count x)

/-- Whether `l` lists, in nondecreasing order, the points of a normalized realization of `D`. -/
def checkSitesM (D l : List ℕ) : Bool :=
  nondecreasing l && decide (l.headD 1 = 0) && sameCounts D (diffs l)

end Impl

open Impl

theorem nondecreasing_iff (l : List ℕ) : nondecreasing l = true ↔ l.Pairwise (· ≤ ·) := by
  rw [List.pairwise_iff_getElem, nondecreasing]
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, decide_eq_true_eq]
  constructor
  · intro h i j hi hj hij
    rcases h i hi j hj with h | h
    · omega
    · rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
  · intro h i hi j hj
    by_cases hij : i < j
    · right
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      exact h i j hi hj hij
    · left
      omega

theorem diffs_cons (x : ℕ) (xs : List ℕ) :
    diffs (x :: xs) = xs.map (· - x) ++ diffs xs := by
  rw [diffs, List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
    diffs]
  rfl

/-- For a nondecreasing list the differences are the distances of pairs of positions. -/
theorem diffs_eq_natDists {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) : diffs l = natDists l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.pairwise_cons] at hl
    rw [diffs_cons, natDists_cons, ih hl.2]
    congr 1
    refine List.map_congr_left fun y hy ↦ ?_
    have := hl.1 y hy
    unfold natDist
    omega

theorem sameCounts_iff (l l' : List ℕ) : sameCounts l l' = true ↔ l.Perm l' := by
  rw [List.perm_iff_count, sameCounts, List.all_eq_true]
  simp only [decide_eq_true_eq]
  refine ⟨fun h a ↦ ?_, fun h a _ ↦ h a⟩
  by_cases ha : a ∈ l ++ l'
  · exact h a ha
  · rw [List.mem_append, not_or] at ha
    rw [List.count_eq_zero_of_not_mem ha.1, List.count_eq_zero_of_not_mem ha.2]

theorem headD_eq_zero_iff {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) : l.headD 1 = 0 ↔ 0 ∈ l := by
  cases l with
  | nil => simp
  | cons x xs =>
    rw [List.headD_cons, List.mem_cons]
    refine ⟨Or.inl ∘ Eq.symm, ?_⟩
    rintro (h | h)
    · exact h.symm
    · exact Nat.le_zero.1 ((List.pairwise_cons.1 hl).1 0 h)

/-- `checkSitesM D l` accepts exactly the lists of the points of the normalized realizations of
`D`, in nondecreasing order. -/
theorem checkSitesM_eq_true_iff (D l : List ℕ) :
    checkSitesM D l = true ↔
      l.Pairwise (· ≤ ·) ∧ ∃ X : Multiset ℝ, IsRealization D X ∧ IsNormalized X ∧ X = sites l := by
  rw [checkSitesM, Bool.and_eq_true, Bool.and_eq_true, nondecreasing_iff, sameCounts_iff,
    decide_eq_true_eq]
  have hdist : ∀ hl : l.Pairwise (· ≤ ·), distances (sites l) =
      (((diffs l).map ((↑) : ℕ → ℝ) : List ℝ) : Multiset ℝ) := fun hl ↦ by
    rw [sites, distances_coe, diffs_eq_natDists hl]
  constructor
  · rintro ⟨⟨hl, h0⟩, hperm⟩
    have h0l : 0 ∈ l := (headD_eq_zero_iff hl).1 h0
    refine ⟨hl, sites l, ⟨?_, ?_⟩, ⟨?_, ?_⟩, rfl⟩
    · intro h
      rw [sites, Multiset.coe_eq_zero, List.map_eq_nil_iff] at h
      simp [h] at h0l
    · rw [hdist hl, Multiset.coe_eq_coe]
      exact (hperm.map _).symm
    · rw [sites, Multiset.mem_coe, List.mem_map]
      exact ⟨0, h0l, Nat.cast_zero⟩
    · intro x hx
      rw [sites, Multiset.mem_coe, List.mem_map] at hx
      obtain ⟨k, -, rfl⟩ := hx
      exact Nat.cast_nonneg k
  · rintro ⟨hl, X, hX, hN, rfl⟩
    refine ⟨⟨hl, (headD_eq_zero_iff hl).2 ?_⟩, ?_⟩
    · have h := hN.1
      rw [sites, Multiset.mem_coe, List.mem_map] at h
      obtain ⟨k, hk, hk0⟩ := h
      rwa [Nat.cast_eq_zero.1 hk0] at hk
    · have h := hX.2
      rw [hdist hl, ← Multiset.map_coe, ← Multiset.map_coe] at h
      exact (Multiset.coe_eq_coe.1 (Multiset.map_injective Nat.cast_injective h)).symm

end Turnpike.SetupM
