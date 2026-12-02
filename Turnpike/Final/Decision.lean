module

public import Turnpike.Final.Correct
public import Turnpike.Final.PolyTime

/-!
# The decision problem is in `P`

A list of distances is realizable exactly when it has a normalized realization (translate a
realization so that its least point is `0`, `exists_normalized_of_isRealization`), that is,
exactly when the algorithm's output is nonempty. So the problem is decided by
`turnpikeAlg D ≠ []`.
-/

public section

namespace Turnpike.Final

open Turing.MultiTapeTM

/-- Translating a multiset of points does not change its distances. -/
theorem distances_map_sub (X : Multiset ℝ) (c : ℝ) :
    distances (X.map fun x ↦ x - c) = distances X := by
  unfold distances
  rw [Multiset.sym2_map, Multiset.map_map, Multiset.card_map]
  congr 1
  refine Multiset.map_congr rfl fun z _ ↦ ?_
  induction z using Sym2.ind with
  | h x y => simp

/-- Every realization has a normalized translate. -/
theorem exists_normalized_of_isRealization {D : List ℕ} {X : Multiset ℝ}
    (hX : IsRealization D X) : ∃ Y, IsRealization D Y ∧ IsNormalized Y := by
  have hne : X.toFinset.Nonempty := Multiset.toFinset_nonempty.2 hX.1
  refine ⟨X.map fun x ↦ x - X.toFinset.min' hne,
    ⟨by simpa using hX.1, by rw [distances_map_sub]; exact hX.2⟩, ?_, ?_⟩
  · exact Multiset.mem_map.2
      ⟨_, Multiset.mem_toFinset.1 (X.toFinset.min'_mem hne), sub_self _⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    simpa using X.toFinset.min'_le y (Multiset.mem_toFinset.2 hy)

/-- `D` is realizable exactly when the algorithm outputs something. -/
theorem mem_realizable_iff (D : List ℕ) : D ∈ Realizable ↔ turnpikeAlg D ≠ [] := by
  constructor
  · rintro ⟨X, hX⟩
    obtain ⟨Y, hY, hYN⟩ := exists_normalized_of_isRealization hX
    obtain ⟨l, hl, -⟩ := exists_mem_turnpikeAlg hY hYN
    exact List.ne_nil_of_mem hl
  · intro h
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨-, Y, hY, -, -⟩ := (checkSitesM_iff D l).1 (checkSitesM_of_mem_turnpikeAlg hl)
    exact ⟨Y, hY⟩

/-- Testing whether the output of a polynomial-time function is empty is polynomial time. -/
theorem not_decide_eq_nil_polytime {f : List ℕ → List (List ℕ)}
    (hf : ComputableInPolyTime f (encList encNat) (encList (encList encNat))) :
    ComputableInPolyTime (fun D ↦ !decide (f D = [])) (encList encNat) encBool := by
  have h := ComputableInPolyTime.decide_eq' hf
    (ComputableInPolyTime.const (encIn := encList encNat)
      (encOut := encList (encList encNat)) ([] : List (List ℕ)))
  have h' := ComputableInPolyTime.bool_not.comp (h)
  exact h'

/-- **The turnpike decision problem is in `P`.** -/
theorem realizable_mem_P : Realizable ∈ Cslib.Complexity.P encInstance := by
  -- The certificate is proved for an arbitrary `f` and then instantiated: checking it directly
  -- against `turnpikeAlg` would make Lean evaluate the algorithm while comparing the decidability
  -- instances of list equality.
  refine ⟨_, not_decide_eq_nil_polytime turnpikeAlg_polytime, fun D ↦ ?_⟩
  rw [mem_realizable_iff]
  by_cases hD : turnpikeAlg D = [] <;> simp [hD]

end Turnpike.Final
