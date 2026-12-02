module

public import Turnpike.Defs
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Distances of a multiset of points

The distance multiset of a finite multiset of reals (`distances`) lists `|x - y|` for every
unordered pair of distinct occurrences.

* `card_distances`: a multiset of `N` points has `N (N - 1) / 2 = N.choose 2` distances: the
  `N (N + 1) / 2` unordered pairs of occurrences (`Multiset.card_sym2`) include the `N` pairs of
  an occurrence with itself, which give the removed zeros.
* `card_of_isRealization`: hence a realization of `D` has `numPoints D` points, since
  `⌊√(N (N - 1))⌋ = N - 1`.
* `distances_coe`: for points given by a list `l` of naturals, the distances are the natural
  numbers `natDists l`, the distances `|l[i] - l[j]|` over pairs of positions `i < j`.
-/

@[expose] public section

namespace Turnpike.SetupM

open Multiset

/-- `|x - y|` on unordered pairs. -/
noncomputable def absDist : Sym2 ℝ → ℝ :=
  Sym2.lift ⟨fun x y ↦ |x - y|, fun x y ↦ abs_sub_comm x y⟩

/-- The distance between two naturals. -/
def natDist (a b : ℕ) : ℕ := a - b + (b - a)

/-- The distances `|l[i] - l[j]|` of the entries of a list of naturals, over pairs of positions
`i < j`. -/
def natDists : List ℕ → List ℕ
  | [] => []
  | a :: l => l.map (natDist a) ++ natDists l

theorem natDists_nil : natDists [] = [] := rfl

theorem natDists_cons (a : ℕ) (l : List ℕ) :
    natDists (a :: l) = l.map (natDist a) ++ natDists l := rfl

theorem distances_eq (X : Multiset ℝ) :
    distances X = X.sym2.map absDist - replicate (card X) 0 := rfl

theorem absDist_mk (x y : ℝ) : absDist s(x, y) = |x - y| := rfl

theorem natDist_comm (a b : ℕ) : natDist a b = natDist b a := by
  unfold natDist; omega

theorem cast_natDist (a b : ℕ) : ((natDist a b : ℕ) : ℝ) = |(a : ℝ) - b| := by
  unfold natDist
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h))]
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h))]

/-! ### The number of distances -/

/-- The pairs of an occurrence with itself give `card X` zeros. -/
theorem replicate_le_sym2_map (X : Multiset ℝ) : replicate (card X) 0 ≤ X.sym2.map absDist := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons a X ih =>
    rw [sym2_cons, Multiset.map_add, Multiset.map_cons, Multiset.map_cons, Multiset.cons_add,
      Multiset.card_cons, replicate_succ, absDist_mk, sub_self, abs_zero]
    exact Multiset.cons_le_cons _ (ih.trans (Multiset.le_add_left _ _))

/-- A multiset of `N` points has `N.choose 2` distances. -/
theorem card_distances (X : Multiset ℝ) : card (distances X) = (card X).choose 2 := by
  rw [distances_eq, card_sub (replicate_le_sym2_map X), card_map, card_sym2, card_replicate,
    Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_sub_cancel_left]

/-- `numPoints` counts the points of a nonempty multiset from its number of distances. -/
theorem numPoints_eq_of_length {D : List ℕ} {N : ℕ} (hN : 0 < N) (hD : D.length = N.choose 2) :
    numPoints D = N := by
  have h2 : 2 * D.length = (N - 1) * (N - 1) + (N - 1) := by
    rw [hD, Nat.choose_two_right]
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have : 2 ∣ (k + 1) * k := (Nat.even_mul_succ_self k).two_dvd.mul_left 1 |>.trans
      (by rw [one_mul, mul_comm])
    rw [Nat.mul_div_cancel' this]
    ring
  rw [numPoints, h2, Nat.sqrt_add_eq _ (Nat.le_add_left _ _)]
  omega

/-- A realization has `numPoints D` points. -/
theorem card_of_isRealization {D : List ℕ} {X : Multiset ℝ} (hX : IsRealization D X) :
    card X = numPoints D := by
  refine (numPoints_eq_of_length (card_pos.2 hX.1) ?_).symm
  have h := congrArg card hX.2
  rw [card_distances, coe_card, List.length_map] at h
  exact h.symm

/-! ### Points given by a list of naturals -/

theorem sym2_map_coe (l : List ℕ) :
    (((l.map ((↑) : ℕ → ℝ) : List ℝ) : Multiset ℝ)).sym2.map absDist =
      replicate l.length 0 + (((natDists l).map ((↑) : ℕ → ℝ) : List ℝ) : Multiset ℝ) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, ← cons_coe, sym2_cons, Multiset.map_add, ih, Multiset.map_cons,
      Multiset.map_cons, Multiset.map_map, Multiset.map_coe, List.map_map, absDist_mk, sub_self,
      abs_zero, natDists_cons, List.map_append, ← coe_add, List.length_cons, replicate_succ,
      List.map_map]
    have : (absDist ∘ fun b ↦ s((a : ℝ), b)) ∘ ((↑) : ℕ → ℝ) = ((↑) : ℕ → ℝ) ∘ natDist a := by
      funext b
      simp [absDist_mk, cast_natDist]
    rw [this, Multiset.cons_add, Multiset.cons_add, add_left_comm]

/-- The distances of the points of a list of naturals. -/
theorem distances_coe (l : List ℕ) :
    distances ((l.map ((↑) : ℕ → ℝ) : List ℝ) : Multiset ℝ) =
      (((natDists l).map ((↑) : ℕ → ℝ) : List ℝ) : Multiset ℝ) := by
  rw [distances_eq, sym2_map_coe, coe_card, List.length_map, add_tsub_cancel_left]

theorem natDist_mem_natDists {l : List ℕ} {a b : ℕ} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    natDist a b ∈ natDists l := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    rw [natDists_cons, List.mem_append, List.mem_map]
    rcases List.mem_cons.1 ha with rfl | ha'
    · exact Or.inl ⟨b, (List.mem_cons.1 hb).resolve_left (Ne.symm hab), rfl⟩
    rcases List.mem_cons.1 hb with rfl | hb'
    · exact Or.inl ⟨a, ha', natDist_comm _ _⟩
    exact Or.inr (ih ha' hb')

theorem exists_of_mem_natDists {l : List ℕ} {d : ℕ} (hd : d ∈ natDists l) :
    ∃ a ∈ l, ∃ b ∈ l, d = natDist a b := by
  induction l with
  | nil => simp [natDists_nil] at hd
  | cons c l ih =>
    rw [natDists_cons, List.mem_append, List.mem_map] at hd
    rcases hd with ⟨b, hb, rfl⟩ | hd
    · exact ⟨c, List.mem_cons_self .., b, List.mem_cons_of_mem _ hb, rfl⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := ih hd
      exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, rfl⟩

end Turnpike.SetupM
