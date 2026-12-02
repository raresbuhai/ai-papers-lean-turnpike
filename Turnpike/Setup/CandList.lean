module

public import Turnpike.Setup.SliceSys
public import CslibFrontier.Foundations.Data.List.EraseDupsBy
public import Mathlib.Order.Interval.Finset.Fin

/-!
# The candidate sites as a computed list

`candL D` computes `candList D`, the candidate sites in increasing order, with list operations
only: `candRaw D` lists `0`, `L` and the distances `0 < d < L` with `L - d ∈ D`, without
repetitions, and `rankSort` sorts a list without repetitions by placing at position `k` the entry
with exactly `k` smaller entries (`rankSort_eq`). The rank of an element `x` of a finite set `T`
is its position in `T` in increasing order (`card_filter_lt`).
-/

@[expose] public section

namespace Turnpike.Setup

open Finset

namespace Impl

/-- The candidate sites, unsorted and without repetitions. -/
def candRaw (D : List ℕ) : List ℕ :=
  (0 :: diam D :: D.filter fun d ↦
    !decide (d = 0) && decide (d < diam D) && D.any fun e ↦ decide (e = diam D - d)).eraseDupsBy
    fun a b ↦ decide (a = b)

/-- The number of entries of `l` below `x`. -/
def rank (l : List ℕ) (x : ℕ) : ℕ := l.countP fun y ↦ decide (y < x)

/-- The entries of a list in increasing order, for a list without repetitions: the entry at
position `k` is the one with `k` smaller entries. -/
def rankSort (l : List ℕ) : List ℕ :=
  (List.range l.length).map fun k ↦ (l.find? fun x ↦ decide (rank l x = k)).getD 0

/-- The candidate sites in increasing order. -/
def candL (D : List ℕ) : List ℕ := rankSort (candRaw D)

end Impl

open Impl

theorem mem_candRaw {D : List ℕ} {x : ℕ} : x ∈ candRaw D ↔ x ∈ candSet D := by
  rw [candRaw, List.mem_eraseDupsBy_eq, candSet]
  simp only [List.mem_cons, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, List.any_eq_true, exists_eq_right, mem_union,
    mem_insert, mem_singleton, mem_filter, mem_range]
  constructor
  · rintro (h | h | ⟨h1, ⟨h2, h3⟩, h4⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨h3, Nat.pos_of_ne_zero h2, h1, h4⟩
  · rintro ((h | h) | ⟨h1, h2, h3, h4⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h3, ⟨h2.ne', h1⟩, h4⟩)

theorem nodup_candRaw (D : List ℕ) : (candRaw D).Nodup := List.nodup_eraseDupsBy_eq _

theorem toFinset_candRaw (D : List ℕ) : (candRaw D).toFinset = candSet D := by
  ext x
  rw [List.mem_toFinset, mem_candRaw]

/-- The rank of an element of a finite set is its position in increasing order. -/
theorem card_filter_lt (T : Finset ℕ) {x : ℕ} (hx : x ∈ T) :
    (T.filter (· < x)).card = ((T.orderIsoOfFin rfl).symm ⟨x, hx⟩ : ℕ) := by
  set φ := T.orderIsoOfFin rfl
  rw [← Fin.card_Iio]
  refine card_nbij' (fun y ↦ if h : y ∈ T then φ.symm ⟨y, h⟩ else φ.symm ⟨x, hx⟩)
    (fun i ↦ (φ i : ℕ))
    (fun y hy ↦ ?_) (fun i hi ↦ ?_) (fun y hy ↦ ?_) (fun i _ ↦ ?_)
  · obtain ⟨hyT, hyx⟩ := mem_filter.1 hy
    simp only [mem_coe, mem_Iio, dite_eq_left hyT] at hyx ⊢
    exact φ.symm.lt_iff_lt.2 (Subtype.mk_lt_mk.2 hyx)
  · rw [mem_coe, mem_Iio] at hi
    refine mem_filter.2 ⟨(φ i).property, ?_⟩
    have := φ.lt_iff_lt.2 hi
    rwa [OrderIso.apply_symm_apply, ← Subtype.coe_lt_coe] at this
  · obtain ⟨hyT, -⟩ := mem_filter.1 hy
    simp [hyT]
  · simp

theorem rank_eq_card {l : List ℕ} (hl : l.Nodup) (x : ℕ) :
    rank l x = (l.toFinset.filter (· < x)).card := by
  rw [rank, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hl.filter _)]
  congr 1
  ext y
  simp

/-- Sorting a list without repetitions by ranks. -/
theorem rankSort_eq {l : List ℕ} (hl : l.Nodup) : rankSort l = l.toFinset.sort (· ≤ ·) := by
  set T := l.toFinset
  have hN : l.length = T.card := (List.toFinset_card_of_nodup hl).symm
  have hrank : ∀ x (hx : x ∈ T), rank l x = ((T.orderIsoOfFin rfl).symm ⟨x, hx⟩ : ℕ) :=
    fun x hx ↦ (rank_eq_card hl x).trans (card_filter_lt T hx)
  refine List.ext_getElem (by simp [rankSort, hN]) fun k hk hk' ↦ ?_
  rw [length_sort] at hk'
  have hy : (T.orderEmbOfFin rfl ⟨k, hk'⟩) ∈ T := orderEmbOfFin_mem _ _ _
  rw [show (T.sort (· ≤ ·))[k] = T.orderEmbOfFin rfl ⟨k, hk'⟩ from rfl]
  simp only [rankSort, List.getElem_map, List.getElem_range]
  have hyk : rank l (T.orderEmbOfFin rfl ⟨k, hk'⟩) = k := by
    rw [hrank _ hy]
    have : (⟨T.orderEmbOfFin rfl ⟨k, hk'⟩, hy⟩ : T) = T.orderIsoOfFin rfl ⟨k, hk'⟩ :=
      Subtype.ext (coe_orderIsoOfFin_apply _ _ _).symm
    rw [this, OrderIso.symm_apply_apply]
  cases hf : l.find? (fun x ↦ decide (rank l x = k)) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (decide_eq_true hyk) (hf _ (List.mem_toFinset.1 hy))
  | some z =>
    have hz : z ∈ T := List.mem_toFinset.2 (List.mem_of_find?_eq_some hf)
    have hzk : rank l z = k := by simpa using List.find?_some hf
    rw [Option.getD_some]
    have h1 := hrank z hz
    have h2 := hrank _ hy
    rw [hzk] at h1
    rw [hyk] at h2
    have := (T.orderIsoOfFin rfl).symm.injective (Fin.ext (h1.symm.trans h2))
    exact congrArg Subtype.val this

/-- `candL D` computes the candidate sites in increasing order. -/
theorem candL_eq (D : List ℕ) : candL D = candList D := by
  rw [candL, rankSort_eq (nodup_candRaw D), toFinset_candRaw, candList]

end Turnpike.Setup
