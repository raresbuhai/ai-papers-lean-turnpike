module

public import Turnpike.Setup.CandList
public import Background.Arith.API
public import Background.Arith.Extra
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
public import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time certificates: instance data

Instances are lists of binary naturals (`encList encNat`). Each certificate
(`ComputableInPolyTime`) comes with a `fun_prop` composition rule.

* `nat_eq'`, `int_eq'`: equality tests of computed binary naturals and integers (the general rule
  cannot infer the encoding of a sum).
* `diam_polytime`: the diameter, as the entry of `D` that bounds all others (`diamL_eq`).
* `numPoints_polytime`: `n = ⌊√(2 |D|)⌋ + 1` in unary, by a downward search over `k ≤ 2 |D|` for the
  first `k` with `k² ≤ 2 |D|` (`sqrtL_eq`); `numPoints_bin_polytime` in binary.
* `candL_polytime`, `candList_polytime`, `card_candSet_polytime`: the candidate sites, by
  `candRaw` (a filter of `D` and erasing duplicates) and `rankSort` (ranks).
* `hSparse_polytime`: the sparse list of `h`.
-/

@[expose] public section

namespace Turnpike.Setup

open Turing.MultiTapeTM Impl

/-! ### Equality tests -/

/-- Equality of computed binary naturals. -/
@[fun_prop]
theorem nat_eq' {α : Type} {input : α ↪ List Bool} {l r : α → ℕ}
    (hl : ComputableInPolyTime l input encNat)
    (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun x ↦ decide (l x = r x)) input encBool :=
  ComputableInPolyTime.decide_eq' hl hr

/-- Equality of computed binary integers. -/
@[fun_prop]
theorem int_eq' {α : Type} {input : α ↪ List Bool} {l r : α → ℤ}
    (hl : ComputableInPolyTime l input encIntBin)
    (hr : ComputableInPolyTime r input encIntBin) :
    ComputableInPolyTime (fun x ↦ decide (l x = r x)) input encBool :=
  ComputableInPolyTime.decide_eq' hl hr

/-! ### The diameter -/

namespace Impl

/-- The diameter, as the entry of `D` that bounds all entries (`0` for `D = []`). -/
def diamL (D : List ℕ) : ℕ := (D.find? fun d ↦ D.all fun e ↦ decide (e ≤ d)).getD 0

/-- `⌊√m⌋`, by searching `k = m, m - 1, …, 0` for the first `k` with `k² ≤ m`. -/
def sqrtL (m : ℕ) : ℕ := ((List.range (m + 1)).reverse.find? fun k ↦ decide (k * k ≤ m)).getD 0

end Impl

theorem diam_mem {D : List ℕ} (hD : D ≠ []) : diam D ∈ D := by
  induction D with
  | nil => exact absurd rfl hD
  | cons e D ih =>
    simp only [diam, List.foldr_cons] at ih ⊢
    rcases max_choice e (D.foldr max 0) with h | h
    · rw [h]; exact List.mem_cons_self ..
    · rw [h]
      by_cases hD' : D = []
      · subst hD'
        simp only [List.foldr_nil, Nat.max_zero, List.mem_singleton] at h ⊢
        omega
      · exact List.mem_cons_of_mem _ (ih hD')

theorem diamL_eq (D : List ℕ) : diamL D = diam D := by
  unfold diamL
  cases hf : D.find? fun d ↦ D.all fun e ↦ decide (e ≤ d) with
  | none =>
    rw [List.find?_eq_none] at hf
    by_cases hD : D = []
    · subst hD; rfl
    · exact absurd (by simpa using fun e he ↦ le_diam he) (hf _ (diam_mem hD))
  | some x =>
    have hx := List.mem_of_find?_eq_some hf
    have hall : ∀ e ∈ D, e ≤ x := by simpa using List.find?_some hf
    exact le_antisymm (le_diam hx) (diam_le hall)

theorem diam_polytime : ComputableInPolyTime diam (encList encNat) encNat := by
  rw [show diam = diamL from funext fun D ↦ (diamL_eq D).symm]
  unfold diamL
  fun_prop

@[fun_prop]
theorem diam_polytime' {α : Type} {input : α ↪ List Bool} {f : α → List ℕ}
    (hf : ComputableInPolyTime f input (encList encNat)) :
    ComputableInPolyTime (fun a ↦ diam (f a)) input encNat :=
  diam_polytime.comp hf

/-! ### The number of points -/

theorem findGreatest_eq_find (P : ℕ → Prop) [DecidablePred P] (bound : ℕ) :
    Nat.findGreatest P bound =
      (((List.range (bound + 1)).reverse).find? fun i ↦ decide (P i)).getD 0 := by
  induction bound with
  | zero => by_cases h : P 0 <;> simp [h]
  | succ bound ih =>
    rw [Nat.findGreatest_succ, List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.find?_cons]
    split_ifs <;> simp_all

theorem sqrtL_eq (m : ℕ) : sqrtL m = Nat.sqrt m := by
  rw [sqrtL, ← findGreatest_eq_find (fun k ↦ k * k ≤ m)]
  refine le_antisymm ?_ (Nat.le_findGreatest (Nat.sqrt_le_self m) (Nat.sqrt_le m))
  exact Nat.le_sqrt.2 (Nat.findGreatest_spec (P := fun k ↦ k * k ≤ m) (Nat.zero_le m)
    (by simp))

theorem numPoints_eq (D : List ℕ) : numPoints D = sqrtL (2 * D.length) + 1 := by
  rw [numPoints, sqrtL_eq]

theorem numPoints_polytime : ComputableInPolyTime numPoints (encList encNat) encUnary := by
  rw [show numPoints = fun D ↦ sqrtL (2 * D.length) + 1 from funext numPoints_eq]
  unfold sqrtL
  fun_prop

theorem numPoints_bin_polytime : ComputableInPolyTime numPoints (encList encNat) encNat :=
  ComputableInPolyTime.unary_to_binary.comp numPoints_polytime

@[fun_prop]
theorem numPoints_polytime' {α : Type} {input : α ↪ List Bool} {f : α → List ℕ}
    (hf : ComputableInPolyTime f input (encList encNat)) :
    ComputableInPolyTime (fun a ↦ numPoints (f a)) input encUnary :=
  numPoints_polytime.comp hf

@[fun_prop]
theorem numPoints_bin_polytime' {α : Type} {input : α ↪ List Bool} {f : α → List ℕ}
    (hf : ComputableInPolyTime f input (encList encNat)) :
    ComputableInPolyTime (fun a ↦ numPoints (f a)) input encNat :=
  numPoints_bin_polytime.comp hf

/-! ### The candidate sites -/

theorem candRaw_polytime : ComputableInPolyTime candRaw (encList encNat) (encList encNat) := by
  unfold candRaw
  refine ComputableInPolyTime.eraseDupsByWithInput (encA := encNat) ?_ ?_
  · refine ?_
    have hd := diam_polytime
    fun_prop
  · exact (by fun_prop)

theorem rankSort_polytime : ComputableInPolyTime rankSort (encList encNat) (encList encNat) := by
  unfold rankSort rank
  fun_prop

theorem candL_polytime : ComputableInPolyTime candL (encList encNat) (encList encNat) :=
  rankSort_polytime.comp candRaw_polytime

@[fun_prop]
theorem candL_polytime' {α : Type} {input : α ↪ List Bool} {f : α → List ℕ}
    (hf : ComputableInPolyTime f input (encList encNat)) :
    ComputableInPolyTime (fun a ↦ candL (f a)) input (encList encNat) :=
  candL_polytime.comp hf

/-- The candidate sites in increasing order. -/
theorem candList_polytime :
    ComputableInPolyTime candList (encList encNat) (encList encNat) := by
  rw [show candList = candL from funext fun D ↦ (candL_eq D).symm]
  exact candL_polytime

/-- The number of candidate sites. -/
theorem card_candSet_polytime :
    ComputableInPolyTime (fun D ↦ (candSet D).card) (encList encNat) encUnary := by
  rw [show (fun D ↦ (candSet D).card) = fun D ↦ (candL D).length from
    funext fun D ↦ by rw [candL_eq, length_candList]]
  fun_prop

/-! ### The sparse list of `h` -/

theorem hSparse_polytime :
    ComputableInPolyTime hSparse (encList encNat) (encList (encPair encNat encIntBin)) := by
  unfold hSparse
  have h := ComputableInPolyTime.intBin_natCast.comp numPoints_bin_polytime
  fun_prop

@[fun_prop]
theorem hSparse_polytime' {α : Type} {input : α ↪ List Bool} {f : α → List ℕ}
    (hf : ComputableInPolyTime f input (encList encNat)) :
    ComputableInPolyTime (fun a ↦ hSparse (f a)) input
      (encList (encPair encNat encIntBin)) :=
  hSparse_polytime.comp hf

end Turnpike.Setup
