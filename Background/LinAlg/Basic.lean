module

public import Background.Arith.API
public import CslibFrontier.Tactic.PolyTime
public import CslibFrontier.Computability.Circuit.Rational.Runtime.Determinant
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Exact rational linear algebra: list accessors and their certificates

The algorithms of this folder read their inputs through total accessors: `qget v i` is entry `i`
of a rational list (`0` out of range), `rget A i` is row `i` of a list of rows (`[]` out of
range), `ent A i j` is entry `(i, j)`, and `nget l i` is entry `i` of a list of naturals. They
agree with `Background.vecOf` and `Background.matOf` by definition.

For each accessor there is a polynomial-time composition rule registered with `fun_prop`
(`qget'`, `rget'`, `ent'`, `nget'`), and `detRows'` is the composition rule for cslib-frontier's
certificate of the division-free integer determinant `Cslib.Circuits.Rational.detRows`. The
section on sums rewrites sums over `List.range` and over lists of distinct indices as sums over
`Fin`, with `finExt` extending a vector indexed by `Fin k` by `0`.
-/

@[expose] public section

namespace Background.LinAlg.Impl

open Turing.MultiTapeTM

/-! ### Accessors -/

/-- Entry `i` of a rational list, `0` out of range. -/
def qget (v : QVec) (i : ℕ) : ℚ := v.getD i 0

/-- Row `i` of a list of rows, `[]` out of range. -/
def rget (A : QMat) (i : ℕ) : QVec := A.getD i []

/-- Entry `(i, j)` of a list of rows, `0` out of range. -/
def ent (A : QMat) (i j : ℕ) : ℚ := qget (rget A i) j

/-- Entry `i` of a list of naturals, `0` out of range. -/
def nget (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0

theorem vecOf_apply (n : ℕ) (v : QVec) (i : Fin n) : vecOf n v i = qget v i := rfl

theorem matOf_apply (r c : ℕ) (A : QMat) (i : Fin r) (j : Fin c) :
    matOf r c A i j = ent A i j := rfl

theorem qget_eq_getElem {v : QVec} {i : ℕ} (hi : i < v.length) : qget v i = v[i] := by
  simp [qget, List.getD_eq_getElem?_getD, hi]

theorem qget_of_le {v : QVec} {i : ℕ} (hi : v.length ≤ i) : qget v i = 0 := by
  simp [qget, List.getD_eq_getElem?_getD, hi]

theorem rget_eq_getElem {A : QMat} {i : ℕ} (hi : i < A.length) : rget A i = A[i] := by
  simp [rget, List.getD_eq_getElem?_getD, hi]

theorem nget_eq_getElem {l : List ℕ} {i : ℕ} (hi : i < l.length) : nget l i = l[i] := by
  simp [nget, List.getD_eq_getElem?_getD, hi]

@[simp]
theorem qget_map_range {n i : ℕ} (f : ℕ → ℚ) (hi : i < n) :
    qget ((List.range n).map f) i = f i := by
  rw [qget_eq_getElem (by simpa using hi)]
  simp

@[simp]
theorem rget_map_range {n i : ℕ} (f : ℕ → QVec) (hi : i < n) :
    rget ((List.range n).map f) i = f i := by
  rw [rget_eq_getElem (by simpa using hi)]
  simp

theorem qget_map {l : List ℕ} {i : ℕ} (f : ℕ → ℚ) (hi : i < l.length) :
    qget (l.map f) i = f l[i] := by
  rw [qget_eq_getElem (by simpa using hi)]
  simp

theorem rget_map {l : List ℕ} {i : ℕ} (f : ℕ → QVec) (hi : i < l.length) :
    rget (l.map f) i = f l[i] := by
  rw [rget_eq_getElem (by simpa using hi)]
  simp

theorem qget_map_range_of_le {n i : ℕ} (f : ℕ → ℚ) (hi : n ≤ i) :
    qget ((List.range n).map f) i = 0 :=
  qget_of_le (by simpa using hi)

/-! ### Sums -/

/-- A sum over `List.range n` is a sum over `Fin n`. -/
theorem sum_map_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp

/-- A product over `List.range n` is a product over `Fin n`. -/
theorem prod_map_range {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).prod = ∏ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Fin.prod_univ_castSucc]
    simp

/-- `List.ofFn` as a map over `List.range`. -/
theorem ofFn_eq_map_range {β : Type*} {n : ℕ} (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i) : List.ofFn f = (List.range n).map g := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  exact h _

/-- The extension by `0` of a vector indexed by `Fin k` to all naturals. -/
def finExt {M : Type*} [Zero M] {k : ℕ} (f : Fin k → M) (m : ℕ) : M :=
  if h : m < k then f ⟨m, h⟩ else 0

theorem finExt_of_lt {M : Type*} [Zero M] {k : ℕ} (f : Fin k → M) {m : ℕ} (h : m < k) :
    finExt f m = f ⟨m, h⟩ :=
  dite_eq_left h

/-- A sum over `Fin k` as a sum over `Finset.range k`. -/
theorem sum_fin_eq_sum_range_finExt {M : Type*} [AddCommMonoid M] {k : ℕ} (f : Fin k → M) :
    ∑ m : Fin k, f m = ∑ m ∈ Finset.range k, finExt f m := by
  rw [← Fin.sum_univ_eq_sum_range (finExt f) k]
  exact Finset.sum_congr rfl fun m _ ↦ (finExt_of_lt f m.isLt).symm

/-- A sum over a list of distinct indices is a sum over `Fin` of its length. -/
theorem sum_map_list {M : Type*} [AddCommMonoid M] (l : List ℕ) (f : ℕ → M) :
    (l.map f).sum = ∑ a : Fin l.length, f l[a] := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

/-! ### Certificates of the accessors -/

variable {α : Type} {input : α ↪ List Bool}

theorem qget_polytime : ComputableInPolyTime (fun p : QVec × ℕ ↦ qget p.1 p.2)
    (encPair encQVec encUnary) encQ :=
  ComputableInPolyTime.listGetD (encA := encQ) (encL := encList encQ) (0 : ℚ)

/-- Reading a rational list at a unary index. -/
@[fun_prop]
theorem qget' {v : α → QVec} {i : α → ℕ} (hv : ComputableInPolyTime v input encQVec)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a ↦ qget (v a) (i a)) input encQ :=
  qget_polytime.comp' (g := fun a ↦ (v a, i a)) (hv.prod hi)

theorem rget_polytime : ComputableInPolyTime (fun p : QMat × ℕ ↦ rget p.1 p.2)
    (encPair encQMat encUnary) encQVec :=
  ComputableInPolyTime.listGetD (encA := encQVec) (encL := encList encQVec) ([] : QVec)

/-- Reading a list of rows at a unary index. -/
@[fun_prop]
theorem rget' {A : α → QMat} {i : α → ℕ} (hA : ComputableInPolyTime A input encQMat)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a ↦ rget (A a) (i a)) input encQVec :=
  rget_polytime.comp' (g := fun a ↦ (A a, i a)) (hA.prod hi)

/-- Reading an entry of a list of rows at unary indices. -/
@[fun_prop]
theorem ent' {A : α → QMat} {i j : α → ℕ} (hA : ComputableInPolyTime A input encQMat)
    (hi : ComputableInPolyTime i input encUnary)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a ↦ ent (A a) (i a) (j a)) input encQ := by
  unfold ent
  fun_prop

theorem nget_polytime : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ nget p.1 p.2)
    (encPair (encList encUnary) encUnary) encUnary :=
  ComputableInPolyTime.listGetD (encA := encUnary) (encL := encList encUnary) (0 : ℕ)

/-- Reading a unary list at a unary index. -/
@[fun_prop]
theorem nget' {l : α → List ℕ} {i : α → ℕ}
    (hl : ComputableInPolyTime l input (encList encUnary))
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a ↦ nget (l a) (i a)) input encUnary :=
  nget_polytime.comp' (g := fun a ↦ (l a, i a)) (hl.prod hi)

/-- The division-free integer determinant of a computed list of rows. -/
@[fun_prop]
theorem detRows' {A : α → ZMat} (hA : ComputableInPolyTime A input encZMat) :
    ComputableInPolyTime (fun a ↦ Cslib.Circuits.Rational.detRows (A a)) input
      encIntBin :=
  Cslib.Circuits.Rational.detRows_polytime.comp' (g := A) hA

end Background.LinAlg.Impl
