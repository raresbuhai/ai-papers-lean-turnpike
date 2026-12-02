module

public import Background.Encoding
public import CslibFrontier.Computability.Complexity.Classes.P
public import Mathlib.Data.Multiset.Sym
public import Mathlib.Basic.Real.Basic

/-!
# The exact turnpike problem: definitions

The definitions that the main results are stated in, for the proof (`Turnpike/Solution.lean`).
`Turnpike/Challenge.lean` restates them, so that it is self-contained, and `lake comparator` checks
that its copies are identical to these. Do not change their code without changing the copies. All
names are in the namespace `Turnpike`.

The points of a realization may coincide: a realization is a finite *multiset* of points on the
line.

* **Distances.** The distance multiset of a finite multiset `X` of reals (`distances`) contains
  `|x - y|` once for each unordered pair of distinct occurrences `x, y` in `X`. A multiset of `n`
  points has `n (n - 1) / 2` distances, counted with multiplicity; coincident points contribute
  distance `0`.
* **Instances and realizations.** An instance is a list `D` of natural numbers, with repetitions
  listed individually (zeros included). A *realization* of `D` (`IsRealization`) is a nonempty
  finite multiset `X` of reals whose distance multiset is `D`, so the order of `D` does not matter.
  `D` is `Realizable` if it has a realization. A realization is *normalized* (`IsNormalized`) if
  its least point is `0`. Every realization has exactly one normalized translate. The points of a
  normalized realization are natural numbers, since each is its distance to a point at `0`.
* **Outputs.** A nondecreasing list `l` of natural numbers stands for the multiset `sites l` of its
  entries, as real numbers, with multiplicity. `Enumerates D out` says that the list `out` of such
  lists has no repetitions, and that the multisets it stands for are exactly the normalized
  realizations of `D`. So `out` lists each normalized realization of `D` once, and it is empty if
  `D` has none.
* **Encodings.** An instance is encoded as a list of numbers in binary (`encInstance`), so its
  length is linear in the number of distances plus their total number of bits. An output is a list
  of lists of numbers in binary (`encOutput`). Both use `Background/Encoding.lean`.
* **Polynomial time** is cslib-frontier's `Turing.MultiTapeTM.ComputableInPolyTime`: a
  deterministic multitape Turing machine (CSLib's `MultiTapeTM`) with a binary alphabet and
  finitely many states computes the function, within time and space bounded by a polynomial in
  the length of the encoded input. cslib-frontier's class `Cslib.Complexity.P` consists of the
  problems decided by a Boolean function that is computable in polynomial time in this sense.
-/

@[expose] public section

namespace Turnpike

open Encoding

/-! ### Distances and realizations -/

/-- The **distance multiset** of a finite multiset `X` of reals: `|x - y|` for every unordered pair
of distinct occurrences `x, y` in `X`, with multiplicity. The multiset `X.sym2` lists the unordered
pairs of occurrences of `X`, each occurrence also paired once with itself; those `card X` self-pairs
are at distance `0` and are removed. -/
noncomputable def distances (X : Multiset ℝ) : Multiset ℝ :=
  X.sym2.map (Sym2.lift ⟨fun x y ↦ |x - y|, fun x y ↦ abs_sub_comm x y⟩) -
    Multiset.replicate (Multiset.card X) 0

/-- `X` is a **realization** of the list of distances `D`: a nonempty finite multiset of reals
whose distance multiset is `D`, with multiplicities. -/
def IsRealization (D : List ℕ) (X : Multiset ℝ) : Prop :=
  X ≠ 0 ∧ distances X = ((D.map fun d : ℕ ↦ (d : ℝ)) : Multiset ℝ)

/-- `X` is **normalized**: its least element is `0`. -/
def IsNormalized (X : Multiset ℝ) : Prop :=
  0 ∈ X ∧ ∀ x ∈ X, 0 ≤ x

/-- The **realizable** lists of distances: those that are the distance multiset of some finite
multiset of reals. -/
def Realizable : Set (List ℕ) :=
  {D | ∃ X : Multiset ℝ, IsRealization D X}

/-! ### Outputs -/

/-- The multiset of reals that a list of natural numbers stands for: its entries, with
multiplicity. -/
def sites (l : List ℕ) : Multiset ℝ :=
  ((l.map fun s : ℕ ↦ (s : ℝ)) : Multiset ℝ)

/-- The list `out` **enumerates** the normalized realizations of `D`. Each entry of `out` is a
nondecreasing list of natural numbers, no entry is repeated, and a finite multiset of reals is a
normalized realization of `D` if and only if it is the multiset of entries of some list in
`out`. -/
def Enumerates (D : List ℕ) (out : List (List ℕ)) : Prop :=
  (∀ l ∈ out, l.Pairwise (· ≤ ·)) ∧ out.Nodup ∧
    ∀ X : Multiset ℝ, IsRealization D X ∧ IsNormalized X ↔ ∃ l ∈ out, X = sites l

/-! ### Encodings -/

/-- An instance: a list of natural numbers, each in binary. -/
def encInstance : List ℕ ↪ List Bool := encList encNat

/-- An output: a list of lists of natural numbers, each in binary. -/
def encOutput : List (List ℕ) ↪ List Bool := encList (encList encNat)

end Turnpike
