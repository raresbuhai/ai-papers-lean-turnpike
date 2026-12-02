module

public import Cslib.Init
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Mathlib.Tactic.FunProp
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.List.Basic
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Multiset.Sym
public import Mathlib.Basic.Real.Basic

/-!
# The exact turnpike problem in polynomial time: statements

The exact turnpike problem is solved in deterministic polynomial time, also when points may
coincide. One algorithm lists all normalized realizations of a list of distances, as multisets of
points (`Turnpike.enumeration`). As a consequence, deciding whether a realization exists is in `P`
(`Turnpike.realizable_mem_P`). Both are stated here with `sorry` and proved in
`Turnpike/Solution.lean`, and `lake comparator` checks that the proofs prove exactly these
statements (see `comparator.json`).

This file is self-contained: it imports only Mathlib and CSLib, and it states every other
definition that the theorems use. These definitions are copies, with the same names and the same
code, of those the proof uses: `Turnpike/Model.lean`, `Background/Encoding.lean`, and
cslib-frontier's polynomial time and class `P`. `lake comparator` requires each copy to be
identical to the declaration of the proof, so this file, Mathlib and CSLib are all a reader has to
check.

## The problem

The input is the multiset of the `n (n - 1) / 2` pairwise distances of an unknown set of `n` points
on a line, and the task is to recover the points. This is the turnpike problem [SSL90], also called
the *partial digest problem* in computational biology; it goes back to the homometric structures of
X-ray crystallography [Pat39]. Here the points may coincide (a coincidence contributes a distance
`0`), so a solution is a multiset of points. Every translate of a solution, and its mirror image, is
again a solution, and solutions that are not related in this way can also have the same distances
[RS82]. The known exact algorithms are backtracking [SSL90], which takes exponential time in the
worst case [Zha94], and factoring a polynomial whose exponents are the distances [RS82], which runs
in time polynomial in the largest distance rather than in its bit length [LW88, LSS03]. Whether the
problem can be solved in time polynomial in the length of its input has been open: Lemke and
Werman did not know whether it can be solved in polynomial time for general positions [LW88,
p. 11], Zhang noted that no polynomial algorithm was known [Zha94], Lemke, Skiena and Smith asked
for a strongly polynomial algorithm [LSS02, §§4–5], and the problem is described as open, or as
neither known to be NP-hard nor known to be in `P`, in [CEP03, CE04, JH13] and, most recently, in
[EMK26, §1]. (A polynomial-time algorithm for the related chords' problem [DGN02] is sometimes
cited as one for the partial digest problem; its authors pointed out that it relies on a
different encoding of the data [DGN05].)

## The formulation

* **Instances** are arbitrary lists `D` of natural numbers: the distances, in binary
  (`encInstance`), in any order, with repetitions listed individually; a `0` records a pair of
  coincident points. Many lists have no realization, for example those whose length is not of the
  form `n (n - 1) / 2`; on them the algorithm must output the empty list, and the decider must
  answer no, within the same time bound.
* **Realizations** (`IsRealization`) are nonempty finite multisets `X` of reals whose distance
  multiset (`distances`: `|x - y|` for every unordered pair of distinct occurrences in `X`) is `D`.
  Points are not required to be integers. `D` is `Realizable` if it has a realization. The
  realizations without coincident points, the sets, are exactly those of the lists without `0`, so
  the classical problem for sets is the special case of lists without `0`.
* **Normalized** realizations (`IsNormalized`) have least point `0`. Every realization has exactly
  one normalized translate, and its points are natural numbers, since each is its distance to `0`.
  The empty list has the single normalized realization `{0}`, and `[d]` has `{0, d}`.
* **Outputs**: `Enumerates D out` says that `out` is a list, without repetitions, of nondecreasing
  lists of natural numbers, and that the multisets of their entries (`sites`) are exactly the
  normalized realizations of `D`. This includes both a realization and its mirror image when they
  differ, and realizations that are not related by translation or reflection. Outputs are encoded
  as lists of lists of numbers in binary (`encOutput`). The output is written within the time
  bound, so the number of normalized realizations is polynomial in the input length; this is part
  of what is proved.
* **Polynomial time** (`Turing.MultiTapeTM.ComputableInPolyTime`): a single deterministic
  multitape Turing machine (CSLib's `Turing.MultiTapeTM`) with a binary alphabet and finitely many
  states computes the function, within time and space bounded by a polynomial in the length of the
  encoded input. The encoded input has length linear in the number of distances plus their total
  number of bits, so the time is polynomial in `n` and in the logarithm of the largest distance.
  `Cslib.Complexity.P` consists of the problems decided by a Boolean function that is computable
  in polynomial time in this sense.

References:
* [Pat39] A. L. Patterson, *Homometric structures*, Nature 143 (1939), 939–940.
* [LW88] P. Lemke, M. Werman, *On the complexity of inverting the autocorrelation function of a
  finite integer sequence, and the problem of locating n points on a line, given the (n choose 2)
  unlabelled distances between them*, IMA Preprint Series 453, University of Minnesota, 1988.
* [DGN02] A. Daurat, Y. Gérard, M. Nivat, *The chords' problem*, Theoret. Comput. Sci. 282 (2002),
  319–336.
* [DGN05] A. Daurat, Y. Gérard, M. Nivat, *Some necessary clarifications about the chords' problem
  and the partial digest problem*, Theoret. Comput. Sci. 347 (2005), 432–436.
* [RS82] J. Rosenblatt, P. D. Seymour, *The structure of homometric sets*, SIAM J. Algebraic
  Discrete Methods 3 (1982), 343–350.
* [SSL90] S. S. Skiena, W. D. Smith, P. Lemke, *Reconstructing sets from interpoint distances
  (extended abstract)*, Proc. 6th Annual Symposium on Computational Geometry (1990), 332–339.
* [Zha94] Z. Zhang, *An exponential example for a partial digest mapping algorithm*, J. Comput.
  Biol. 1 (1994), 235–239.
* [CEP03] M. Cieliebak, S. Eidenbenz, P. Penna, *Noisy data make the partial digest problem
  NP-hard*, Algorithms in Bioinformatics (WABI 2003), LNCS 2812, Springer, 2003, 111–123.
* [CE04] M. Cieliebak, S. Eidenbenz, *Measurement errors make the partial digest problem NP-hard*,
  LATIN 2004: Theoretical Informatics, LNCS 2976, Springer, 2004, 379–390.
* [JH13] K. Jaganathan, B. Hassibi, *Reconstruction of integers from pairwise distances*, IEEE
  International Conference on Acoustics, Speech and Signal Processing (ICASSP), 2013, 5974–5978.
* [EMK26] C. S. Elder, G. Marçais, C. Kingsford, *Turnpike with uncertain measurements:
  triangle-equality ILP with a deterministic recovery guarantee*, arXiv:2603.18283, 2026.
* [LSS02] P. Lemke, S. S. Skiena, W. D. Smith, *Reconstructing sets from interpoint distances*,
  DIMACS Technical Report 2002-37, 2002.
* [LSS03] P. Lemke, S. S. Skiena, W. D. Smith, *Reconstructing sets from interpoint distances*,
  in B. Aronov et al. (eds.), *Discrete and Computational Geometry: The Goodman–Pollack
  Festschrift*, Algorithms and Combinatorics 25, Springer, 2003, 597–631.
-/

/-! ### Polynomial time and `P` (copied from cslib-frontier) -/

namespace Turing.MultiTapeTM

/-- The encoding `b ↦ [b]` of the answers of a decision procedure. -/
@[expose] public def encBool : Bool ↪ List Bool :=
  ⟨fun b => [b], fun _ _ h => List.head_eq_of_cons_eq h⟩

end Turing.MultiTapeTM

public section

namespace Turing.MultiTapeTM

open Cslib

/-- `f` is computable in polynomial time: some machine with a binary alphabet and finitely many
states (CSLib's `ComputableInTimeAndSpaceOfLength`) computes `f`, relative to the encodings `encIn`
and `encOut`, within time and space bounded by polynomially bounded functions (CSLib's
`PolynomiallyBounded`) of the length of the encoded input. -/
structure ComputableInPolyTime {α β : Type*} (f : α → β) (encIn : α ↪ List Bool)
    (encOut : β ↪ List Bool) : Prop where
  /-- Polynomially bounded time and space bounds and a machine computing `f` within them. -/
  exists_bounds : ∃ t s : ℕ → ℕ, PolynomiallyBounded t ∧ PolynomiallyBounded s ∧
    ComputableInTimeAndSpaceOfLength f encIn encOut t s

end Turing.MultiTapeTM

end

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

variable {α : Type*}

/-- The problems decidable in polynomial time with respect to the encoding `enc`: `A ∈ P enc`
when a Boolean function deciding membership in `A` is computable in polynomial time (Arora and
Barak, *Computational Complexity: A Modern Approach*, Definition 1.13). -/
def P (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ f : α → Bool, ComputableInPolyTime f enc encBool ∧ ∀ a, a ∈ A ↔ f a = true}

end Cslib.Complexity

end

/-! ### Encodings as bit strings (copied from `Background/Encoding.lean`) -/

@[expose] public section

namespace Encoding

/-- A self-delimiting copy of a bit string: each bit `b` becomes `true, b`, then `false` ends the
frame. -/
def frame (w : List Bool) : List Bool := w.flatMap (fun b ↦ [true, b]) ++ [false]

/-- The bits of a frame at the start of a string. -/
def unframe : List Bool → List Bool
  | true :: b :: v => b :: unframe v
  | _ => []

/-- What follows a frame at the start of a string. -/
def dropFrame : List Bool → List Bool
  | true :: _ :: v => dropFrame v
  | false :: v => v
  | _ => []

theorem unframe_frame_append (w u : List Bool) : unframe (frame w ++ u) = w := by
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (b :: ·) ih

theorem dropFrame_frame_append (w u : List Bool) : dropFrame (frame w ++ u) = u := by
  induction w <;> simp_all [frame, dropFrame]

theorem frame_append_inj {w w' u u' : List Bool} (h : frame w ++ u = frame w' ++ u') :
    w = w' ∧ u = u' :=
  ⟨by simpa [unframe_frame_append] using congrArg unframe h,
    by simpa [dropFrame_frame_append] using congrArg dropFrame h⟩

/-- A list: its elements, each framed, one after the other. -/
def encList {α : Type} (enc : α ↪ List Bool) : List α ↪ List Bool :=
  ⟨fun l ↦ l.flatMap (frame ∘ enc), fun l l' h ↦ by
    induction l generalizing l' with
    | nil => cases l' <;> simp_all [frame]
    | cons a l ih =>
      cases l' with
      | nil => simp [frame] at h
      | cons a' l' =>
        simp only [List.flatMap_cons, Function.comp_apply] at h
        rw [enc.injective (frame_append_inj h).1, ih _ (frame_append_inj h).2]⟩

/-- A natural number in binary, least significant bit first. -/
def encNat : ℕ ↪ List Bool :=
  ⟨Nat.bits, fun m n h ↦ Nat.eq_of_testBit_eq fun i ↦ by simp [Nat.testBit_eq_inth, h]⟩

end Encoding

end

/-! ### Distances, realizations and outputs (copied from `Turnpike/Model.lean`) -/

@[expose] public section

namespace Turnpike

open Encoding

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

/-- An instance: a list of natural numbers, each in binary. -/
def encInstance : List ℕ ↪ List Bool := encList encNat

/-- An output: a list of lists of natural numbers, each in binary. -/
def encOutput : List (List ℕ) ↪ List Bool := encList (encList encNat)

end Turnpike

end

/-! ### The main results -/

public section

namespace Turnpike

/-- **The exact turnpike problem in polynomial time**: a deterministic polynomial-time algorithm
that, on every list of distances, lists each normalized realization (a multiset of points, which
may coincide) exactly once. -/
theorem enumeration :
    ∃ A : List ℕ → List (List ℕ),
      Turing.MultiTapeTM.ComputableInPolyTime A encInstance encOutput ∧
        ∀ D : List ℕ, Enumerates D (A D) :=
  sorry

/-- **The turnpike decision problem is in `P`**: it can be decided in polynomial time whether a
list of distances is the distance multiset of some finite multiset of reals. -/
theorem realizable_mem_P : Realizable ∈ Cslib.Complexity.P encInstance :=
  sorry

end Turnpike

end
