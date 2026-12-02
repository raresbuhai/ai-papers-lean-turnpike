module

public import Turnpike.Model
public import Turnpike.Final.Decision

/-!
# Main results: proofs

The statements of `Turnpike/Challenge.lean`, proved. The algorithm is `Turnpike.Final.turnpikeAlg`
(`Turnpike/Final/Algorithm.lean`); its correctness is `Turnpike.Final.enumerates_turnpikeAlg`
and its running time `Turnpike.Final.turnpikeAlg_polytime`.
-/

public section

namespace Turnpike

/-- **The exact turnpike problem in polynomial time**: a deterministic polynomial-time algorithm
that, on every list of distances, lists each normalized realization exactly once. -/
theorem enumeration :
    ∃ A : List ℕ → List (List ℕ),
      Turing.MultiTapeTM.ComputableInPolyTime A encInstance encOutput ∧
        ∀ D : List ℕ, Enumerates D (A D) :=
  ⟨Final.turnpikeAlg, Final.turnpikeAlg_polytime, Final.enumerates_turnpikeAlg⟩

/-- **The turnpike decision problem is in `P`**: it can be decided in polynomial time whether a
list of distances is the distance multiset of some finite multiset of reals. -/
theorem realizable_mem_P : Realizable ∈ Cslib.Complexity.P encInstance :=
  Final.realizable_mem_P

end Turnpike
