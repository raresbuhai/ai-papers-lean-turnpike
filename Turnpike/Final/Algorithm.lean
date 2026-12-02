module

public import Turnpike.Decode.API
public import Turnpike.SpanM.API
public import CslibFrontier.Foundations.Data.List.EraseDupsBy

/-!
# The algorithm

On a list of distances `D`, with `m = |C|²` and `T₀ = sZero D ²`:

* if all distances are `0` (`diam D = 0`), the only candidate is `n` copies of `0`;
* otherwise:
  1. restrict the semidefinite system (`sliceSysM D`) by Proposition 5.1 (`Restrict.restrict`);
     if that fails, there is no realization;
  2. compute a basis of the span `W` (`SpanM.basisWM`);
  3. decode the multiplicities (`decode`, which gives up unless `dim W ≤ sBound D`);
* finally, keep the candidates that are normalized realizations (`checkSitesM`, an exact
  comparison of distance multisets), without repetitions.

The definitions are `noncomputable` for Lean's code generator only, since the linear algebra is
specified through Mathlib's determinant; that they are computed by a polynomial-time Turing
machine is `Turnpike/Final/PolyTime.lean`.
-/

@[expose] public section

namespace Turnpike.Final

open SpanM

/-- The candidate site lists when some distance is positive: steps 1–3. -/
noncomputable def candidatesPos (D : List ℕ) : List (List ℕ) :=
  (Restrict.restrict (dimM D) (sZero D ^ 2) (sliceSysM D)).elim []
    fun p ↦ decode D (basisWM D p.1 p.2)

/-- The candidate site lists. -/
noncomputable def candidates (D : List ℕ) : List (List ℕ) :=
  if decide (diam D = 0) then [List.replicate (numPoints D) 0] else candidatesPos D

/-- **The algorithm**: the candidates that pass the exact check, without repetitions. -/
noncomputable def turnpikeAlg (D : List ℕ) : List (List ℕ) :=
  ((candidates D).filter (checkSitesM D)).eraseDupsBy fun a b ↦ decide (a = b)

end Turnpike.Final
