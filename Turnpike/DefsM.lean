module

public import Turnpike.Defs
public import Background.Arith.Data
public import Mathlib.Analysis.Complex.Basic

/-!
# Shared definitions for realizations with coincident points

The objects that the proof for multisets of points adds to `Turnpike/Defs.lean`.

* **Realizing polynomials** (`IsRealizingM`): the site polynomial `P = ∑_u m_u x^u` of a
  normalized realization, where `m_u ≥ 0` is the multiplicity of the point `u`, has nonnegative
  integer coefficients, positive constant term, degree `L`, `P(1) = n` and `P P^# = h`. The
  polynomial `h` (`hPoly`) and the candidate sites `C` (`candSet`) are those of `Defs.lean`: a
  zero distance adds `2` to the central coefficient of `h`.
* **The constants** `cL = h(0)` (the product of the multiplicities at `0` and at `L`), `sZero`
  (the central coefficient of `h`, which is `∑_u m_u²`), and the bound `sBound` on the dimension
  of the computed span, `8 (⌊log₂ n⌋ + 1)`.
* **The semidefinite system** (`InSliceM`): as `InSlice`, but the identity for `J_G` is scaled by
  `cL`, since `J_G(z, 0) = c_L b_G(z)` now, and the trace is `sZero²`.
* **The sites of a realizing polynomial** (`sitesOf`): the nondecreasing list of its points, with
  multiplicity.
* **The span of a list of sparse polynomials** (`polySpan`), and **good roots** (`GoodRoots`): `d`
  roots of `h` whose residue functionals are independent on a `d`-dimensional span, with total
  multiplicity at most `sBound`.
-/

@[expose] public section

open Background

namespace Turnpike

open Polynomial

/-- `P` is a **realizing polynomial** of `D`, for multisets of points: its coefficients (the
multiplicities of the points) are nonnegative, its constant term is positive, its degree is the
diameter, `P(1) = n`, and `P P^# = h`. -/
def IsRealizingM (D : List ℕ) (P : ℤ[X]) : Prop :=
  (∀ k, 0 ≤ P.coeff k) ∧ 0 < P.coeff 0 ∧ P.natDegree = diam D ∧
    P.eval 1 = (numPoints D : ℤ) ∧ P * P.reverse = hPoly D

/-- `c_L = h(0)`, the number of pairs at distance `L`. -/
noncomputable def cL (D : List ℕ) : ℤ := (hPoly D).coeff 0

/-- The central coefficient of `h` when `L > 0`: `n` plus twice the number of zero distances. For a
realizing polynomial it is `∑_u m_u²`. -/
def sZero (D : List ℕ) : ℕ := numPoints D + 2 * D.count 0

/-- The bound `8 (⌊log₂ n⌋ + 1)` on the dimension of the computed span and on the total
multiplicity of the roots used to decode it (Theorem 6.3 and Proposition 6.4). -/
def sBound (D : List ℕ) : ℕ := 8 * (Nat.log 2 (numPoints D) + 1)

/-- The affine set `𝒜` for multisets: symmetric `G` with `N_G = h(z) h(w)`,
`c_L J_G = b_G(z) h(w)`, `tr G = sZero²` and `b_G` centered, where `b_G = J_G(z, 0)`
(`bGPoly`). -/
def InSliceM {R : Type*} [CommRing R] (D : List ℕ) (G : Matrix (Idx D) (Idx D) R) : Prop :=
  G.IsSymm ∧
    (∀ a b, NG D G a b = ((hPoly D).coeff a : R) * ((hPoly D).coeff b : R)) ∧
    (∀ a b, ((cL D : ℤ) : R) * JG D G a b = (bGPoly D G).coeff a * ((hPoly D).coeff b : R)) ∧
    G.trace = ((sZero D : R)) ^ 2 ∧
    IsCentered D (bGPoly D G)

/-- The points of a realizing polynomial, in nondecreasing order, with multiplicity. -/
noncomputable def sitesOf (D : List ℕ) (P : ℤ[X]) : List ℕ :=
  (candList D).flatMap fun k ↦ List.replicate (P.coeff k).toNat k

/-- The span of a list of sparse polynomials. -/
noncomputable def polySpan (W : List (List (ℕ × ℚ))) : Submodule ℚ ℚ[X] :=
  Submodule.span ℚ (Set.range fun k : Fin W.length ↦ sparsePoly W[k])

/-- **Good roots** for the list `W`: roots `α_1, …, α_d` of `h` (`d = |W|`) with total multiplicity
at most `sBound D`, at which the residues of the elements of `W` form an invertible matrix, so that
the residue functionals at the `α_i` are independent on the span of `W`. -/
def GoodRoots (D : List ℕ) (W : List (List (ℕ × ℚ))) : Prop :=
  ∃ α : Fin W.length → ℂ, (∀ i, (hC D).IsRoot (α i)) ∧
    (∑ i, (hC D).rootMultiplicity (α i)) ≤ sBound D ∧
    (Matrix.of fun i j : Fin W.length ↦
      residue (hC D) ((sparsePoly W[j]).map (algebraMap ℚ ℂ)) (α i)).det ≠ 0

end Turnpike
