module

public import Background.Ellipsoid.PolyTime

/-!
# Rational ellipsoid feasibility

Lemma A.1 of the Turnpike paper, for the central-cut ellipsoid method on a dyadic grid
`Background.Ellipsoid.Impl.ellipsoid` (`Background/Ellipsoid/Defs.lean`):

* `Background.Ellipsoid.Impl.ellipsoid_some`: a returned point has length `d` and is accepted by the
  oracle;
* `Background.Ellipsoid.Impl.ellipsoid_none`: if no point is returned, a set inside the ball of
  radius `R` for which the oracle is valid contains no Euclidean ball of radius `ρ`
  (`Background/Ellipsoid/Correct.lean`);
* `Background.Ellipsoid.Impl.ellipsoid_polytime`: polynomial time, for an oracle that is
  polynomial-time jointly in the instance and the query (`Background/Ellipsoid/PolyTime.lean`).

The statements are those of the interface, with `ellipsoid`, `ValidOracle` and `Answer` read in
the namespace `Background.Ellipsoid.Impl` (where `ValidOracle` and `Answer` have the bodies of the
interface).
-/

@[expose] public section

namespace Background.Ellipsoid.Impl

open Turing.MultiTapeTM

/-- The answer of a separation oracle at a query point `c`: `none` accepts `c`; `some none`
reports that the set is empty; `some (some g)` is a cut, a nonzero `g` with `gᵀ (x - c) ≤ 0` for
every `x` in the set. -/
abbrev Answer : Type := Option (Option QVec)

/-- A returned point has length `d` and is accepted by the oracle. -/
theorem ellipsoid_some {d : ℕ} {R ρ : ℚ} {O : QVec → Answer} {c : QVec}
    (h : ellipsoid d R ρ O = some c) : c.length = d ∧ O c = none :=
  ellipsoid_some' h

/-- If no point is returned, a set inside the ball of radius `R` for which the oracle is valid
contains no Euclidean ball of radius `ρ`. -/
theorem ellipsoid_none {d : ℕ} {R ρ : ℚ} {O : QVec → Answer} (hρ : 0 < ρ)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : K ⊆ Metric.closedBall 0 (R : ℝ))
    (hO : ValidOracle d O K) (h : ellipsoid d R ρ O = none) (x : EuclideanSpace ℝ (Fin d)) :
    ¬ Metric.ball x (ρ : ℝ) ⊆ K :=
  ellipsoid_none' hρ hK hO h x

/-- Polynomial time, for an oracle that is computable in polynomial time jointly in the
instance and the query. -/
theorem ellipsoid_polytime {α : Type} {encα : α ↪ List Bool} {d : α → ℕ} {R ρ : α → ℚ}
    {O : α → QVec → Answer} (hd : ComputableInPolyTime d encα encUnary)
    (hR : ComputableInPolyTime R encα encQ) (hρ : ComputableInPolyTime ρ encα encQ)
    (hO : ComputableInPolyTime (fun p : α × QVec ↦ O p.1 p.2) (encPair encα encQVec)
      (encOption (encOption encQVec))) :
    ComputableInPolyTime (fun a ↦ ellipsoid (d a) (R a) (ρ a) (O a)) encα
      (encOption encQVec) :=
  ellipsoid_polytime' hd hR hρ hO

end Background.Ellipsoid.Impl
