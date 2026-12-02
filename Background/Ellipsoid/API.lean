module

public import Background.Arith.Data
public import Background.Ellipsoid.Main
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Rational ellipsoid feasibility: interface

The central-cut ellipsoid method with rounding to a dyadic grid, given a separation oracle
(Lemma A.1 of the Turnpike paper). It either returns a rational point that the oracle accepts, or
proves that the convex set contains no Euclidean ball of a given radius.

The implementation and proofs are in `Background/Ellipsoid/` (namespace `Background.Ellipsoid.Impl`,
collected in `Background/Ellipsoid/Main.lean`).
-/

@[expose] public section

namespace Background.Ellipsoid

open Turing.MultiTapeTM

/-- The answer of a separation oracle at a query point `c`: `none` accepts `c`; `some none`
reports that the set is empty; `some (some g)` is a cut, a nonzero `g` with `gᵀ (x - c) ≤ 0` for
every `x` in the set. -/
abbrev Answer : Type := Option (Option QVec)

/-- The ellipsoid method in dimension `d`, from the ball of radius `R` about the origin, down to
inner radius `ρ`, with oracle `O`. It queries only vectors of length `d`. -/
def ellipsoid (d : ℕ) (R ρ : ℚ) (O : QVec → Answer) : Option QVec := Impl.ellipsoid d R ρ O

/-- `O` is a valid separation oracle for `K ⊆ ℝ^d` at every query of length `d`. -/
def ValidOracle (d : ℕ) (O : QVec → Answer) (K : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ c : QVec, c.length = d →
    (O c = some none → K = ∅) ∧
      ∀ g, O c = some (some g) → (∃ i : Fin d, vecOf d g i ≠ 0) ∧
        ∀ x ∈ K, ∑ i, ((vecOf d g i : ℚ) : ℝ) * (x i - ((vecOf d c i : ℚ) : ℝ)) ≤ 0

/-- A returned point has length `d` and is accepted by the oracle. -/
theorem ellipsoid_some {d : ℕ} {R ρ : ℚ} {O : QVec → Answer} {c : QVec}
    (h : ellipsoid d R ρ O = some c) : c.length = d ∧ O c = none :=
  Impl.ellipsoid_some h

/-- If no point is returned, a set inside the ball of radius `R` for which the oracle is valid
contains no Euclidean ball of radius `ρ`. -/
theorem ellipsoid_none {d : ℕ} {R ρ : ℚ} {O : QVec → Answer} (hρ : 0 < ρ)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : K ⊆ Metric.closedBall 0 (R : ℝ))
    (hO : ValidOracle d O K) (h : ellipsoid d R ρ O = none) (x : EuclideanSpace ℝ (Fin d)) :
    ¬ Metric.ball x (ρ : ℝ) ⊆ K :=
  Impl.ellipsoid_none hρ hK hO h x

/-- Polynomial time, for an oracle that is computable in polynomial time jointly in the
instance and the query. -/
theorem ellipsoid_polytime {α : Type} {encα : α ↪ List Bool} {d : α → ℕ} {R ρ : α → ℚ}
    {O : α → QVec → Answer} (hd : ComputableInPolyTime d encα encUnary)
    (hR : ComputableInPolyTime R encα encQ) (hρ : ComputableInPolyTime ρ encα encQ)
    (hO : ComputableInPolyTime (fun p : α × QVec ↦ O p.1 p.2) (encPair encα encQVec)
      (encOption (encOption encQVec))) :
    ComputableInPolyTime (fun a ↦ ellipsoid (d a) (R a) (ρ a) (O a)) encα
      (encOption encQVec) :=
  Impl.ellipsoid_polytime hd hR hρ hO

end Background.Ellipsoid
