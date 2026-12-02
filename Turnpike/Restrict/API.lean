module

public import Turnpike.Defs
public import Background.Arith.Data
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Turnpike.Restrict.Main

/-!
# Restricting a matrix system while preserving integral vectors: interface

Proposition 5.1 of the paper. Given an affine set `𝒜` of symmetric `m × m` matrices of
trace `T₀ > 0` (`InAff m T₀ eqs`), `restrict m T₀ eqs` either reports that no integral `v` has
`v vᵀ ∈ 𝒜` (`none`), or returns an integer basis `B` of a subspace `U` and a rational `G_* ∈ 𝒜`
such that `U` contains every integral `v` with `v vᵀ ∈ 𝒜`, and `G_*` is supported on `U` and
positive definite on `U`.

The implementation and proofs are in `Turnpike/Restrict/` (namespace `Turnpike.Restrict.Impl`,
collected in `Turnpike/Restrict/Main.lean`).
-/

@[expose] public section

open Background

namespace Turnpike.Restrict

open Turing.MultiTapeTM Matrix

/-- The span of the integer vectors `B` (of length `m`), in `ℚ^m`. -/
def spanOf (m : ℕ) (B : ZMat) : Submodule ℚ (Fin m → ℚ) :=
  Submodule.span ℚ (Set.range fun w : Fin B.length ↦ fun i ↦ ((intVecOf m B[w] i : ℤ) : ℚ))

/-- Proposition 5.1: `none`, or a basis `B` of `U` and the matrix `G_*` (a list of rows). -/
def restrict (m T₀ : ℕ) (eqs : MatSys) : Option (ZMat × QMat) := Impl.restrict m T₀ eqs

/-- `none` only if no integral `v` has `v vᵀ ∈ 𝒜`. -/
theorem restrict_none {m T₀ : ℕ} {eqs : MatSys} (hT₀ : 0 < T₀) (h : restrict m T₀ eqs = none)
    (v : Fin m → ℤ) :
    ¬ InAff m T₀ eqs (vecMulVec (fun i ↦ (v i : ℚ)) (fun i ↦ (v i : ℚ))) :=
  Impl.restrict_none hT₀ h v

/-- The two conclusions of Proposition 5.1. -/
theorem restrict_some {m T₀ : ℕ} {eqs : MatSys} {B : ZMat} {Gs : QMat} (hT₀ : 0 < T₀)
    (h : restrict m T₀ eqs = some (B, Gs)) :
    (∀ v : Fin m → ℤ, InAff m T₀ eqs (vecMulVec (fun i ↦ (v i : ℚ)) (fun i ↦ (v i : ℚ))) →
        (fun i ↦ (v i : ℚ)) ∈ spanOf m B) ∧
      InAff m T₀ eqs (matOf m m Gs) ∧
      (∀ x : Fin m → ℚ, (∀ w ∈ B, ∑ i, ((intVecOf m w i : ℤ) : ℚ) * x i = 0) →
        matOf m m Gs *ᵥ x = 0) ∧
      (∀ x ∈ spanOf m B, x ≠ 0 → 0 < x ⬝ᵥ (matOf m m Gs *ᵥ x)) :=
  Impl.restrict_some hT₀ h

theorem restrict_polytime :
    ComputableInPolyTime (fun p : ℕ × ℕ × MatSys ↦ restrict p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary encMatSys)) (encOption (encPair encZMat encQMat)) :=
  Impl.restrict_polytime

end Turnpike.Restrict
