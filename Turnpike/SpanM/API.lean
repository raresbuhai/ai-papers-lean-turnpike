module

public import Turnpike.DefsM
public import Turnpike.SetupM.API
public import Turnpike.Restrict.API
public import Turnpike.SpanM.Main

/-!
# The span `W` for multisets: interface

For the system `sliceSysM D` with trace `sZero D ²`: from the output `(B, G_*)` of
`Restrict.restrict`, a basis of `W = span_ℚ b(𝒜_U ∩ Sym(ℚ))`, as sparse polynomials. Every rational
`G ∈ 𝒜` supported on `U` has `b_G ∈ W`, and every element of `W` is a combination of `b_G`'s of
rational positive semidefinite `G ∈ 𝒜`.

Consumers import only this file; the proofs are in `Turnpike/SpanM/Main.lean`.
-/

@[expose] public section

open Background

namespace Turnpike.SpanM

open Polynomial Matrix Turing.MultiTapeTM

/-- `m = |C|²`. -/
abbrev dimM (D : List ℕ) : ℕ := (candSet D).card * (candSet D).card

/-- The matrix `G` on `Fin m`, read on `C × C`. -/
abbrev onIdx {D : List ℕ} {K : Type*} (G : Matrix (Fin (dimM D)) (Fin (dimM D)) K) :
    Matrix (Idx D) (Idx D) K :=
  G.submatrix (idxEquiv D) (idxEquiv D)

/-- `G` is supported on the span of the rows of `B`: it kills every vector orthogonal to them. -/
def SupportedOn {m : ℕ} (B : ZMat) (G : Matrix (Fin m) (Fin m) ℚ) : Prop :=
  ∀ x : Fin m → ℚ, (∀ w ∈ B, ∑ i, ((intVecOf m w i : ℤ) : ℚ) * x i = 0) → G *ᵥ x = 0

/-- A basis of `W`, as sparse polynomials. -/
def basisWM (D : List ℕ) (B : ZMat) (Gs : QMat) : List (List (ℕ × ℚ)) := Impl.basisWM D B Gs

theorem linearIndependent_basisWM (D : List ℕ) (B : ZMat) (Gs : QMat) :
    LinearIndependent ℚ fun k : Fin (basisWM D B Gs).length ↦ sparsePoly (basisWM D B Gs)[k] :=
  Impl.linearIndependent_basisWM D B Gs

/-- Every rational `G ∈ 𝒜` supported on `U` has `b_G ∈ W`. -/
theorem bGPoly_mem_polySpan {D : List ℕ} {B : ZMat} {Gs : QMat}
    (hGs : InAff (dimM D) (sZero D ^ 2) (sliceSysM D) (matOf (dimM D) (dimM D) Gs))
    (hGsU : SupportedOn B (matOf (dimM D) (dimM D) Gs))
    {G : Matrix (Fin (dimM D)) (Fin (dimM D)) ℚ}
    (hG : InAff (dimM D) (sZero D ^ 2) (sliceSysM D) G) (hGU : SupportedOn B G) :
    bGPoly D (onIdx G) ∈ polySpan (basisWM D B Gs) :=
  Impl.bGPoly_mem_polySpan hGs hGsU hG hGU

/-- Every element of `W` is a combination of `b_G`'s of rational positive semidefinite `G ∈ 𝒜`,
when `G_*` is supported on `U` and positive definite on `U`. -/
theorem polySpan_basisWM_le {D : List ℕ} {B : ZMat} {Gs : QMat}
    (hGs : InAff (dimM D) (sZero D ^ 2) (sliceSysM D) (matOf (dimM D) (dimM D) Gs))
    (hGsU : SupportedOn B (matOf (dimM D) (dimM D) Gs))
    (hGspd : ∀ x ∈ Restrict.spanOf (dimM D) B, x ≠ 0 →
      0 < x ⬝ᵥ (matOf (dimM D) (dimM D) Gs *ᵥ x)) :
    polySpan (basisWM D B Gs) ≤ Submodule.span ℚ {b | ∃ G : Matrix (Fin (dimM D))
      (Fin (dimM D)) ℚ, InAff (dimM D) (sZero D ^ 2) (sliceSysM D) G ∧
        (G.map (fun q : ℚ ↦ (q : ℝ))).PosSemidef ∧ b = bGPoly D (onIdx G)} :=
  Impl.polySpan_basisWM_le hGs hGsU hGspd

theorem basisWM_polytime :
    ComputableInPolyTime (fun p : List ℕ × ZMat × QMat ↦ basisWM p.1 p.2.1 p.2.2)
      (encPair (encList encNat) (encPair encZMat encQMat))
      (encList (encList (encPair encNat encQ))) :=
  Impl.basisWM_polytime

end Turnpike.SpanM
