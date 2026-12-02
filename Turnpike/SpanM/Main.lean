module

public import Turnpike.SpanM.Basis
public import Turnpike.SpanM.CertBasis
public import Turnpike.SetupM.API

/-!
# The span `W` for multisets

The statements of `Turnpike/SpanM/API.lean`, for the implementation `Impl.basisWM`: the
construction `basisWOf` of `Turnpike/SpanM/Defs.lean` for the system `sliceSysM D` (and the
trace `sZero D ^ 2` in the specifications). Everything is proved for an arbitrary system and
trace, so only the statements of `Turnpike/SetupM/API.lean` about `sliceSysM` are used here: it is
a list of sparse equations, computed from `D` in polynomial time (`sliceSysM_polytime`).

* `linearIndependent_basisWM`, `bGPoly_mem_polySpan`, `polySpan_basisWM_le`:
  `Turnpike/SpanM/Basis.lean`, from the description of the directions of `𝒜_U` as a linear
  system (`Turnpike/SpanM/Flat.lean`) and the perturbation `G_* + t H ⪰ 0`
  (`Turnpike/SpanM/PSD.lean`).
* `basisWM_polytime`: `Turnpike/SpanM/CertBasis.lean`.
-/

@[expose] public section

open Background

namespace Turnpike.SpanM.Impl

open Polynomial Matrix Turing.MultiTapeTM

/-- **A basis of `W`**, as sparse polynomials: the greedy basis of the polynomials `b(G_*)` and
`b(H)`, `H` in a spanning set of the directions of `𝒜_U`, for the system `sliceSysM D`. -/
def basisWM (D : List ℕ) (B : ZMat) (Gs : QMat) : List (List (ℕ × ℚ)) :=
  basisWOf D (sliceSysM D) B Gs

/-- The basis of `W` is linearly independent. -/
theorem linearIndependent_basisWM (D : List ℕ) (B : ZMat) (Gs : QMat) :
    LinearIndependent ℚ fun k : Fin (basisWM D B Gs).length ↦ sparsePoly (basisWM D B Gs)[k] :=
  basisWOf_linearIndependent D (sliceSysM D) B Gs

/-- Every rational `G ∈ 𝒜` supported on `U` has `b_G ∈ W`. -/
theorem bGPoly_mem_polySpan {D : List ℕ} {B : ZMat} {Gs : QMat}
    (hGs : InAff (dimM D) (sZero D ^ 2) (sliceSysM D) (matOf (dimM D) (dimM D) Gs))
    (hGsU : SupportedOn B (matOf (dimM D) (dimM D) Gs))
    {G : Matrix (Fin (dimM D)) (Fin (dimM D)) ℚ}
    (hG : InAff (dimM D) (sZero D ^ 2) (sliceSysM D) G) (hGU : SupportedOn B G) :
    bGPoly D (onIdx G) ∈ polySpan (basisWM D B Gs) :=
  bGPoly_mem_polySpan_basisWOf hGs hGsU hG hGU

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
  polySpan_basisWOf_le_span_psd hGs hGsU hGspd

/-- `basisWM` runs in polynomial time. -/
theorem basisWM_polytime :
    ComputableInPolyTime (fun p : List ℕ × ZMat × QMat ↦ basisWM p.1 p.2.1 p.2.2)
      (encPair (encList encNat) (encPair encZMat encQMat))
      (encList (encList (encPair encNat encQ))) :=
  (basisWOf_sys_polytime sliceSysM_polytime)

end Turnpike.SpanM.Impl
