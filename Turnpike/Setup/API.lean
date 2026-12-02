module

public import Turnpike.Defs
public import Background.Arith.Data
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import Turnpike.Setup.Main

/-!
# Instance data as computations: interface

The data of an instance that the algorithm computes, with polynomial-time certificates: the number
of points, `|C|`, the sparse list of `h`, and `b_G` of a flat matrix (`bGFlat`); and the fact that
`b_G` commutes with `ℚ → ℝ`. The parts for multisets of points (the bridge, the system and the
final check) are in `Turnpike/SetupM/API.lean`.

Instances `D` are encoded with cslib-frontier's `encList encNat` (definitionally
`Turnpike.encInstance`). Exponents of sparse polynomials are in binary (`encNat`), since they go
up to `2L`; matrix indices are in unary.

The proofs and implementations are in `Turnpike/Setup/` (namespace `Turnpike.Setup`, collected in
`Turnpike/Setup/Main.lean`). Some of these files (the bridge and the system for realizing
polynomials with coefficients in `{0, 1}`) are building blocks of `Turnpike/SetupM/`.
-/

@[expose] public section

open Background

namespace Turnpike

open Polynomial Matrix Turing.MultiTapeTM

/-! ### The map `ℚ → ℝ` -/

theorem bGPoly_map {D : List ℕ} (G : Matrix (Idx D) (Idx D) ℚ) :
    bGPoly D (G.map (fun q : ℚ ↦ (q : ℝ))) = (bGPoly D G).map (algebraMap ℚ ℝ) :=
  Setup.bGPoly_map G

/-! ### Instance data as computations -/

theorem numPoints_polytime : ComputableInPolyTime numPoints (encList encNat) encUnary :=
  Setup.numPoints_polytime

theorem card_candSet_polytime :
    ComputableInPolyTime (fun D ↦ (candSet D).card) (encList encNat) encUnary :=
  Setup.card_candSet_polytime

/-- The nonzero coefficients of `h`, as a sparse list. -/
def hSparse (D : List ℕ) : List (ℕ × ℤ) := Setup.Impl.hSparse D

theorem sparseCoeff_hSparse (D : List ℕ) (e : ℕ) :
    sparseCoeff (hSparse D) e = (hPoly D).coeff e :=
  Setup.sparseCoeff_hSparse D e

/-- `b_G` of a `|C|² × |C|²` matrix given as a list of rows, numbered by `idxEquiv`, as a sparse
list. -/
def bGFlat (D : List ℕ) (G : QMat) : List (ℕ × ℚ) := Setup.Impl.bGFlat D G

theorem sparsePoly_bGFlat (D : List ℕ) (G : QMat) :
    sparsePoly (bGFlat D G) =
      bGPoly D ((matOf ((candSet D).card * (candSet D).card)
        ((candSet D).card * (candSet D).card) G).submatrix (idxEquiv D) (idxEquiv D)) :=
  Setup.sparsePoly_bGFlat D G

theorem bGFlat_polytime :
    ComputableInPolyTime (fun p : List ℕ × QMat ↦ bGFlat p.1 p.2)
      (encPair (encList encNat) encQMat) (encList (encPair encNat encQ)) :=
  Setup.bGFlat_polytime

end Turnpike
