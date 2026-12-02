module

public import Turnpike.Setup.Bridge
public import Turnpike.Setup.LiftVec
public import Turnpike.Setup.PolyTime.Check

/-!
# Instance data as computations

The statements of `Turnpike/Setup/API.lean`, with the algorithms `hSparse` and `bGFlat`
implemented as `Impl.hSparse` and `Impl.bGFlat`: the number of points and of candidate sites, the
sparse list of `h` (`Turnpike/Setup/SliceSys.lean`), `b_G` of a flat matrix
(`Turnpike/Setup/BGFlat.lean`), and `b_G` under `ℚ → ℝ` (`Turnpike/Setup/LiftVec.lean`). The
polynomial-time certificates are in `Turnpike/Setup/PolyTime/`.

The other files of this folder treat realizing polynomials with coefficients in `{0, 1}` (the
bridge in `Turnpike/Setup/Bridge.lean`, Lemma 4.1 in `Turnpike/Setup/LiftVec.lean`, the system as
sparse equations in `Turnpike/Setup/System.lean` and `Turnpike/Setup/PolyTime/Slice.lean`); they
are building blocks of the proofs for multisets in `Turnpike/SetupM/`.
-/

public section

open Background

namespace Turnpike.Setup

open Polynomial Matrix Turing.MultiTapeTM

/-- `b_G` commutes with `ℚ → ℝ`. -/
theorem bGPoly_map {D : List ℕ} (G : Matrix (Idx D) (Idx D) ℚ) :
    bGPoly D (G.map (fun q : ℚ ↦ (q : ℝ))) = (bGPoly D G).map (algebraMap ℚ ℝ) :=
  bGPoly_map_real G

/-! ### Instance data as computations -/

/-- The sparse list of `h` has the coefficients of `h`. -/
theorem sparseCoeff_hSparse (D : List ℕ) (e : ℕ) :
    sparseCoeff (Impl.hSparse D) e = (hPoly D).coeff e :=
  sparseCoeff_hSparse_eq D e

/-- `bGFlat D G` is the sparse list of `b_G`. -/
theorem sparsePoly_bGFlat (D : List ℕ) (G : QMat) :
    sparsePoly (Impl.bGFlat D G) =
      bGPoly D ((matOf ((candSet D).card * (candSet D).card)
        ((candSet D).card * (candSet D).card) G).submatrix (idxEquiv D) (idxEquiv D)) :=
  sparsePoly_bGFlat_eq D G

end Turnpike.Setup
