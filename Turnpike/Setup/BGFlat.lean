module

public import Turnpike.Setup.CandList

/-!
# `b_G` of a flat matrix

For a `|C|² × |C|²` matrix `G` given as a list of rows and numbered by `idxEquiv`, `bGFlat D G`
lists, for every pair of flat indices `(p, q)` with sites `(u, v)` and `(s, t)`, the term
`[v = s = 0] (u - t) G_{pq} x^{u + t}` of `b_G`. As a sum over all index pairs this is exactly the
definition of `bGPoly` (`sparsePoly_bGFlat_eq`).
-/

@[expose] public section

open Background

namespace Turnpike.Setup

open Polynomial Finset Matrix

namespace Impl

/-- The entry `(p, q)` of a matrix given as a list of rows, `0` out of range. -/
def matEntry (G : QMat) (p q : ℕ) : ℚ := (G.getD p []).getD q 0

/-- The terms of `b_G` for sites `c` and a matrix `G` given as a list of rows. -/
def bGFlatOf (c : List ℕ) (G : QMat) : List (ℕ × ℚ) :=
  (flatPairs c).map fun pq ↦ (rowSite c pq.1 + colSite c pq.2,
    (if colSite c pq.1 = 0 ∧ rowSite c pq.2 = 0 then (rowSite c pq.1 : ℚ) - colSite c pq.2
      else 0) * matEntry G pq.1 pq.2)

/-- `b_G` of a `|C|² × |C|²` matrix given as a list of rows, as a sparse list. -/
def bGFlat (D : List ℕ) (G : QMat) : List (ℕ × ℚ) := bGFlatOf (candL D) G

end Impl

open Impl

/-- `bGFlat D G` is the sparse list of `b_G`. -/
theorem sparsePoly_bGFlat_eq (D : List ℕ) (G : QMat) :
    sparsePoly (bGFlat D G) =
      bGPoly D ((matOf ((candSet D).card * (candSet D).card)
        ((candSet D).card * (candSet D).card) G).submatrix (idxEquiv D) (idxEquiv D)) := by
  rw [bGFlat, candL_eq, bGFlatOf, sparsePoly, List.map_map]
  have h := sum_flatPairs (D := D) fun p q ↦
    C ((if colSite (candList D) p = 0 ∧ rowSite (candList D) q = 0 then
      (rowSite (candList D) p : ℚ) - colSite (candList D) q else 0) * matEntry G p q) *
      (X : ℚ[X]) ^ (rowSite (candList D) p + colSite (candList D) q)
  simp only [Function.comp_def]
  rw [h, bGPoly]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  simp only [rowSite_idxEquiv, colSite_idxEquiv, submatrix_apply, matOf, matEntry]
  split_ifs <;> simp

end Turnpike.Setup
