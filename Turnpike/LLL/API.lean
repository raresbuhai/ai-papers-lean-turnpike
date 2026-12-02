module

public import Background.Arith.Data
public import Turnpike.LLL.Main
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# LLL reduction for a rational inner product: interface

Lemma A.2 of the paper. Given a positive definite rational `d × d` Gram matrix `G` (the inner
product of `ℚ^d`, or of a lattice basis in some metric), `lll d G = (T, g)` returns a unimodular
integer matrix `T` and the squared Gram–Schmidt lengths `g` of the basis `T e₁, …, T e_d` of
`ℤ^d`, which is `3/4`-LLL-reduced in the inner product `G`. The new basis has Gram matrix
`H = Tᵀ G T`. The specification states the consequences of reduction that §5 uses.

The implementation and proofs are in `Turnpike/LLL/` (namespace `Turnpike.LLL.Impl`, collected in
`Turnpike/LLL/Main.lean`).
-/

@[expose] public section

open Background

namespace Turnpike.LLL

open Turing.MultiTapeTM Matrix

/-- LLL reduction of `ℤ^d` in the inner product with Gram matrix `G`: a unimodular matrix (as a
list of rows; the new basis vectors are its columns) and the squared Gram–Schmidt lengths. -/
def lll (d : ℕ) (G : QMat) : ZMat × QVec := Impl.lll d G

/-- The properties of the reduced basis used in §5, for positive definite `G`:
* `T` is unimodular;
* the squared Gram–Schmidt lengths are positive and `g_i ≤ 2 g_{i+1}`;
* a vector whose last nonzero coordinate in the new basis is the `j`-th one has squared length at
  least `z_j² g_j`;
* the basis vectors are short: `H_ii ≤ g_i + (1/4) ∑_{j < i} g_j` (size reduction). -/
theorem lll_spec {d : ℕ} {G : QMat} (hG : (matOf d d G).PosDef) :
    let T := intMatOf d d (lll d G).1
    let H := (T.map (Int.cast : ℤ → ℚ))ᵀ * matOf d d G * T.map (Int.cast : ℤ → ℚ)
    let g := vecOf d (lll d G).2
    (T.det = 1 ∨ T.det = -1) ∧ (∀ i, 0 < g i) ∧
      (∀ i j : Fin d, (j : ℕ) = i + 1 → g i ≤ 2 * g j) ∧
      (∀ (z : Fin d → ℚ) (j : Fin d), (∀ i, j < i → z i = 0) → z j ^ 2 * g j ≤ z ⬝ᵥ (H *ᵥ z)) ∧
      (∀ i, H i i ≤ g i + (1 / 4) * ∑ j ∈ Finset.univ.filter (· < i), g j) :=
  Impl.lll_spec hG

/-- Polynomial time on all inputs (with a step budget, so also when `G` is not positive
definite). -/
theorem lll_polytime :
    ComputableInPolyTime (fun p : ℕ × QMat ↦ lll p.1 p.2) (encPair encUnary encQMat)
      (encPair encZMat encQVec) :=
  Impl.lll_polytime

end Turnpike.LLL
