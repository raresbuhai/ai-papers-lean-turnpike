module

public import Turnpike.DefsM
public import Turnpike.Roots.Main

/-!
# Good roots for the computed span: interface

Proposition 6.4 of the paper. Let `W` be a linearly independent list
of rational polynomials whose span consists of centered polynomials `b` such that `b / (x h) dx`
has at most simple poles and real residues. Then `|W| ≤ sBound D`, and there are `|W|` roots of
`h`, with total multiplicity at most `sBound D`, at which the residue functionals are independent
on the span (`GoodRoots`). The residues generate a totally real field `K`; they are constant on the
roots of each irreducible factor of `h` over `K`, opposite at inverse roots, and vanish on
reciprocal factors, so one root of each nonreciprocal factor already separates the span. The
chosen roots and their inverses lie on `2 |W|` distinct nonreciprocal factors of the same
multiplicities, and Theorem 6.3 bounds the number of nonreciprocal factors over `K`, with
multiplicity, by less than `2 sBound D`.

Consumers import only this file; the proof is in `Turnpike/Roots/Main.lean`.
-/

@[expose] public section

open Background

namespace Turnpike

open Polynomial

/-- **Proposition 6.4**: the dimension bound and good roots. -/
theorem goodRoots_of_residues {D : List ℕ} {P : ℤ[X]} (hP : IsRealizingM D P)
    (hL : 0 < diam D) {W : List (List (ℕ × ℚ))}
    (hW : LinearIndependent ℚ fun k : Fin W.length ↦ sparsePoly W[k])
    (hres : ∀ b ∈ polySpan W,
      IsCentered D b ∧ HasSimpleRealResidues (hC D) (b.map (algebraMap ℚ ℂ))) :
    W.length ≤ sBound D ∧ GoodRoots D W :=
  Roots.goodRoots_of_residues hP hL hW hres

end Turnpike
