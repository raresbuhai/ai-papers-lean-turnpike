module

public import Turnpike.DefsM
public import Background.Arith.Data
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Turnpike.Decode.Main

/-!
# Decoding the multiplicities: interface

§7 of the paper. Given the list `W` of sparse polynomials spanning `W`, `decode D W` returns
candidate site lists (with multiplicity). It returns `[]` unless `|W| ≤ sBound D`, so it runs in
polynomial time on every input. Under the hypotheses below it lists the sites of every realizing
polynomial `P` with `b_P ∈ span W`. In the coordinates `β` of `b = ∑_l β_l W_l`, the coefficient
identities of `F = h 𝒟P - a(β) P` and `G = P P^# - h` (`a = (𝒟h + b)/2`), multiplied by monomials
in `β`, reduce every monomial of degree `sBound D + 1` to lower degree (Lemma 7.3; at each good root
`α_i` of multiplicity `e_i` they give the relation `∏_{k ≤ e_i} (u_i(β) - k)` with `u_i` the residue
of `a(β) dx/(x h)`, Lemma 7.2). Multiplication by an integer packing `λ(β)` of the coefficients of
`b` is then a matrix with `λ(β)` as an eigenvalue for every genuine `β`; the integer roots of its
characteristic polynomial (`intRoots`) give the candidates, their digits give `b_P`, and `P` is
recovered from `b_P` by linear algebra.

Consumers import only this file; the proofs are in `Turnpike/Decode/Main.lean`.
-/

@[expose] public section

open Background

namespace Turnpike

open Polynomial Turing.MultiTapeTM

/-- The candidate site lists decoded from the span `W` (`[]` unless `|W| ≤ sBound D`). -/
noncomputable def decode (D : List ℕ) (W : List (List (ℕ × ℚ))) : List (List ℕ) :=
  Decode.Impl.decode D W

/-- The sites of every realizing polynomial with `b_P ∈ span W` are decoded. -/
theorem mem_decode {D : List ℕ} {W : List (List (ℕ × ℚ))} {P : ℤ[X]} (hL : 0 < diam D)
    (hP : IsRealizingM D P) (hW : LinearIndependent ℚ fun k : Fin W.length ↦ sparsePoly W[k])
    (hres : ∀ b ∈ polySpan W,
      IsCentered D b ∧ HasSimpleRealResidues (hC D) (b.map (algebraMap ℚ ℂ)))
    (hcap : W.length ≤ sBound D) (hgood : GoodRoots D W)
    (hb : (bPoly P).map (Int.castRingHom ℚ) ∈ polySpan W) :
    sitesOf D P ∈ decode D W :=
  Decode.Impl.mem_decode hL hP hW hres hcap hgood hb

theorem decode_polytime :
    ComputableInPolyTime (fun p : List ℕ × List (List (ℕ × ℚ)) ↦ decode p.1 p.2)
      (encPair (encList encNat) (encList (encList (encPair encNat encQ))))
      (encList (encList encNat)) :=
  Decode.Impl.decode_polytime

end Turnpike
