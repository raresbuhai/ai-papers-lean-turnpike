module

public import Turnpike.Decode.CertMain

/-!
# Decoding the multiplicities

The statements of `Turnpike/Decode/API.lean` for the implementation `Turnpike.Decode.Impl.decode`
(`Turnpike/Decode/Algorithm.lean`): its completeness `mem_decode` (`Turnpike/Decode/Correct.lean`,
from Lemmas 7.2 and 7.3 in `Turnpike/Decode/Local.lean`, `Turnpike/Decode/Forms.lean` and
`Turnpike/Decode/Span.lean`) and its polynomial running time `decode_polytime`
(`Turnpike/Decode/CertMain.lean`).
-/

@[expose] public section

open Background

namespace Turnpike.Decode.Impl

open Polynomial Turing.MultiTapeTM

/-- The sites of every realizing polynomial with `b_P ∈ span W` are decoded. -/
theorem mem_decode {D : List ℕ} {W : List (List (ℕ × ℚ))} {P : ℤ[X]} (hL : 0 < diam D)
    (hP : IsRealizingM D P) (hW : LinearIndependent ℚ fun k : Fin W.length ↦ sparsePoly W[k])
    (hres : ∀ b ∈ polySpan W,
      IsCentered D b ∧ HasSimpleRealResidues (hC D) (b.map (algebraMap ℚ ℂ)))
    (hcap : W.length ≤ sBound D) (hgood : GoodRoots D W)
    (hb : (bPoly P).map (Int.castRingHom ℚ) ∈ polySpan W) :
    sitesOf D P ∈ decode D W :=
  sitesOf_mem_decode hL hP hW hres hcap hgood hb

/-- The decoder runs in polynomial time on every input. -/
theorem decode_polytime :
    ComputableInPolyTime (fun p : List ℕ × List (List (ℕ × ℚ)) ↦ decode p.1 p.2)
      (encPair (encList encNat) (encList (encList (encPair encNat encQ))))
      (encList (encList encNat)) :=
  decode_polytime_aux

end Turnpike.Decode.Impl
