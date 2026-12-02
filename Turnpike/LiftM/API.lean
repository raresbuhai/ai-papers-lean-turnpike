module

public import Turnpike.DefsM
public import Turnpike.LiftM.Main

/-!
# Real residues from the semidefinite system, for multisets: interface

Lemma 4.2 for the system `InSliceM`, where `c_L J_G = b_G(z) h(w)` and `h(0) = c_L > 0`.

The proof is `Turnpike.LiftM.hasSimpleRealResidues_bGPolyM` (`Turnpike/LiftM/Main.lean`).
-/

@[expose] public section

namespace Turnpike

open Polynomial

/-- **Lemma 4.2 for multisets.** -/
theorem hasSimpleRealResidues_bGPolyM {D : List ℕ} (hD : ∃ P, IsRealizingM D P)
    (hL : 0 < diam D) {G : Matrix (Idx D) (Idx D) ℝ} (hG : InSliceM D G) (hpsd : G.PosSemidef) :
    HasSimpleRealResidues (hC D) ((bGPoly D G).map (algebraMap ℝ ℂ)) :=
  LiftM.hasSimpleRealResidues_bGPolyM hD hL hG hpsd

end Turnpike
