module

public import Turnpike.Setup.CandList

/-!
# The system (4.1), computed

`sliceSys D` is the system `sysOf` of `Turnpike/Setup/SliceSys.lean` for the computed candidate
sites `candL D`, the diameter and the sparse list of `h`. Since `candL D = candList D`, it cuts out
`𝒜` (`inAff_sliceSys`, Lemma 4.1, first part).
-/

@[expose] public section

namespace Turnpike.Setup

namespace Impl

/-- **Lemma 4.1, first part**: the system (4.1) as sparse equations on `|C|² × |C|²` matrices,
numbered by `idxEquiv`. -/
def sliceSys (D : List ℕ) : MatSys := sysOf (candL D) (diam D) (hSparse D)

end Impl

open Impl

/-- **Lemma 4.1, first part**: the equations `sliceSys D` cut out `𝒜`. -/
theorem inAff_sliceSys (D : List ℕ) (K : Type) [Field K] [CharZero K]
    (G : Matrix (Fin ((candSet D).card * (candSet D).card))
      (Fin ((candSet D).card * (candSet D).card)) K) :
    InAff ((candSet D).card * (candSet D).card) (numPoints D ^ 2) (sliceSys D) G ↔
      InSlice D (G.submatrix (idxEquiv D) (idxEquiv D)) := by
  rw [sliceSys, candL_eq]
  exact inAff_sysOf_iff G

end Turnpike.Setup
