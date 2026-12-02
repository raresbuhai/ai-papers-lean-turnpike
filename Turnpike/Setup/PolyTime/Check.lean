module

public import Turnpike.Setup.PolyTime.Slice
public import Turnpike.Setup.BGFlat

/-!
# Polynomial-time certificates: `b_G` of a flat matrix

`bGFlat_polytime`: a map over all pairs of flat indices, reading the entries of the matrix by unary
indices.
-/

@[expose] public section

open Background

namespace Turnpike.Setup

open Turing.MultiTapeTM Impl

/-! ### `b_G` -/

theorem matEntry_polytime : ComputableInPolyTime (fun x : QMat × ℕ × ℕ ↦ matEntry x.1 x.2.1 x.2.2)
    (encPair encQMat (encPair encUnary encUnary)) encQ := by
  unfold matEntry
  have h := (ComputableInPolyTime.listGetD (encA := encQ) (encL := encQVec) 0).comp
    (((ComputableInPolyTime.listGetD (encA := encQVec) (encL := encQMat) []).comp
      ((ComputableInPolyTime.fst _ _).prod (ComputableInPolyTime.snd _ _).fst')).prod
        (ComputableInPolyTime.snd _ _).snd')
  exact h

@[fun_prop]
theorem matEntry_polytime' {α : Type} {input : α ↪ List Bool} {G : α → QMat} {p q : α → ℕ}
    (hG : ComputableInPolyTime G input encQMat)
    (hp : ComputableInPolyTime p input encUnary)
    (hq : ComputableInPolyTime q input encUnary) :
    ComputableInPolyTime (fun a ↦ matEntry (G a) (p a) (q a)) input encQ := by
  have h := matEntry_polytime.comp (hG.prod (hp.prod hq))
  exact h

theorem bGFlatOf_polytime : ComputableInPolyTime (fun p : List ℕ × QMat ↦ bGFlatOf p.1 p.2)
    (encPair (encList encNat) encQMat) (encList (encPair encNat encQ)) := by
  unfold bGFlatOf
  fun_prop

/-- `b_G` of a flat matrix. -/
theorem bGFlat_polytime :
    ComputableInPolyTime (fun p : List ℕ × QMat ↦ bGFlat p.1 p.2)
      (encPair (encList encNat) encQMat) (encList (encPair encNat encQ)) := by
  unfold bGFlat
  have h := bGFlatOf_polytime.comp ((candL_polytime.comp (ComputableInPolyTime.fst _ _)).prod
    (ComputableInPolyTime.snd _ _))
  exact h

end Turnpike.Setup
