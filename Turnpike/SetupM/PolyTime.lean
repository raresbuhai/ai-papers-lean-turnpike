module

public import Turnpike.SetupM.SliceSys
public import Turnpike.SetupM.Check
public import Turnpike.Setup.PolyTime.Slice

/-!
# Polynomial-time certificates for multisets of points

Certificates (`ComputableInPolyTime`), each with a `fun_prop` composition rule.

* `sZero_polytime`, `sBound_polytime`: `n + 2 #{zero distances}` and `8 (⌊log₂ n⌋ + 1)` in unary,
  from the unary number of points, a count over `D` and cslib-frontier's unary logarithm.
* `sliceSysM_polytime`: the system `sliceSysM`, family by family as for `Setup.Impl.sliceSys`; only
  the family of the scaled `J_G` equations is new (`jgEqsM_polytime`).
* `checkSitesM_polytime`: the comparisons of all pairs of positions, the differences (a map over
  the suffixes of the list) and the comparison of the numbers of occurrences.
-/

@[expose] public section

open Background

namespace Turnpike.SetupM

open Turing.MultiTapeTM Setup Setup.Impl Impl

/-! ### Instance data -/

theorem sZero_polytime : ComputableInPolyTime sZero (encList encNat) encUnary := by
  unfold sZero
  fun_prop

theorem sBound_polytime : ComputableInPolyTime sBound (encList encNat) encUnary := by
  unfold sBound
  fun_prop

/-! ### The system -/

@[fun_prop]
theorem jgCoefM_polytime' {α : Type} {input : α ↪ List Bool} {cl w : α → ℚ} {a b u v s t : α → ℕ}
    (hcl : ComputableInPolyTime cl input encQ)
    (hw : ComputableInPolyTime w input encQ)
    (ha : ComputableInPolyTime a input encNat)
    (hb : ComputableInPolyTime b input encNat)
    (hu : ComputableInPolyTime u input encNat)
    (hv : ComputableInPolyTime v input encNat)
    (hs : ComputableInPolyTime s input encNat)
    (ht : ComputableInPolyTime t input encNat) :
    ComputableInPolyTime
      (fun x ↦ jgCoefM (cl x) (w x) (a x) (b x) (u x) (v x) (s x) (t x)) input encQ := by
  unfold jgCoefM; fun_prop

theorem jgEqsM_polytime : ComputableInPolyTime (fun D : List ℕ ↦
    (expList (candL D) (hSparse D)).flatMap fun a ↦ (expList (candL D) (hSparse D)).map fun b ↦
      eqOf (candL D) (jgCoefM ((sparseCoeff (hSparse D) 0 : ℤ) : ℚ)
        ((sparseCoeff (hSparse D) b : ℤ) : ℚ) a b) 0)
    (encList encNat) (encList encMatEq) := by
  refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
  refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
  exact eqOf_polytime (by fun_prop) (by fun_prop) (by fun_prop)

theorem sliceSysM_polytime : ComputableInPolyTime sliceSysM (encList encNat) encMatSys := by
  unfold sliceSysM sysOfM
  have h0 := endEq_polytime (e := fun _ ↦ 0) (by fun_prop)
  have hL := endEq_polytime (e := fun D ↦ 2 * diam D) (by fun_prop)
  have h := (((ngEqs_polytime.listAppend' jgEqsM_polytime).listAppend' suppEqs_polytime).listAppend'
    symmEqs_polytime).listAppend' (h0.cons' (hL.cons' (ComputableInPolyTime.const [])))
  exact h

/-! ### The final check -/

theorem nondecreasing_polytime :
    ComputableInPolyTime nondecreasing (encList encNat) encBool := by
  unfold nondecreasing
  fun_prop

theorem diffs_polytime : ComputableInPolyTime diffs (encList encNat) (encList encNat) := by
  unfold diffs
  fun_prop

theorem sameCounts_polytime :
    ComputableInPolyTime (fun p : List ℕ × List ℕ ↦ sameCounts p.1 p.2)
      (encPair (encList encNat) (encList encNat)) encBool := by
  unfold sameCounts
  fun_prop

/-- The final check. -/
theorem checkSitesM_polytime :
    ComputableInPolyTime (fun p : List ℕ × List ℕ ↦ checkSitesM p.1 p.2)
      (encPair (encList encNat) (encList encNat)) encBool := by
  unfold checkSitesM
  have hi := nondecreasing_polytime
  have hd := diffs_polytime
  have hs := sameCounts_polytime
  fun_prop

end Turnpike.SetupM
