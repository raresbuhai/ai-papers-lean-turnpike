module

public import Turnpike.Final.Algorithm
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# The algorithm runs in polynomial time

`turnpikeAlg` is computable in polynomial time on every input (`turnpikeAlg_polytime`): it is a
composition of the polynomial-time steps `sliceSysM`, `Restrict.restrict`, `SpanM.basisWM`,
`decode` (which caps the dimension itself) and `checkSitesM`, followed by a filter and the removal
of duplicates. Nothing here depends on the mathematics of the correctness proof.

Composite certificates are built first and then matched to the goal by rewriting (or proved for
an abstract function and instantiated): a definitional check against the goal would unfold the
algorithm.
-/

public section

open Background

namespace Turnpike.Final

open Turing.MultiTapeTM ComputableInPolyTime SpanM

theorem dimM_polytime : ComputableInPolyTime dimM (encList encNat) encUnary :=
  unary_mul.comp (card_candSet_polytime.prod card_candSet_polytime)

theorem restrict_sliceSysM_polytime :
    ComputableInPolyTime
      (fun D ↦ Restrict.restrict (dimM D) (sZero D ^ 2) (sliceSysM D)) (encList encNat)
      (encOption (encPair encZMat encQMat)) := by
  have hargs : ComputableInPolyTime (fun D ↦ (dimM D, sZero D ^ 2, sliceSysM D))
      (encList encNat) (encPair encUnary (encPair encUnary encMatSys)) :=
    dimM_polytime.prod (((unary_pow 2).comp sZero_polytime).prod sliceSysM_polytime)
  have h := Restrict.restrict_polytime.comp hargs
  simpa only [Function.comp_def] using h

theorem candidatesPos_polytime :
    ComputableInPolyTime candidatesPos (encList encNat) (encList (encList encNat)) := by
  have hbody : ComputableInPolyTime
      (fun p : List ℕ × (ZMat × QMat) ↦ decode p.1 (basisWM p.1 p.2.1 p.2.2))
      (encPair (encList encNat) (encPair encZMat encQMat)) (encList (encList encNat)) := by
    have hargs := (fst (encList encNat) (encPair encZMat encQMat)).prod basisWM_polytime
    have h := decode_polytime.comp hargs
    simpa only [Function.comp_def] using h
  exact optionElimWithInput restrict_sliceSysM_polytime (const []) hbody

/-- Testing whether a polynomial-time natural number vanishes is polynomial time. -/
theorem decide_eq_zero_polytime {f : List ℕ → ℕ}
    (hf : ComputableInPolyTime f (encList encNat) encNat) :
    ComputableInPolyTime (fun D ↦ decide (f D = 0)) (encList encNat) encBool := by
  have h := decide_eq' hf (const (encIn := encList encNat) (encOut := encNat) (0 : ℕ))
  exact h

theorem candidates_polytime :
    ComputableInPolyTime candidates (encList encNat) (encList (encList encNat)) := by
  have hc := decide_eq_zero_polytime diam_polytime
  have hrep : ComputableInPolyTime (fun D ↦ [List.replicate (numPoints D) 0])
      (encList encNat) (encList (encList encNat)) := by
    have h := cons' (replicate numPoints_polytime (const (encOut := encNat) (0 : ℕ)))
      (const (encIn := encList encNat) (encOut := encList (encList encNat)) [])
    exact h
  have h := ComputableInPolyTime.ite' (hc) (hrep)
    (candidatesPos_polytime)
  exact h

/-- **The algorithm runs in polynomial time.** -/
theorem turnpikeAlg_polytime :
    ComputableInPolyTime turnpikeAlg (encList encNat) (encList (encList encNat)) := by
  have hfilter : ComputableInPolyTime (fun D ↦ (candidates D).filter (checkSitesM D))
      (encList encNat) (encList (encList encNat)) :=
    ComputableInPolyTime.filterWithInput candidates_polytime checkSitesM_polytime
  have heq : ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × List ℕ ↦ decide (p.1.2 = p.2))
      (encPair (encPair (encList encNat) (encList encNat)) (encList encNat)) encBool :=
    decide_eq' ((snd _ _).comp (fst _ _)) (snd _ _)
  exact ComputableInPolyTime.eraseDupsByWithInput hfilter heq

end Turnpike.Final
