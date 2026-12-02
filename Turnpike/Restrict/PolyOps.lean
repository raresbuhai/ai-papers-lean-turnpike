module

public import Turnpike.Restrict.Algorithm
public import Background.Arith.API
public import Background.Arith.Extra
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary

/-!
# Polynomial-time certificates for the list helpers

Certificates (`Turing.MultiTapeTM.ComputableInPolyTime`), as `fun_prop` composition rules, for
the list operations of `Turnpike/Restrict/Algorithm.lean`: lookups (`ent`, `atv`, `entZ`),
tabulations (`vec`, `tab`, `vecZ`, `flat`), sums (`sumR`, `sumZ`), and the interfaces used by the
algorithm (`chart`, `psdTest`, `lll`). Dimensions and indices
are unary, rationals are `encQ`, integers `encIntBin`. Keeping the helpers folded lets `fun_prop`
compose them without unfolding nested lookups.
-/

public section

open Background

namespace Turnpike.Restrict

open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

@[fun_prop]
theorem ent' {A : α → QMat} {i j : α → ℕ} (hA : ComputableInPolyTime A input encQMat)
    (hi : ComputableInPolyTime i input encUnary)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun x ↦ ent (A x) (i x) (j x)) input encQ := by
  have h := (listGetD (encA := encQ) (encL := encList encQ) 0).comp
    (((listGetD (encA := encList encQ) (encL := encList (encList encQ)) []).comp
      (hA.prod hi)).prod hj)
  exact h.of_enc_eq fun _ ↦ rfl

@[fun_prop]
theorem atv' {v : α → QVec} {i : α → ℕ} (hv : ComputableInPolyTime v input encQVec)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun x ↦ atv (v x) (i x)) input encQ := by
  have h := (listGetD (encA := encQ) (encL := encList encQ) 0).comp (hv.prod hi)
  exact h.of_enc_eq fun _ ↦ rfl

@[fun_prop]
theorem entZ' {A : α → ZMat} {i j : α → ℕ} (hA : ComputableInPolyTime A input encZMat)
    (hi : ComputableInPolyTime i input encUnary)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun x ↦ entZ (A x) (i x) (j x)) input encIntBin := by
  have h := (listGetD (encA := encIntBin) (encL := encList encIntBin) 0).comp
    (((listGetD (encA := encList encIntBin) (encL := encList (encList encIntBin)) []).comp
      (hA.prod hi)).prod hj)
  exact h.of_enc_eq fun _ ↦ rfl

@[fun_prop]
theorem vec' {n : α → ℕ} {f : α → ℕ → ℚ} (hn : ComputableInPolyTime n input encUnary)
    (hf : ComputableInPolyTime (fun p : α × ℕ ↦ f p.1 p.2) (encPair input encUnary) encQ) :
    ComputableInPolyTime (fun x ↦ vec (n x) (f x)) input encQVec :=
  mapWithInput (range.comp hn) hf

@[fun_prop]
theorem vecZ' {n : α → ℕ} {f : α → ℕ → ℤ} (hn : ComputableInPolyTime n input encUnary)
    (hf : ComputableInPolyTime (fun p : α × ℕ ↦ f p.1 p.2) (encPair input encUnary)
      encIntBin) :
    ComputableInPolyTime (fun x ↦ vecZ (n x) (f x)) input (encList encIntBin) :=
  mapWithInput (range.comp hn) hf

@[fun_prop]
theorem tab' {r c : α → ℕ} {g : α → ℕ → ℕ → ℚ} (hr : ComputableInPolyTime r input encUnary)
    (hc : ComputableInPolyTime c input encUnary)
    (hg : ComputableInPolyTime (fun p : (α × ℕ) × ℕ ↦ g p.1.1 p.1.2 p.2)
      (encPair (encPair input encUnary) encUnary) encQ) :
    ComputableInPolyTime (fun x ↦ tab (r x) (c x) (g x)) input encQMat :=
  mapWithInput (range.comp hr) (vec' (hc.comp (fst input encUnary)) hg)

@[fun_prop]
theorem sumR' {n : α → ℕ} {f : α → ℕ → ℚ} (hn : ComputableInPolyTime n input encUnary)
    (hf : ComputableInPolyTime (fun p : α × ℕ ↦ f p.1 p.2) (encPair input encUnary) encQ) :
    ComputableInPolyTime (fun x ↦ sumR (n x) (f x)) input encQ :=
  rat_sum' (vec' hn hf)

@[fun_prop]
theorem sumZ' {n : α → ℕ} {f : α → ℕ → ℤ} (hn : ComputableInPolyTime n input encUnary)
    (hf : ComputableInPolyTime (fun p : α × ℕ ↦ f p.1 p.2) (encPair input encUnary)
      encIntBin) :
    ComputableInPolyTime (fun x ↦ sumZ (n x) (f x)) input encIntBin :=
  intBin_sum.comp (vecZ' hn hf)

@[fun_prop]
theorem flat' {m : α → ℕ} {g : α → ℕ → ℕ → ℚ} (hm : ComputableInPolyTime m input encUnary)
    (hg : ComputableInPolyTime (fun p : (α × ℕ) × ℕ ↦ g p.1.1 p.1.2 p.2)
      (encPair (encPair input encUnary) encUnary) encQ) :
    ComputableInPolyTime (fun x ↦ flat (m x) (g x)) input encQVec :=
  flatMapWithInput (range.comp hm) (vec' (hm.comp (fst input encUnary)) hg)

/-! ### The interfaces, as composition rules -/

@[fun_prop]
theorem chart' {r c : α → ℕ} {A : α → QMat} {b : α → QVec}
    (hr : ComputableInPolyTime r input encUnary)
    (hc : ComputableInPolyTime c input encUnary)
    (hA : ComputableInPolyTime A input encQMat)
    (hb : ComputableInPolyTime b input encQVec) :
    ComputableInPolyTime (fun x ↦ LinAlg.chart (r x) (c x) (A x) (b x)) input
      (encOption (encPair encQVec (encPair (encList encQVec) (encList encUnary)))) := by
  have h := LinAlg.chart_polytime.comp (hr.prod (hc.prod (hA.prod hb)))
  exact h

@[fun_prop]
theorem psdTest' {n : α → ℕ} {M : α → QMat} (hn : ComputableInPolyTime n input encUnary)
    (hM : ComputableInPolyTime M input encQMat) :
    ComputableInPolyTime (fun x ↦ LinAlg.psdTest (n x) (M x)) input (encOption encQVec) := by
  have h := LinAlg.psdTest_polytime.comp (hn.prod hM)
  exact h

@[fun_prop]
theorem lll' {n : α → ℕ} {G : α → QMat} (hn : ComputableInPolyTime n input encUnary)
    (hG : ComputableInPolyTime G input encQMat) :
    ComputableInPolyTime (fun x ↦ LLL.lll (n x) (G x)) input (encPair encZMat encQVec) := by
  have h := LLL.lll_polytime.comp (hn.prod hG)
  exact h

end Turnpike.Restrict
