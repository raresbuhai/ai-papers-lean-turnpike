module

public import Turnpike.SpanM.Cert

/-!
# Polynomial-time certificate of `basisWOf`

`basisWOf` is a straight-line composition of list operations, charts (`LinAlg.chart`) and
`bGFlat`, so its certificate is compositional: each step below is certified by `fun_prop`
from the rules for lists, unary and binary naturals and rationals, and the earlier steps, or
assembled by hand from them (stating each intermediate certificate, so that elaboration does not
unfold the operations). The system of equations is part of the input (`basisWOf_polytime`); for a
system computed from `D` in polynomial time, the composite is polynomial time in
`(D, B, G_*)` (`basisWOf_sys_polytime`).
-/

@[expose] public section

open Background

namespace Turnpike.SpanM.Impl

open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

/-- The encoding of sparse matrix equations. -/
abbrev encMatEq : MatEq ↪ List Bool :=
  encPair (encList (encPair (encPair encUnary encUnary) encQ)) encQ

@[fun_prop]
theorem symRows_polytime : ComputableInPolyTime symRows encUnary encQMat := by
  unfold symRows matRow
  fun_prop

@[fun_prop]
theorem traceRow_polytime : ComputableInPolyTime traceRow encUnary encQVec := by
  unfold traceRow matRow
  fun_prop

theorem eqRow_polytime : ComputableInPolyTime (fun p : ℕ × MatEq ↦ eqRow p.1 p.2)
    (encPair encUnary encMatEq) encQVec := by
  unfold eqRow matRow eqCoeff
  fun_prop

@[fun_prop]
theorem eqRow_polytime' {m : α → ℕ} {e : α → MatEq}
    (hm : ComputableInPolyTime m input encUnary)
    (he : ComputableInPolyTime e input encMatEq) :
    ComputableInPolyTime (fun x ↦ eqRow (m x) (e x)) input encQVec := by
  have h := comp₂ eqRow_polytime hm he
  exact h

theorem suppRows_polytime : ComputableInPolyTime (fun p : ℕ × List QVec ↦ suppRows p.1 p.2)
    (encPair encUnary (encList encQVec)) encQMat := by
  unfold suppRows matRow
  fun_prop

@[fun_prop]
theorem suppRows_polytime' {m : α → ℕ} {d : α → List QVec}
    (hm : ComputableInPolyTime m input encUnary)
    (hd : ComputableInPolyTime d input (encList encQVec)) :
    ComputableInPolyTime (fun x ↦ suppRows (m x) (d x)) input encQMat := by
  have h := comp₂ suppRows_polytime hm hd
  exact h

theorem nullVecs_polytime : ComputableInPolyTime (fun p : ℕ × ZMat ↦ nullVecs p.1 p.2)
    (encPair encUnary encZMat) (encList encQVec) := by
  unfold nullVecs
  fun_prop

@[fun_prop]
theorem nullVecs_polytime' {m : α → ℕ} {B : α → ZMat}
    (hm : ComputableInPolyTime m input encUnary)
    (hB : ComputableInPolyTime B input encZMat) :
    ComputableInPolyTime (fun x ↦ nullVecs (m x) (B x)) input (encList encQVec) := by
  have h := comp₂ nullVecs_polytime hm hB
  exact h

/-- The encoding of the data `(m, eqs, B)` of the system `dirRows`. -/
abbrev encDir : ℕ × MatSys × ZMat ↪ List Bool := encPair encUnary (encPair encMatSys encZMat)

theorem dirRows_polytime :
    ComputableInPolyTime (fun p : ℕ × MatSys × ZMat ↦ dirRows p.1 p.2.1 p.2.2) encDir
      encQMat := by
  have hm : ComputableInPolyTime (fun p : ℕ × MatSys × ZMat ↦ p.1) encDir encUnary :=
    fst encUnary (encPair encMatSys encZMat)
  have hs : ComputableInPolyTime (fun p : ℕ × MatSys × ZMat ↦ p.2.1) encDir encMatSys :=
    comp₁ (fst encMatSys encZMat) (snd encUnary (encPair encMatSys encZMat))
  have hB : ComputableInPolyTime (fun p : ℕ × MatSys × ZMat ↦ p.2.2) encDir encZMat :=
    comp₁ (snd encMatSys encZMat) (snd encUnary (encPair encMatSys encZMat))
  have h1 := comp₁ symRows_polytime hm
  have h2 := comp₁ traceRow_polytime hm
  have he : ComputableInPolyTime (fun q : (ℕ × MatSys × ZMat) × MatEq ↦ eqRow q.1.1 q.2)
      (encPair encDir encMatEq) encQVec :=
    eqRow_polytime' (comp₁ hm (fst encDir encMatEq)) (snd encDir encMatEq)
  have h3 : ComputableInPolyTime (fun p : ℕ × MatSys × ZMat ↦ p.2.1.map (eqRow p.1))
      encDir encQMat := mapWithInput hs he
  have hn : ComputableInPolyTime (fun p : ℕ × MatSys × ZMat ↦ nullVecs p.1 p.2.2)
      encDir (encList encQVec) := nullVecs_polytime' hm hB
  have h4 := suppRows_polytime' hm hn
  have h := h1.listAppend' ((h2.cons' (h3.listAppend' h4)))
  exact h

@[fun_prop]
theorem dirRows_polytime' {m : α → ℕ} {eqs : α → MatSys} {B : α → ZMat}
    (hm : ComputableInPolyTime m input encUnary)
    (heqs : ComputableInPolyTime eqs input encMatSys)
    (hB : ComputableInPolyTime B input encZMat) :
    ComputableInPolyTime (fun x ↦ dirRows (m x) (eqs x) (B x)) input encQMat := by
  have h := comp₃ dirRows_polytime hm heqs hB
  exact h

theorem dirVecs_polytime :
    ComputableInPolyTime (fun p : ℕ × MatSys × ZMat ↦ dirVecs p.1 p.2.1 p.2.2) encDir
      (encList encQVec) := by
  unfold dirVecs
  fun_prop

@[fun_prop]
theorem dirVecs_polytime' {m : α → ℕ} {eqs : α → MatSys} {B : α → ZMat}
    (hm : ComputableInPolyTime m input encUnary)
    (heqs : ComputableInPolyTime eqs input encMatSys)
    (hB : ComputableInPolyTime B input encZMat) :
    ComputableInPolyTime (fun x ↦ dirVecs (m x) (eqs x) (B x)) input
      (encList encQVec) := by
  have h := comp₃ dirVecs_polytime hm heqs hB
  exact h

theorem unflat_polytime : ComputableInPolyTime (fun p : ℕ × QVec ↦ unflat p.1 p.2)
    (encPair encUnary encQVec) encQMat := by
  unfold unflat
  fun_prop

@[fun_prop]
theorem unflat_polytime' {m : α → ℕ} {v : α → QVec}
    (hm : ComputableInPolyTime m input encUnary)
    (hv : ComputableInPolyTime v input encQVec) :
    ComputableInPolyTime (fun x ↦ unflat (m x) (v x)) input encQMat := by
  have h := comp₂ unflat_polytime hm hv
  exact h

/-- The encoding of sparse polynomials. -/
abbrev encSparse : List (ℕ × ℚ) ↪ List Bool := encList (encPair encNat encQ)

/-- The encoding of the input `(D, eqs, B, G_*)` of `basisWOf`. -/
abbrev encIn4 : List ℕ × MatSys × ZMat × QMat ↪ List Bool :=
  encPair (encList encNat) (encPair encMatSys (encPair encZMat encQMat))

/-- The encoding of the input `(D, B, G_*)` of the interface. -/
abbrev encIn3 : List ℕ × ZMat × QMat ↪ List Bool :=
  encPair (encList encNat) (encPair encZMat encQMat)

theorem gens_polytime :
    ComputableInPolyTime
      (fun p : List ℕ × MatSys × ZMat × QMat ↦ gens p.1 p.2.1 p.2.2.1 p.2.2.2)
      encIn4 (encList encSparse) := by
  have hD : ComputableInPolyTime (fun p : List ℕ × MatSys × ZMat × QMat ↦ p.1) encIn4
      (encList encNat) := fst (encList encNat) (encPair encMatSys (encPair encZMat encQMat))
  have hr : ComputableInPolyTime (fun p : List ℕ × MatSys × ZMat × QMat ↦ p.2) encIn4
      (encPair encMatSys (encPair encZMat encQMat)) :=
    snd (encList encNat) (encPair encMatSys (encPair encZMat encQMat))
  have hs : ComputableInPolyTime (fun p : List ℕ × MatSys × ZMat × QMat ↦ p.2.1) encIn4
      encMatSys := comp₁ (fst encMatSys (encPair encZMat encQMat)) hr
  have hr' : ComputableInPolyTime (fun p : List ℕ × MatSys × ZMat × QMat ↦ p.2.2) encIn4
      (encPair encZMat encQMat) := comp₁ (snd encMatSys (encPair encZMat encQMat)) hr
  have hB : ComputableInPolyTime (fun p : List ℕ × MatSys × ZMat × QMat ↦ p.2.2.1) encIn4
      encZMat := comp₁ (fst encZMat encQMat) hr'
  have hG : ComputableInPolyTime (fun p : List ℕ × MatSys × ZMat × QMat ↦ p.2.2.2) encIn4
      encQMat := comp₁ (snd encZMat encQMat) hr'
  have h0 := bGFlat_polytime' hD hG
  have hv := dirVecs_polytime' (dimM_polytime' hD) hs hB
  have hb : ComputableInPolyTime
      (fun q : (List ℕ × MatSys × ZMat × QMat) × QVec ↦ bGFlat q.1.1 (unflat (dimM q.1.1) q.2))
      (encPair encIn4 encQVec) encSparse :=
    bGFlat_polytime' (comp₁ hD (fst encIn4 encQVec))
      (unflat_polytime' (dimM_polytime' (comp₁ hD (fst encIn4 encQVec))) (snd encIn4 encQVec))
  have h1 : ComputableInPolyTime (fun p : List ℕ × MatSys × ZMat × QMat ↦
      (dirVecs (dimM p.1) p.2.1 p.2.2.1).map fun v ↦ bGFlat p.1 (unflat (dimM p.1) v)) encIn4
      (encList encSparse) := mapWithInput hv hb
  have h := h0.cons' h1
  unfold gens
  exact h

@[fun_prop]
theorem expList_polytime :
    ComputableInPolyTime expList (encList encSparse) (encList encNat) := by
  unfold expList
  fun_prop

theorem denseOf_polytime :
    ComputableInPolyTime (fun p : List ℕ × List (ℕ × ℚ) ↦ denseOf p.1 p.2)
      (encPair (encList encNat) encSparse) encQVec := by
  unfold denseOf
  fun_prop

@[fun_prop]
theorem denseOf_polytime' {E : α → List ℕ} {l : α → List (ℕ × ℚ)}
    (hE : ComputableInPolyTime E input (encList encNat))
    (hl : ComputableInPolyTime l input encSparse) :
    ComputableInPolyTime (fun x ↦ denseOf (E x) (l x)) input encQVec := by
  have h := comp₂ denseOf_polytime hE hl
  exact h

theorem colMat_polytime :
    ComputableInPolyTime (fun p : ℕ × ℕ × List QVec ↦ colMat p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary (encList encQVec))) encQMat := by
  unfold colMat
  fun_prop

@[fun_prop]
theorem colMat_polytime' {c i : α → ℕ} {vs : α → List QVec}
    (hc : ComputableInPolyTime c input encUnary)
    (hi : ComputableInPolyTime i input encUnary)
    (hvs : ComputableInPolyTime vs input (encList encQVec)) :
    ComputableInPolyTime (fun x ↦ colMat (c x) (i x) (vs x)) input encQMat := by
  have h := comp₃ colMat_polytime hc hi hvs
  exact h

theorem greedyIdx_polytime : ComputableInPolyTime (fun p : ℕ × List QVec ↦ greedyIdx p.1 p.2)
    (encPair encUnary (encList encQVec)) (encList encUnary) := by
  unfold greedyIdx
  fun_prop

@[fun_prop]
theorem greedyIdx_polytime' {c : α → ℕ} {vs : α → List QVec}
    (hc : ComputableInPolyTime c input encUnary)
    (hvs : ComputableInPolyTime vs input (encList encQVec)) :
    ComputableInPolyTime (fun x ↦ greedyIdx (c x) (vs x)) input (encList encUnary) := by
  have h := comp₂ greedyIdx_polytime hc hvs
  exact h

/-- **`basisWOf` runs in polynomial time.** -/
theorem basisWOf_polytime :
    ComputableInPolyTime
      (fun p : List ℕ × MatSys × ZMat × QMat ↦ basisWOf p.1 p.2.1 p.2.2.1 p.2.2.2)
      encIn4 (encList encSparse) := by
  have hL := gens_polytime
  have hE := comp₁ expList_polytime hL
  have hc := comp₁ (length_list encNat) hE
  have hE' := comp₁ hE (fst encIn4 encSparse)
  have hd : ComputableInPolyTime (fun q : (List ℕ × MatSys × ZMat × QMat) × List (ℕ × ℚ) ↦
      denseOf (expList (gens q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2)) q.2)
      (encPair encIn4 encSparse) encQVec :=
    denseOf_polytime' hE' (snd encIn4 encSparse)
  have hvs : ComputableInPolyTime (fun p : List ℕ × MatSys × ZMat × QMat ↦
      (gens p.1 p.2.1 p.2.2.1 p.2.2.2).map
        (denseOf (expList (gens p.1 p.2.1 p.2.2.1 p.2.2.2)))) encIn4
      (encList encQVec) := mapWithInput hL hd
  have hi := greedyIdx_polytime' hc hvs
  have hL' := comp₁ hL (fst encIn4 encUnary)
  have hg : ComputableInPolyTime (fun q : (List ℕ × MatSys × ZMat × QMat) × ℕ ↦
      (gens q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2).getD q.2 []) (encPair encIn4 encUnary)
      encSparse :=
    getD_polytime' [] hL' (snd encIn4 encUnary)
  have h : ComputableInPolyTime (fun p : List ℕ × MatSys × ZMat × QMat ↦
      (greedyIdx (expList (gens p.1 p.2.1 p.2.2.1 p.2.2.2)).length
        ((gens p.1 p.2.1 p.2.2.1 p.2.2.2).map
          (denseOf (expList (gens p.1 p.2.1 p.2.2.1 p.2.2.2))))).map
            fun i ↦ (gens p.1 p.2.1 p.2.2.1 p.2.2.2).getD i []) encIn4 (encList encSparse) :=
    mapWithInput hi hg
  unfold basisWOf
  exact h

/-- **`basisWOf` for a system computed from `D` in polynomial time runs in polynomial time.** -/
theorem basisWOf_sys_polytime {sys : List ℕ → MatSys}
    (hsys : ComputableInPolyTime sys (encList encNat) encMatSys) :
    ComputableInPolyTime (fun p : List ℕ × ZMat × QMat ↦ basisWOf p.1 (sys p.1) p.2.1 p.2.2)
      encIn3 (encList encSparse) := by
  have hD : ComputableInPolyTime (fun p : List ℕ × ZMat × QMat ↦ p.1) encIn3
      (encList encNat) := fst (encList encNat) (encPair encZMat encQMat)
  have hB : ComputableInPolyTime (fun p : List ℕ × ZMat × QMat ↦ p.2.1) encIn3 encZMat :=
    comp₁ (fst encZMat encQMat) (snd (encList encNat) (encPair encZMat encQMat))
  have hG : ComputableInPolyTime (fun p : List ℕ × ZMat × QMat ↦ p.2.2) encIn3 encQMat :=
    comp₁ (snd encZMat encQMat) (snd (encList encNat) (encPair encZMat encQMat))
  have h := comp₄ basisWOf_polytime hD (comp₁ hsys hD) hB hG
  exact h

end Turnpike.SpanM.Impl
