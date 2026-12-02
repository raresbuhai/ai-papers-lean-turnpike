module

public import Turnpike.Setup.PolyTime.Basic
public import Turnpike.Setup.System

/-!
# Polynomial-time certificates: the system (4.1)

Composition rules for the pieces of `sysOf` (`rowSite`, `colSite`, `flatPairs`, the coefficient
functions, `sparseCoeff`, `expList`), the rule `eqOf_polytime` for one equation (a map over all
pairs of flat indices), and the certificate of `sliceSys`, family by family: each family is a map
(or a double map) over the exponent list, which has polynomial length. Sizes need no bookkeeping:
every step is a composition of certified operations.
-/

@[expose] public section

open Background

namespace Turnpike.Setup

open Turing.MultiTapeTM Impl

/-- One sparse matrix equation. -/
abbrev encMatEq : MatEq ↪ List Bool :=
  encPair (encList (encPair (encPair encUnary encUnary) encQ)) encQ

/-! ### Flat indices -/

theorem rowSite_polytime : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ rowSite p.1 p.2)
    (encPair (encList encNat) encUnary) encNat := by
  unfold rowSite; fun_prop

@[fun_prop]
theorem rowSite_polytime' {α : Type} {input : α ↪ List Bool} {c : α → List ℕ} {p : α → ℕ}
    (hc : ComputableInPolyTime c input (encList encNat))
    (hp : ComputableInPolyTime p input encUnary) :
    ComputableInPolyTime (fun a ↦ rowSite (c a) (p a)) input encNat :=
  rowSite_polytime.comp (hc.prod hp)

theorem colSite_polytime : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ colSite p.1 p.2)
    (encPair (encList encNat) encUnary) encNat := by
  unfold colSite; fun_prop

@[fun_prop]
theorem colSite_polytime' {α : Type} {input : α ↪ List Bool} {c : α → List ℕ} {p : α → ℕ}
    (hc : ComputableInPolyTime c input (encList encNat))
    (hp : ComputableInPolyTime p input encUnary) :
    ComputableInPolyTime (fun a ↦ colSite (c a) (p a)) input encNat :=
  colSite_polytime.comp (hc.prod hp)

theorem flatPairs_polytime : ComputableInPolyTime flatPairs (encList encNat)
    (encList (encPair encUnary encUnary)) := by
  unfold flatPairs; fun_prop

@[fun_prop]
theorem flatPairs_polytime' {α : Type} {input : α ↪ List Bool} {c : α → List ℕ}
    (hc : ComputableInPolyTime c input (encList encNat)) :
    ComputableInPolyTime (fun a ↦ flatPairs (c a)) input
      (encList (encPair encUnary encUnary)) :=
  flatPairs_polytime.comp hc

/-! ### Coefficients -/

@[fun_prop]
theorem ngCoef_polytime' {α : Type} {input : α ↪ List Bool} {a b u v s t : α → ℕ}
    (ha : ComputableInPolyTime a input encNat)
    (hb : ComputableInPolyTime b input encNat)
    (hu : ComputableInPolyTime u input encNat)
    (hv : ComputableInPolyTime v input encNat)
    (hs : ComputableInPolyTime s input encNat)
    (ht : ComputableInPolyTime t input encNat) :
    ComputableInPolyTime (fun x ↦ ngCoef (a x) (b x) (u x) (v x) (s x) (t x)) input
      encQ := by
  unfold ngCoef; fun_prop

@[fun_prop]
theorem bCoef_polytime' {α : Type} {input : α ↪ List Bool} {a u v s t : α → ℕ}
    (ha : ComputableInPolyTime a input encNat)
    (hu : ComputableInPolyTime u input encNat)
    (hv : ComputableInPolyTime v input encNat)
    (hs : ComputableInPolyTime s input encNat)
    (ht : ComputableInPolyTime t input encNat) :
    ComputableInPolyTime (fun x ↦ bCoef (a x) (u x) (v x) (s x) (t x)) input encQ := by
  unfold bCoef; fun_prop

@[fun_prop]
theorem jgCoef_polytime' {α : Type} {input : α ↪ List Bool} {w : α → ℚ} {a b u v s t : α → ℕ}
    (hw : ComputableInPolyTime w input encQ)
    (ha : ComputableInPolyTime a input encNat)
    (hb : ComputableInPolyTime b input encNat)
    (hu : ComputableInPolyTime u input encNat)
    (hv : ComputableInPolyTime v input encNat)
    (hs : ComputableInPolyTime s input encNat)
    (ht : ComputableInPolyTime t input encNat) :
    ComputableInPolyTime (fun x ↦ jgCoef (w x) (a x) (b x) (u x) (v x) (s x) (t x))
      input encQ := by
  unfold jgCoef; fun_prop

theorem sparseCoeff_polytime :
    ComputableInPolyTime (fun p : List (ℕ × ℤ) × ℕ ↦ sparseCoeff p.1 p.2)
      (encPair (encList (encPair encNat encIntBin)) encNat) encIntBin := by
  unfold sparseCoeff; fun_prop

@[fun_prop]
theorem sparseCoeff_polytime' {α : Type} {input : α ↪ List Bool} {l : α → List (ℕ × ℤ)}
    {e : α → ℕ} (hl : ComputableInPolyTime l input (encList (encPair encNat encIntBin)))
    (he : ComputableInPolyTime e input encNat) :
    ComputableInPolyTime (fun a ↦ sparseCoeff (l a) (e a)) input encIntBin :=
  sparseCoeff_polytime.comp (hl.prod he)

theorem expList_polytime :
    ComputableInPolyTime (fun p : List ℕ × List (ℕ × ℤ) ↦ expList p.1 p.2)
      (encPair (encList encNat) (encList (encPair encNat encIntBin))) (encList encNat) := by
  unfold expList; fun_prop

@[fun_prop]
theorem expList_polytime' {α : Type} {input : α ↪ List Bool} {c : α → List ℕ}
    {l : α → List (ℕ × ℤ)} (hc : ComputableInPolyTime c input (encList encNat))
    (hl : ComputableInPolyTime l input (encList (encPair encNat encIntBin))) :
    ComputableInPolyTime (fun a ↦ expList (c a) (l a)) input (encList encNat) :=
  expList_polytime.comp (hc.prod hl)

/-! ### Equations -/

/-- One equation `eqOf c κ r`, for a coefficient function certified on the sites of every pair
of flat indices. -/
theorem eqOf_polytime {γ : Type} {encIn : γ ↪ List Bool} {c : γ → List ℕ}
    {κ : γ → ℕ → ℕ → ℕ → ℕ → ℚ} {r : γ → ℚ}
    (hc : ComputableInPolyTime c encIn (encList encNat))
    (hκ : ComputableInPolyTime (fun y : γ × (ℕ × ℕ) ↦ κ y.1 (rowSite (c y.1) y.2.1)
      (colSite (c y.1) y.2.1) (rowSite (c y.1) y.2.2) (colSite (c y.1) y.2.2))
      (encPair encIn (encPair encUnary encUnary)) encQ)
    (hr : ComputableInPolyTime r encIn encQ) :
    ComputableInPolyTime (fun x ↦ eqOf (c x) (κ x) (r x)) encIn encMatEq := by
  unfold eqOf
  exact (ComputableInPolyTime.mapWithInput (flatPairs_polytime.comp hc)
    ((ComputableInPolyTime.snd _ _).prod hκ)).prod hr

theorem ngEqs_polytime : ComputableInPolyTime (fun D : List ℕ ↦
    (expList (candL D) (hSparse D)).flatMap fun a ↦ (expList (candL D) (hSparse D)).map fun b ↦
      eqOf (candL D) (ngCoef a b)
        (((sparseCoeff (hSparse D) a : ℤ) : ℚ) * ((sparseCoeff (hSparse D) b : ℤ) : ℚ)))
    (encList encNat) (encList encMatEq) := by
  refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
  refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
  exact eqOf_polytime (by fun_prop) (by fun_prop) (by fun_prop)

theorem jgEqs_polytime : ComputableInPolyTime (fun D : List ℕ ↦
    (expList (candL D) (hSparse D)).flatMap fun a ↦ (expList (candL D) (hSparse D)).map fun b ↦
      eqOf (candL D) (jgCoef ((sparseCoeff (hSparse D) b : ℤ) : ℚ) a b) 0)
    (encList encNat) (encList encMatEq) := by
  refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
  refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
  exact eqOf_polytime (by fun_prop) (by fun_prop) (by fun_prop)

theorem suppEqs_polytime : ComputableInPolyTime (fun D : List ℕ ↦
    (expList (candL D) (hSparse D)).map fun a ↦
      eqOf (candL D) (fun u v s t ↦ if sparseCoeff (hSparse D) a = 0 then bCoef a u v s t
        else 0) 0)
    (encList encNat) (encList encMatEq) := by
  refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
  exact eqOf_polytime (by fun_prop) (by fun_prop) (by fun_prop)

theorem symmEqs_polytime : ComputableInPolyTime (fun D : List ℕ ↦
    (expList (candL D) (hSparse D)).map fun a ↦
      eqOf (candL D) (fun u v s t ↦ if a ≤ 2 * diam D then
        bCoef a u v s t - bCoef (2 * diam D - a) u v s t else 0) 0)
    (encList encNat) (encList encMatEq) := by
  refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
  exact eqOf_polytime (by fun_prop) (by fun_prop) (by fun_prop)

theorem endEq_polytime {e : List ℕ → ℕ} (he : ComputableInPolyTime e (encList encNat) encNat) :
    ComputableInPolyTime (fun D : List ℕ ↦ eqOf (candL D) (bCoef (e D)) 0)
      (encList encNat) encMatEq :=
  eqOf_polytime (by fun_prop) (by fun_prop) (by fun_prop)

theorem sliceSys_polytime : ComputableInPolyTime sliceSys (encList encNat) encMatSys := by
  unfold sliceSys sysOf
  have h0 := endEq_polytime (e := fun _ ↦ 0) (by fun_prop)
  have hL := endEq_polytime (e := fun D ↦ 2 * diam D) (by fun_prop)
  have h := (((ngEqs_polytime.listAppend' jgEqs_polytime).listAppend' suppEqs_polytime).listAppend'
    symmEqs_polytime).listAppend' (h0.cons' (hL.cons' (ComputableInPolyTime.const [])))
  exact h

end Turnpike.Setup
