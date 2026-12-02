module

public import Turnpike.SpanM.Defs
public import Background.Arith.API
public import CslibFrontier.Tactic.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# Polynomial-time certificates: common pieces

Certificates (`ComputableInPolyTime`, with `fun_prop` composition rules) for the
operations of other parts that the computation of the basis calls (`LinAlg.chart`, `bGFlat`,
`|C|`), and for small operations: lookup in a list at a unary index, `Option.isNone`, `zeroVec`,
`chartVecs`, `sparseCoeff`.

The helpers `comp₁`, …, `comp₄` compose a certificate of an uncurried operation with
certificates of its arguments. Intermediate certificates are stated explicitly and all encodings
are given, which keeps elaboration from unfolding the operations.

Encodings: indices and dimensions in unary, exponents and distances in binary (`encNat`),
rationals by `encQ`, vectors as lists, matrices as lists of rows.
-/

@[expose] public section

open Background

namespace Turnpike.SpanM.Impl

open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

/-- The encoding of charts. -/
abbrev encChart : Option LinAlg.ChartData ↪ List Bool :=
  encOption (encPair encQVec (encPair (encList encQVec) (encList encUnary)))

/-! ### Composition with beta-reduced results

Composing a certificate of an uncurried operation with `ComputableInPolyTime.comp` gives a
statement about `f ∘ g`; checking it against `fun x ↦ op (a x) (b x)` can make Lean unfold `op`
before `Function.comp`. These forms state the composite with an application instead. -/

theorem comp₁ {β δ : Type} {eB : β ↪ List Bool} {eD : δ ↪ List Bool}
    {f : β → δ} {g : α → β}
    (hf : ComputableInPolyTime f eB eD) (hg : ComputableInPolyTime g input eB) :
    ComputableInPolyTime (fun x ↦ f (g x)) input eD := hf.comp hg

theorem comp₂ {β γ δ : Type} {eB : β ↪ List Bool} {eC : γ ↪ List Bool} {eD : δ ↪ List Bool}
    {f : β × γ → δ} {g : α → β} {h : α → γ}
    (hf : ComputableInPolyTime f (encPair eB eC) eD)
    (hg : ComputableInPolyTime g input eB) (hh : ComputableInPolyTime h input eC) :
    ComputableInPolyTime (fun x ↦ f (g x, h x)) input eD := hf.comp (hg.prod hh)

theorem comp₃ {β γ ε δ : Type} {eB : β ↪ List Bool} {eC : γ ↪ List Bool}
    {eE : ε ↪ List Bool} {eD : δ ↪ List Bool}
    {f : β × γ × ε → δ} {g : α → β} {h : α → γ} {k : α → ε}
    (hf : ComputableInPolyTime f (encPair eB (encPair eC eE)) eD)
    (hg : ComputableInPolyTime g input eB) (hh : ComputableInPolyTime h input eC)
    (hk : ComputableInPolyTime k input eE) :
    ComputableInPolyTime (fun x ↦ f (g x, h x, k x)) input eD :=
  hf.comp (hg.prod (hh.prod hk))

theorem comp₄ {β γ ε ζ δ : Type} {eB : β ↪ List Bool} {eC : γ ↪ List Bool}
    {eE : ε ↪ List Bool} {eZ : ζ ↪ List Bool} {eD : δ ↪ List Bool}
    {f : β × γ × ε × ζ → δ} {g : α → β} {h : α → γ} {k : α → ε} {l : α → ζ}
    (hf : ComputableInPolyTime f (encPair eB (encPair eC (encPair eE eZ))) eD)
    (hg : ComputableInPolyTime g input eB) (hh : ComputableInPolyTime h input eC)
    (hk : ComputableInPolyTime k input eE) (hl : ComputableInPolyTime l input eZ) :
    ComputableInPolyTime (fun x ↦ f (g x, h x, k x, l x)) input eD :=
  hf.comp (hg.prod (hh.prod (hk.prod hl)))

/-! ### Operations of other parts -/

@[fun_prop]
theorem chart_polytime' {r c : α → ℕ} {A : α → QMat} {b : α → QVec}
    (hr : ComputableInPolyTime r input encUnary)
    (hc : ComputableInPolyTime c input encUnary)
    (hA : ComputableInPolyTime A input encQMat)
    (hb : ComputableInPolyTime b input encQVec) :
    ComputableInPolyTime (fun x ↦ LinAlg.chart (r x) (c x) (A x) (b x)) input encChart := by
  have h := comp₄ LinAlg.chart_polytime hr hc hA hb
  exact h

@[fun_prop]
theorem bGFlat_polytime' {d : α → List ℕ} {g : α → QMat}
    (hd : ComputableInPolyTime d input (encList encNat))
    (hg : ComputableInPolyTime g input encQMat) :
    ComputableInPolyTime (fun x ↦ bGFlat (d x) (g x)) input
      (encList (encPair encNat encQ)) := by
  have h := comp₂ bGFlat_polytime hd hg
  exact h

attribute [fun_prop] Turnpike.card_candSet_polytime

@[fun_prop]
theorem card_candSet_polytime' {d : α → List ℕ}
    (hd : ComputableInPolyTime d input (encList encNat)) :
    ComputableInPolyTime (fun x ↦ (candSet (d x)).card) input encUnary := by
  have h := comp₁ card_candSet_polytime hd
  exact h

@[fun_prop]
theorem dimM_polytime : ComputableInPolyTime dimM (encList encNat) encUnary := by
  have h := comp₂ unary_mul card_candSet_polytime card_candSet_polytime
  exact h

@[fun_prop]
theorem dimM_polytime' {d : α → List ℕ}
    (hd : ComputableInPolyTime d input (encList encNat)) :
    ComputableInPolyTime (fun x ↦ dimM (d x)) input encUnary := by
  have h := comp₁ dimM_polytime hd
  exact h

/-! ### Lists and options -/

/-- Lookup in a computed list at a computed unary index. -/
@[fun_prop]
theorem getD_polytime' {β : Type} {enc : β ↪ List Bool} {l : α → List β} {i : α → ℕ} (d : β)
    (hl : ComputableInPolyTime l input (encList enc))
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun x ↦ (l x).getD (i x) d) input enc := by
  have h := comp₂ (listGetD (encA := enc) (encL := encList enc) d) hl hi
  exact h

/-- Emptiness of a computed option. -/
@[fun_prop]
theorem isNone_polytime' {β : Type} {enc : β ↪ List Bool} {v : α → Option β}
    (hv : ComputableInPolyTime v input (encOption enc)) :
    ComputableInPolyTime (fun x ↦ (v x).isNone) input encBool := by
  have h := comp₁ bool_not (optionIsSome hv)
  simpa only [Option.not_isSome] using h

/-! ### Small list operations -/

@[fun_prop]
theorem zeroVec_polytime : ComputableInPolyTime zeroVec encUnary encQVec := by
  unfold zeroVec
  fun_prop

@[fun_prop]
theorem chartVecs_polytime : ComputableInPolyTime chartVecs encChart (encList encQVec) := by
  unfold chartVecs
  refine optionElimWithInput id' (const []) ?_
  have h1 : ComputableInPolyTime (fun p : Option LinAlg.ChartData × LinAlg.ChartData ↦ p.2.1)
      (encPair encChart (encPair encQVec (encPair (encList encQVec) (encList encUnary))))
      encQVec := (fst _ _).comp (snd _ _)
  have h2 : ComputableInPolyTime
      (fun p : Option LinAlg.ChartData × LinAlg.ChartData ↦ p.2.2.1)
      (encPair encChart (encPair encQVec (encPair (encList encQVec) (encList encUnary))))
      (encList encQVec) := (fst _ _).comp ((snd _ _).comp (snd _ _))
  exact h1.cons' h2

theorem sparseCoeff_polytime :
    ComputableInPolyTime (fun p : List (ℕ × ℚ) × ℕ ↦ sparseCoeff p.1 p.2)
      (encPair (encList (encPair encNat encQ)) encNat) encQ := by
  unfold sparseCoeff
  fun_prop

@[fun_prop]
theorem sparseCoeff_polytime' {l : α → List (ℕ × ℚ)} {e : α → ℕ}
    (hl : ComputableInPolyTime l input (encList (encPair encNat encQ)))
    (he : ComputableInPolyTime e input encNat) :
    ComputableInPolyTime (fun x ↦ sparseCoeff (l x) (e x)) input encQ := by
  have h := comp₂ sparseCoeff_polytime hl he
  exact h

end Turnpike.SpanM.Impl
