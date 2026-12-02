module

public import Turnpike.Decode.Correct
public import Turnpike.Setup.PolyTime.Basic
public import Background.Arith.API
public import Background.Arith.Extra
public import CslibFrontier.Tactic.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

/-!
# Polynomial-time certificates: common pieces and the monomials

Certificates (`ComputableInPolyTime`, each with a `fun_prop` composition rule) for the
instance data (`candList`, `diam`, `hSparse`, `numPoints`, `sBound`), the small list operations of
the decoder, and the enumeration of the monomials.

The enumeration `monos d m` has `C(m + d, d)` entries, which is polynomial only because of the cap
`d ≤ sBound D` and `m ≤ sBound D + 1`: `2^{sBound D} ≤ 256 n^8`. The rule `monos_polytime'` asks
for a polynomial bound on `2^{m + d}`; the states of the loop have at most `2^{m + i}` entries
(`length_iterate_monoStep_le`, by the weights `2^r` of the remaining degrees `r`), each of size
`O(m + i)`.

Encodings: exponent vectors in unary (`encMono`), sites and exponents of `x` in binary, rationals
by `encQ`.
-/

@[expose] public section

open Background

namespace Turnpike.Decode.Impl

open Turing.MultiTapeTM ComputableInPolyTime Turnpike

/-! ### Encodings -/

/-- Exponent vectors. -/
abbrev encMono : List ℕ ↪ List Bool := encList encUnary

/-- Lists of exponent vectors. -/
abbrev encMonos : List (List ℕ) ↪ List Bool := encList encMono

/-- Keys of terms. -/
abbrev encKey : Key ↪ List Bool := encPair encMono (encList encNat)

/-- Terms. -/
abbrev encTerm : Term ↪ List Bool := encPair encKey encQ

/-- Lists of terms. -/
abbrev encRow : List Term ↪ List Bool := encList encTerm

/-- Lists of lists of terms. -/
abbrev encRows : List (List Term) ↪ List Bool := encList encRow

/-- Sparse polynomials. -/
abbrev encSp : List (ℕ × ℚ) ↪ List Bool := encList (encPair encNat encQ)

/-- Lists of sparse polynomials. -/
abbrev encW : List (List (ℕ × ℚ)) ↪ List Bool := encList encSp

/-- Instances. -/
abbrev encD : List ℕ ↪ List Bool := encList encNat

/-- The input of the decoder. -/
abbrev encIn : List ℕ × List (List (ℕ × ℚ)) ↪ List Bool := encPair encD encW

/-- Charts. -/
abbrev encChart : Option LinAlg.ChartData ↪ List Bool :=
  encOption (encPair encQVec (encPair (encList encQVec) (encList encUnary)))

variable {α : Type} {input : α ↪ List Bool}

/-! ### Composition with beta-reduced results -/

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

theorem comp₅ {β γ ε ζ η δ : Type} {eB : β ↪ List Bool} {eC : γ ↪ List Bool}
    {eE : ε ↪ List Bool} {eZ : ζ ↪ List Bool} {eH : η ↪ List Bool} {eD : δ ↪ List Bool}
    {f : β × γ × ε × ζ × η → δ} {g : α → β} {h : α → γ} {k : α → ε} {l : α → ζ} {m : α → η}
    (hf : ComputableInPolyTime f (encPair eB (encPair eC (encPair eE (encPair eZ eH)))) eD)
    (hg : ComputableInPolyTime g input eB) (hh : ComputableInPolyTime h input eC)
    (hk : ComputableInPolyTime k input eE) (hl : ComputableInPolyTime l input eZ)
    (hm : ComputableInPolyTime m input eH) :
    ComputableInPolyTime (fun x ↦ f (g x, h x, k x, l x, m x)) input eD :=
  hf.comp (hg.prod (hh.prod (hk.prod (hl.prod hm))))

/-! ### Lists -/

/-- Lookup in a computed list at a computed unary index. -/
@[fun_prop]
theorem getD_polytime' {β : Type} {enc : β ↪ List Bool} {l : α → List β} {i : α → ℕ} (d : β)
    (hl : ComputableInPolyTime l input (encList enc))
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun x ↦ (l x).getD (i x) d) input enc := by
  have h := comp₂ (listGetD (encA := enc) (encL := encList enc) d) hl hi
  exact h

/-! ### Instance data -/

@[fun_prop]
theorem candList_polytime' {D : α → List ℕ} (hD : ComputableInPolyTime D input encD) :
    ComputableInPolyTime (fun x ↦ candList (D x)) input (encList encNat) :=
  Setup.candList_polytime.comp hD

@[fun_prop]
theorem diam_polytime' {D : α → List ℕ} (hD : ComputableInPolyTime D input encD) :
    ComputableInPolyTime (fun x ↦ diam (D x)) input encNat :=
  Setup.diam_polytime.comp hD

@[fun_prop]
theorem hSparse_polytime' {D : α → List ℕ} (hD : ComputableInPolyTime D input encD) :
    ComputableInPolyTime (fun x ↦ hSparse (D x)) input (encList (encPair encNat encIntBin)) :=
  Setup.hSparse_polytime.comp hD

@[fun_prop]
theorem numPoints_polytime' {D : α → List ℕ} (hD : ComputableInPolyTime D input encD) :
    ComputableInPolyTime (fun x ↦ numPoints (D x)) input encUnary :=
  numPoints_polytime.comp hD

@[fun_prop]
theorem sBound_polytime' {D : α → List ℕ} (hD : ComputableInPolyTime D input encD) :
    ComputableInPolyTime (fun x ↦ sBound (D x)) input encUnary :=
  sBound_polytime.comp hD

/-! ### Small list operations -/

@[fun_prop]
theorem tAdd_polytime' {β γ : α → List ℕ} (hβ : ComputableInPolyTime β input encMono)
    (hγ : ComputableInPolyTime γ input encMono) :
    ComputableInPolyTime (fun x ↦ tAdd (β x) (γ x)) input encMono := by
  have h : ComputableInPolyTime (fun p : List ℕ × List ℕ ↦ tAdd p.1 p.2)
      (encPair encMono encMono) encMono := by
    unfold tAdd
    fun_prop
  exact comp₂ h hβ hγ

@[fun_prop]
theorem zeroVec_polytime' {d : α → ℕ} (hd : ComputableInPolyTime d input encUnary) :
    ComputableInPolyTime (fun x ↦ zeroVec (d x)) input encMono := by
  have h : ComputableInPolyTime zeroVec encUnary encMono := by
    unfold zeroVec
    fun_prop
  exact comp₁ h hd

@[fun_prop]
theorem unitVec_polytime' {d l : α → ℕ} (hd : ComputableInPolyTime d input encUnary)
    (hl : ComputableInPolyTime l input encUnary) :
    ComputableInPolyTime (fun x ↦ unitVec (d x) (l x)) input encMono := by
  have h : ComputableInPolyTime (fun p : ℕ × ℕ ↦ unitVec p.1 p.2)
      (encPair encUnary encUnary) encMono := by
    unfold unitVec
    fun_prop
  exact comp₂ h hd hl

@[fun_prop]
theorem pKey_polytime' {i j : α → ℕ} (hi : ComputableInPolyTime i input encNat)
    (hj : ComputableInPolyTime j input encNat) :
    ComputableInPolyTime (fun x ↦ pKey (i x) (j x)) input (encList encNat) := by
  have h : ComputableInPolyTime (fun p : ℕ × ℕ ↦ pKey p.1 p.2)
      (encPair encNat encNat) (encList encNat) := by
    unfold pKey
    fun_prop
  exact comp₂ h hi hj

@[fun_prop]
theorem incr_polytime' {d l : α → ℕ} {β : α → List ℕ} (hd : ComputableInPolyTime d input encUnary)
    (hβ : ComputableInPolyTime β input encMono)
    (hl : ComputableInPolyTime l input encUnary) :
    ComputableInPolyTime (fun x ↦ incr (d x) (β x) (l x)) input encMono := by
  unfold incr
  fun_prop

@[fun_prop]
theorem pairs_polytime' {D : α → List ℕ} (hD : ComputableInPolyTime D input encD) :
    ComputableInPolyTime (fun x ↦ pairs (D x)) input (encList (encPair encNat encNat)) := by
  have h : ComputableInPolyTime pairs encD (encList (encPair encNat encNat)) := by
    unfold pairs
    fun_prop
  exact comp₁ h hD

@[fun_prop]
theorem wExps_polytime' {W : α → List (List (ℕ × ℚ))} (hW : ComputableInPolyTime W input encW) :
    ComputableInPolyTime (fun x ↦ wExps (W x)) input (encList encNat) := by
  have h : ComputableInPolyTime wExps encW (encList encNat) := by
    unfold wExps dd
    polytime
  exact comp₁ h hW

@[fun_prop]
theorem kG_polytime' {D : α → List ℕ} (hD : ComputableInPolyTime D input encD) :
    ComputableInPolyTime (fun x ↦ kG (D x)) input (encList encNat) := by
  have h1 : ComputableInPolyTime (fun D ↦ (pairs D).map (fun ij ↦ ij.1 + (diam D - ij.2)) ++
      (hSparse D).map Prod.fst) encD (encList encNat) := by
    fun_prop
  have h : ComputableInPolyTime kG encD (encList encNat) := by
    unfold kG dd
    have := h1
    polytime
  exact comp₁ h hD

@[fun_prop]
theorem kF_polytime' {D : α → List ℕ} {W : α → List (List (ℕ × ℚ))}
    (hD : ComputableInPolyTime D input encD) (hW : ComputableInPolyTime W input encW) :
    ComputableInPolyTime (fun x ↦ kF (D x) (W x)) input (encList encNat) := by
  have h1 : ComputableInPolyTime (fun p : List ℕ × List (List (ℕ × ℚ)) ↦
      ((hSparse p.1).map Prod.fst ++ wExps p.2).flatMap fun m ↦ (candList p.1).map (m + ·))
      (encPair encD encW) (encList encNat) := by
    fun_prop
  have h : ComputableInPolyTime (fun p : List ℕ × List (List (ℕ × ℚ)) ↦ kF p.1 p.2)
      (encPair encD encW) (encList encNat) := by
    unfold kF dd
    have := h1
    polytime
  exact comp₂ h hD hW

@[fun_prop]
theorem hCoef_polytime' {D : α → List ℕ} {k : α → ℕ} (hD : ComputableInPolyTime D input encD)
    (hk : ComputableInPolyTime k input encNat) :
    ComputableInPolyTime (fun x ↦ hCoef (D x) (k x)) input encQ := by
  have h : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ hCoef p.1 p.2)
      (encPair encD encNat) encQ := by
    unfold hCoef sparseCoeff
    fun_prop
  exact comp₂ h hD hk

@[fun_prop]
theorem sparseCoeff_polytime' {l : α → List (ℕ × ℚ)} {e : α → ℕ}
    (hl : ComputableInPolyTime l input encSp)
    (he : ComputableInPolyTime e input encNat) :
    ComputableInPolyTime (fun x ↦ sparseCoeff (l x) (e x)) input encQ := by
  have h : ComputableInPolyTime (fun p : List (ℕ × ℚ) × ℕ ↦ sparseCoeff p.1 p.2)
      (encPair encSp encNat) encQ := by
    unfold sparseCoeff
    fun_prop
  exact comp₂ h hl he

@[fun_prop]
theorem coefAt_polytime' {g : α → List Term} {κ : α → Key}
    (hg : ComputableInPolyTime g input encRow)
    (hκ : ComputableInPolyTime κ input encKey) :
    ComputableInPolyTime (fun x ↦ coefAt (g x) (κ x)) input encQ := by
  have h : ComputableInPolyTime (fun p : List Term × Key ↦ coefAt p.1 p.2)
      (encPair encRow encKey) encQ := by
    unfold coefAt
    fun_prop
  exact comp₂ h hg hκ

end Turnpike.Decode.Impl
