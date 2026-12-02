module

public import Background.Ellipsoid.Defs
public import Background.Arith.API
public import CslibFrontier.Tactic.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt

/-!
# Polynomial-time certificates for one round

Certificates (`Turing.MultiTapeTM.ComputableInPolyTime`) for every list computation of a round,
each as a `fun_prop` composition rule, and for the round itself (`step_polytime`), jointly in the
instance and the state, for an oracle that is polynomial-time jointly in the instance and
the query. Dimensions, grid exponents and indices are unary; integers are signed binary;
rationals use `Background.encQ`. The rational constants and the helper functions of
`Background/Ellipsoid/Defs.lean` are certified separately and then used as atoms, which keeps the
`fun_prop` searches small.
-/

@[expose] public section

namespace Background.Ellipsoid.Impl

open Turing.MultiTapeTM ComputableInPolyTime

attribute [local fun_prop] Background.Arith.int_toNat'

/-- The encoding of a state. -/
abbrev encState : State ↪ List Bool :=
  encPair (encList encIntBin) (encPair (encList (encList encIntBin)) (encOption encBool))

variable {β : Type} {enc : β ↪ List Bool}

/-! ### Lookups -/

@[fun_prop]
theorem getD_rat' {l : β → List ℚ} {i : β → ℕ}
    (hl : ComputableInPolyTime l enc (encList encQ))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a ↦ (l a).getD (i a) 0) enc encQ := by
  have := (listGetD (encA := encQ) (encL := encList encQ) (0 : ℚ)).comp (hl.prod hi)
  exact this

@[fun_prop]
theorem getD_int' {l : β → List ℤ} {i : β → ℕ}
    (hl : ComputableInPolyTime l enc (encList encIntBin))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a ↦ (l a).getD (i a) 0) enc encIntBin := by
  have := (listGetD (encA := encIntBin) (encL := encList encIntBin) (0 : ℤ)).comp (hl.prod hi)
  exact this

@[fun_prop]
theorem entry' {M : β → List (List ℤ)} {i j : β → ℕ}
    (hM : ComputableInPolyTime M enc (encList (encList encIntBin)))
    (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a ↦ entry (M a) (i a) (j a)) enc encIntBin := by
  have h1 := (listGetD (encA := encList encIntBin) (encL := encList (encList encIntBin))
    ([] : List ℤ)).comp (hM.prod hi)
  have h2 := getD_int' h1 hj
  exact h2

/-! ### Constants -/

theorem infl_polytime : ComputableInPolyTime infl encUnary encQ := by
  unfold infl eps
  fun_prop

theorem cutK_polytime : ComputableInPolyTime cutK encUnary encQ := by
  unfold cutK
  fun_prop

theorem cutB_polytime : ComputableInPolyTime cutB encUnary encQ := by
  unfold cutB
  fun_prop

theorem shift_polytime : ComputableInPolyTime shift encUnary encQ := by
  unfold shift
  fun_prop

@[fun_prop]
theorem infl' {d : β → ℕ} (hd : ComputableInPolyTime d enc encUnary) :
    ComputableInPolyTime (fun a ↦ infl (d a)) enc encQ := by
  have := infl_polytime.comp hd
  exact this

@[fun_prop]
theorem cutK' {d : β → ℕ} (hd : ComputableInPolyTime d enc encUnary) :
    ComputableInPolyTime (fun a ↦ cutK (d a)) enc encQ := by
  have := cutK_polytime.comp hd
  exact this

@[fun_prop]
theorem cutB' {d : β → ℕ} (hd : ComputableInPolyTime d enc encUnary) :
    ComputableInPolyTime (fun a ↦ cutB (d a)) enc encQ := by
  have := cutB_polytime.comp hd
  exact this

@[fun_prop]
theorem shift' {d : β → ℕ} (hd : ComputableInPolyTime d enc encUnary) :
    ComputableInPolyTime (fun a ↦ shift (d a)) enc encQ := by
  have := shift_polytime.comp hd
  exact this

/-! ### Entries -/

theorem toGrid_polytime : ComputableInPolyTime (fun x : ℕ × ℚ ↦ toGrid x.1 x.2)
    (encPair encUnary encQ) encIntBin := by
  unfold toGrid
  fun_prop

@[fun_prop]
theorem toGrid' {p : β → ℕ} {x : β → ℚ} (hp : ComputableInPolyTime p enc encUnary)
    (hx : ComputableInPolyTime x enc encQ) :
    ComputableInPolyTime (fun a ↦ toGrid (p a) (x a)) enc encIntBin := by
  have := toGrid_polytime.comp (hp.prod hx)
  exact this

theorem diagGrid_polytime : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ ↦ diagGrid x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encUnary)) encIntBin := by
  unfold diagGrid
  fun_prop

@[fun_prop]
theorem diagGrid' {d i j : β → ℕ} (hd : ComputableInPolyTime d enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a ↦ diagGrid (d a) (i a) (j a)) enc encIntBin := by
  have := diagGrid_polytime.comp (hd.prod (hi.prod hj))
  exact this

@[fun_prop]
theorem movedCoord' {d p i : β → ℕ} {z : β → List ℤ} {w : β → List ℚ} {r : β → ℚ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hp : ComputableInPolyTime p enc encUnary)
    (hz : ComputableInPolyTime z enc (encList encIntBin))
    (hw : ComputableInPolyTime w enc (encList encQ))
    (hr : ComputableInPolyTime r enc encQ)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a ↦ movedCoord (d a) (p a) (z a) (w a) (r a) (i a)) enc
      encQ := by
  unfold movedCoord
  fun_prop

@[fun_prop]
theorem cutEntry' {d p i j : β → ℕ} {M : β → List (List ℤ)} {w : β → List ℚ} {γ : β → ℚ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hp : ComputableInPolyTime p enc encUnary)
    (hM : ComputableInPolyTime M enc (encList (encList encIntBin)))
    (hw : ComputableInPolyTime w enc (encList encQ))
    (hγ : ComputableInPolyTime γ enc encQ)
    (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a ↦ cutEntry (d a) (p a) (M a) (w a) (γ a) (i a) (j a)) enc
      encQ := by
  unfold cutEntry
  have h1 : ComputableInPolyTime
      (fun a ↦ infl (d a) * cutK (d a) * ((entry (M a) (i a) (j a) : ℚ) / 2 ^ p a)) enc encQ := by
    fun_prop
  have h2 : ComputableInPolyTime
      (fun a ↦ infl (d a) * cutK (d a) * (cutB (d a) * ((w a).getD (i a) 0 *
        (w a).getD (j a) 0) / γ a)) enc encQ := by
    fun_prop
  have h3 := rat_sub' h1 h2
  refine h3.of_enc_eq fun a ↦ ?_
  congr 1
  ring

/-! ### The vectors and matrices of a round -/

@[fun_prop]
theorem center' {d p : β → ℕ} {z : β → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hp : ComputableInPolyTime p enc encUnary)
    (hz : ComputableInPolyTime z enc (encList encIntBin)) :
    ComputableInPolyTime (fun a ↦ center (d a) (p a) (z a)) enc (encList encQ) := by
  unfold center
  fun_prop

@[fun_prop]
theorem mulVecG' {d p : β → ℕ} {M : β → List (List ℤ)} {g : β → List ℚ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hp : ComputableInPolyTime p enc encUnary)
    (hM : ComputableInPolyTime M enc (encList (encList encIntBin)))
    (hg : ComputableInPolyTime g enc (encList encQ)) :
    ComputableInPolyTime (fun a ↦ mulVecG (d a) (p a) (M a) (g a)) enc (encList encQ) := by
  unfold mulVecG
  fun_prop

@[fun_prop]
theorem dotQ' {d : β → ℕ} {u v : β → List ℚ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hu : ComputableInPolyTime u enc (encList encQ))
    (hv : ComputableInPolyTime v enc (encList encQ)) :
    ComputableInPolyTime (fun a ↦ dotQ (d a) (u a) (v a)) enc encQ := by
  unfold dotQ
  fun_prop

theorem sqrtApprox_polytime : ComputableInPolyTime (fun x : ℕ × ℚ ↦ sqrtApprox x.1 x.2)
    (encPair encUnary encQ) encQ := by
  unfold sqrtApprox
  have hN : ComputableInPolyTime (fun x : ℕ × ℚ ↦ x.2.num.toNat * x.2.den * 4 ^ x.1)
      (encPair encUnary encQ) encNat := by
    fun_prop
  have hs := ComputableInPolyTime.binary_sqrt.comp hN
  fun_prop

@[fun_prop]
theorem sqrtApprox' {k : β → ℕ} {γ : β → ℚ} (hk : ComputableInPolyTime k enc encUnary)
    (hγ : ComputableInPolyTime γ enc encQ) :
    ComputableInPolyTime (fun a ↦ sqrtApprox (k a) (γ a)) enc encQ := by
  have := sqrtApprox_polytime.comp (hk.prod hγ)
  exact this

@[fun_prop]
theorem newCenter' {d p : β → ℕ} {z : β → List ℤ} {w : β → List ℚ} {r : β → ℚ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hp : ComputableInPolyTime p enc encUnary)
    (hz : ComputableInPolyTime z enc (encList encIntBin))
    (hw : ComputableInPolyTime w enc (encList encQ))
    (hr : ComputableInPolyTime r enc encQ) :
    ComputableInPolyTime (fun a ↦ newCenter (d a) (p a) (z a) (w a) (r a)) enc
      (encList encIntBin) := by
  unfold newCenter
  fun_prop

@[fun_prop]
theorem newMat' {d p : β → ℕ} {M : β → List (List ℤ)} {w : β → List ℚ} {γ : β → ℚ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hp : ComputableInPolyTime p enc encUnary)
    (hM : ComputableInPolyTime M enc (encList (encList encIntBin)))
    (hw : ComputableInPolyTime w enc (encList encQ))
    (hγ : ComputableInPolyTime γ enc encQ) :
    ComputableInPolyTime (fun a ↦ newMat (d a) (p a) (M a) (w a) (γ a)) enc
      (encList (encList encIntBin)) := by
  unfold newMat
  fun_prop

/-! ### A round -/

@[fun_prop]
theorem update' {d p k : β → ℕ} {z : β → List ℤ} {M : β → List (List ℤ)} {g : β → List ℚ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hp : ComputableInPolyTime p enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hz : ComputableInPolyTime z enc (encList encIntBin))
    (hM : ComputableInPolyTime M enc (encList (encList encIntBin)))
    (hg : ComputableInPolyTime g enc (encList encQ)) :
    ComputableInPolyTime (fun a ↦ update (d a) (p a) (k a) (z a) (M a) (g a)) enc
      encState := by
  unfold update
  fun_prop

/-- **A round** is polynomial-time, jointly in the instance and the state, for an oracle that is
polynomial-time jointly in the instance and the query. -/
theorem step_polytime {d p k : β → ℕ} {O : β → QVec → Option (Option QVec)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hp : ComputableInPolyTime p enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hO : ComputableInPolyTime (fun q : β × QVec ↦ O q.1 q.2) (encPair enc encQVec)
      (encOption (encOption encQVec))) :
    ComputableInPolyTime (fun q : β × State ↦ step (d q.1) (p q.1) (k q.1) (O q.1) q.2)
      (encPair enc encState) encState := by
  have hc : ComputableInPolyTime (fun q : β × State ↦ center (d q.1) (p q.1) q.2.1)
      (encPair enc encState) (encList encQ) := by fun_prop
  have hOc : ComputableInPolyTime
      (fun q : β × State ↦ O q.1 (center (d q.1) (p q.1) q.2.1)) (encPair enc encState)
      (encOption (encOption encQVec)) := by
    have := hO.comp ((fst enc encState).prod hc)
    exact this
  unfold step
  fun_prop

/-! ### Parameters, initial state and answer -/

@[fun_prop]
theorem radExp' {R : β → ℚ} (hR : ComputableInPolyTime R enc encQ) :
    ComputableInPolyTime (fun a ↦ radExp (R a)) enc encUnary := by
  unfold radExp
  have h1 : ComputableInPolyTime (fun a ↦ (R a).num.natAbs) enc encNat := by fun_prop
  have := ComputableInPolyTime.binary_size.comp h1
  exact this

@[fun_prop]
theorem invExp' {ρ : β → ℚ} (hρ : ComputableInPolyTime ρ enc encQ) :
    ComputableInPolyTime (fun a ↦ invExp (ρ a)) enc encUnary := by
  unfold invExp
  have h1 : ComputableInPolyTime (fun a ↦ (ρ a).den) enc encNat := by fun_prop
  have := ComputableInPolyTime.binary_size.comp h1
  exact this

@[fun_prop]
theorem gridExp' {d : β → ℕ} {ρ : β → ℚ} (hd : ComputableInPolyTime d enc encUnary)
    (hρ : ComputableInPolyTime ρ enc encQ) :
    ComputableInPolyTime (fun a ↦ gridExp (d a) (ρ a)) enc encUnary := by
  unfold gridExp
  fun_prop

@[fun_prop]
theorem sqrtExp' {d : β → ℕ} (hd : ComputableInPolyTime d enc encUnary) :
    ComputableInPolyTime (fun a ↦ sqrtExp (d a)) enc encUnary := by
  unfold sqrtExp
  fun_prop

@[fun_prop]
theorem steps' {d : β → ℕ} {R ρ : β → ℚ} (hd : ComputableInPolyTime d enc encUnary)
    (hR : ComputableInPolyTime R enc encQ) (hρ : ComputableInPolyTime ρ enc encQ) :
    ComputableInPolyTime (fun a ↦ steps (d a) (R a) (ρ a)) enc encUnary := by
  unfold steps
  fun_prop

@[fun_prop]
theorem init' {d : β → ℕ} {R ρ : β → ℚ} (hd : ComputableInPolyTime d enc encUnary)
    (hR : ComputableInPolyTime R enc encQ) (hρ : ComputableInPolyTime ρ enc encQ) :
    ComputableInPolyTime (fun a ↦ init (d a) (R a) (ρ a)) enc encState := by
  unfold init
  fun_prop

theorem finish_polytime : ComputableInPolyTime (fun x : ℕ × ℕ × State ↦ finish x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encState)) (encOption encQVec) := by
  unfold finish
  fun_prop

end Background.Ellipsoid.Impl
