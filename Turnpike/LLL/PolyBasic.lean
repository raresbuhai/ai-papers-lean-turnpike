module

public import Turnpike.LLL.Algorithm
public import Background.Arith.API
public import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time certificates for the straight-line parts

Plain composition rules for the integer and rational operations the program uses (registered
with `fun_prop` only locally, in the files of this folder that need them), and certificates for
every operation of `Turnpike.LLL.Impl` that has no loop of its own: Gram matrices, the integer
minors (cslib-frontier's `Cslib.Circuits.Rational.detRows`), one rounding step, size reduction
from given coefficients, the Lovász test, swaps, the bound check, the input scaling and the output
lengths. For each operation `op` there is a certificate `op_polytime` of the
uncurried operation and a `fun_prop` rule `op'` for computed arguments.
-/

@[expose] public section

open Background

namespace Turnpike.LLL.Impl

open Cslib Cslib.Circuits Turing.MultiTapeTM

variable {α : Type} {input : α ↪ List Bool}

/-! ### Plain rules for integer and rational operations -/

theorem intLt' {l r : α → ℤ} (hl : ComputableInPolyTime l input encIntBin)
    (hr : ComputableInPolyTime r input encIntBin) :
    ComputableInPolyTime (fun a ↦ decide (l a < r a)) input encBool := by
  have h := ComputableInPolyTime.intBin_lt.comp (hl.prod hr)
  exact h

theorem intLe' {l r : α → ℤ} (hl : ComputableInPolyTime l input encIntBin)
    (hr : ComputableInPolyTime r input encIntBin) :
    ComputableInPolyTime (fun a ↦ decide (l a ≤ r a)) input encBool := by
  have h := ComputableInPolyTime.intBin_le.comp (hl.prod hr)
  exact h

theorem intAdd' {l r : α → ℤ} (hl : ComputableInPolyTime l input encIntBin)
    (hr : ComputableInPolyTime r input encIntBin) :
    ComputableInPolyTime (fun a ↦ l a + r a) input encIntBin := by
  have h := ComputableInPolyTime.intBin_add.comp (hl.prod hr)
  exact h

theorem intSub' {l r : α → ℤ} (hl : ComputableInPolyTime l input encIntBin)
    (hr : ComputableInPolyTime r input encIntBin) :
    ComputableInPolyTime (fun a ↦ l a - r a) input encIntBin := by
  have h := ComputableInPolyTime.intBin_sub.comp (hl.prod hr)
  exact h

theorem intNeg' {l : α → ℤ} (hl : ComputableInPolyTime l input encIntBin) :
    ComputableInPolyTime (fun a ↦ -l a) input encIntBin := by
  have h := ComputableInPolyTime.intBin_neg.comp hl
  exact h

theorem intPow' {l : α → ℤ} {k : α → ℕ} (hl : ComputableInPolyTime l input encIntBin)
    (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a ↦ l a ^ k a) input encIntBin := by
  have h := ComputableInPolyTime.intBin_pow.comp (hl.prod hk)
  exact h

theorem ratAdd' {l r : α → ℚ} (hl : ComputableInPolyTime l input encQ)
    (hr : ComputableInPolyTime r input encQ) :
    ComputableInPolyTime (fun a ↦ l a + r a) input encQ := by
  have h := ComputableInPolyTime.rat_add.comp (hl.prod hr)
  exact h

theorem ratMul' {l r : α → ℚ} (hl : ComputableInPolyTime l input encQ)
    (hr : ComputableInPolyTime r input encQ) :
    ComputableInPolyTime (fun a ↦ l a * r a) input encQ := by
  have h := ComputableInPolyTime.rat_mul.comp (hl.prod hr)
  exact h

theorem ratDiv' {l r : α → ℚ} (hl : ComputableInPolyTime l input encQ)
    (hr : ComputableInPolyTime r input encQ) :
    ComputableInPolyTime (fun a ↦ l a / r a) input encQ := by
  have h := ComputableInPolyTime.rat_div.comp (hl.prod hr)
  exact h

theorem ratFloor' {l : α → ℚ} (hl : ComputableInPolyTime l input encQ) :
    ComputableInPolyTime (fun a ↦ ⌊l a⌋) input encIntBin := by
  have h := ComputableInPolyTime.rat_floor.comp hl
  exact h

theorem ratOfInt' {l : α → ℤ} (hl : ComputableInPolyTime l input encIntBin) :
    ComputableInPolyTime (fun a ↦ (l a : ℚ)) input encQ := by
  have h := ComputableInPolyTime.rat_ofInt.comp hl
  exact h

theorem ratNum' {l : α → ℚ} (hl : ComputableInPolyTime l input encQ) :
    ComputableInPolyTime (fun a ↦ (l a).num) input encIntBin := by
  have h := ComputableInPolyTime.rat_num.comp hl
  exact h

theorem ratDen' {l : α → ℚ} (hl : ComputableInPolyTime l input encQ) :
    ComputableInPolyTime (fun a ↦ (l a).den) input encNat := by
  have h := ComputableInPolyTime.rat_den.comp hl
  exact h

theorem natToInt' {l : α → ℕ} (hl : ComputableInPolyTime l input encNat) :
    ComputableInPolyTime (fun a ↦ (l a : ℤ)) input encIntBin := by
  have h := ComputableInPolyTime.intBin_natCast.comp hl
  exact h

theorem intProd' {l : α → List ℤ}
    (hl : ComputableInPolyTime l input (encList encIntBin)) :
    ComputableInPolyTime (fun a ↦ (l a).prod) input encIntBin := by
  have h := ComputableInPolyTime.intBin_prod.comp hl
  exact h

attribute [local fun_prop] intLt' intLe' intAdd' intSub' intNeg' intPow' ratAdd' ratMul' ratDiv'
  ratFloor' ratOfInt' ratNum' ratDen' natToInt' intProd'

/-! ### Straight-line operations -/

theorem gram_polytime : ComputableInPolyTime (fun p : ℕ × ZMat × ZMat ↦ gram p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair encZMat encZMat)) encZMat := by
  unfold gram
  fun_prop

@[fun_prop] theorem gram' {d : α → ℕ} {H B : α → ZMat} (hd : ComputableInPolyTime d input encUnary)
    (hH : ComputableInPolyTime H input encZMat) (hB : ComputableInPolyTime B input encZMat) :
    ComputableInPolyTime (fun a ↦ gram (d a) (H a) (B a)) input encZMat :=
  gram_polytime.comp (g := fun a ↦ (d a, H a, B a)) (hd.prod (hH.prod hB))

theorem deltas_polytime : ComputableInPolyTime (fun p : ℕ × ZMat ↦ deltas p.1 p.2)
    (encPair encUnary encZMat) (encList encIntBin) := by
  unfold deltas
  fun_prop

@[fun_prop] theorem deltas' {d : α → ℕ} {A : α → ZMat} (hd : ComputableInPolyTime d input encUnary)
    (hA : ComputableInPolyTime A input encZMat) :
    ComputableInPolyTime (fun a ↦ deltas (d a) (A a)) input (encList encIntBin) :=
  deltas_polytime.comp (g := fun a ↦ (d a, A a)) (hd.prod hA)

theorem lams_polytime : ComputableInPolyTime (fun p : ℕ × ZMat ↦ lams p.1 p.2)
    (encPair encUnary encZMat) encZMat := by
  unfold lams
  fun_prop

@[fun_prop] theorem lams' {d : α → ℕ} {A : α → ZMat} (hd : ComputableInPolyTime d input encUnary)
    (hA : ComputableInPolyTime A input encZMat) :
    ComputableInPolyTime (fun a ↦ lams (d a) (A a)) input encZMat :=
  lams_polytime.comp (g := fun a ↦ (d a, A a)) (hd.prod hA)

theorem rnd_polytime : ComputableInPolyTime (fun p : ℤ × ℤ ↦ rnd p.1 p.2)
    (encPair encIntBin encIntBin) encIntBin := by
  unfold rnd
  fun_prop

@[fun_prop] theorem rnd' {l r : α → ℤ} (hl : ComputableInPolyTime l input encIntBin)
    (hr : ComputableInPolyTime r input encIntBin) :
    ComputableInPolyTime (fun a ↦ rnd (l a) (r a)) input encIntBin :=
  rnd_polytime.comp (g := fun a ↦ (l a, r a)) (hl.prod hr)

theorem coeffAt_polytime : ComputableInPolyTime
    (fun p : ((List ℤ × ZMat × ℕ) × List ℤ) × ℕ ↦ coeffAt p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2)
    (encPair (encPair (encPair (encList encIntBin) (encPair encZMat encUnary))
      (encList encIntBin)) encUnary) encIntBin := by
  unfold coeffAt
  fun_prop

theorem setAt_polytime : ComputableInPolyTime
    (fun p : ℕ × List ℤ × ℕ × ℤ ↦ setAt p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encPair encUnary (encPair (encList encIntBin) (encPair encUnary encIntBin)))
    (encList encIntBin) := by
  unfold setAt
  fun_prop

theorem coeffStep_polytime : ComputableInPolyTime
    (fun p : ((List ℤ × ZMat × ℕ) × List ℤ) × ℕ ↦ coeffStep p.1.1 p.1.2 p.2)
    (encPair (encPair (encPair (encList encIntBin) (encPair encZMat encUnary))
      (encList encIntBin)) encUnary) (encList encIntBin) := by
  have hj : ComputableInPolyTime
      (fun p : ((List ℤ × ZMat × ℕ) × List ℤ) × ℕ ↦ p.1.1.2.2 - 1 - p.2)
      (encPair (encPair (encPair (encList encIntBin) (encPair encZMat encUnary))
        (encList encIntBin)) encUnary) encUnary := by fun_prop
  have hc := coeffAt_polytime.comp
    (g := fun p : ((List ℤ × ZMat × ℕ) × List ℤ) × ℕ ↦ ((p.1.1, p.1.2), p.1.1.2.2 - 1 - p.2))
    ((ComputableInPolyTime.fst _ _).prod hj)
  have h := setAt_polytime.comp
    (g := fun p : ((List ℤ × ZMat × ℕ) × List ℤ) × ℕ ↦ (p.1.1.2.2, p.1.2, p.1.1.2.2 - 1 - p.2,
      coeffAt p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 (p.1.1.2.2 - 1 - p.2)))
    ((by fun_prop : ComputableInPolyTime
      (fun p : ((List ℤ × ZMat × ℕ) × List ℤ) × ℕ ↦ p.1.1.2.2) _ encUnary).prod
      ((by fun_prop : ComputableInPolyTime
        (fun p : ((List ℤ × ZMat × ℕ) × List ℤ) × ℕ ↦ p.1.2) _ (encList encIntBin)).prod
        (hj.prod hc)))
  exact h

theorem violates_polytime : ComputableInPolyTime
    (fun p : (List ℤ × ZMat) × ℕ ↦ violates p.1.1 p.1.2 p.2)
    (encPair (encPair (encList encIntBin) encZMat) encUnary) encBool := by
  unfold violates
  fun_prop

theorem violation_polytime : ComputableInPolyTime
    (fun p : ℕ × List ℤ × ZMat ↦ violation p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair (encList encIntBin) encZMat)) (encOption encUnary) := by
  unfold violation
  exact ComputableInPolyTime.findWithInput (encIn := encPair encUnary (encPair (encList encIntBin)
      encZMat)) (list := fun p : ℕ × List ℤ × ZMat ↦ List.range (p.1 - 1))
    (test := fun p k ↦ violates p.2.1 p.2.2 k) (by fun_prop)
    (violates_polytime.comp (g := fun q : (ℕ × List ℤ × ZMat) × ℕ ↦ ((q.1.2.1, q.1.2.2), q.2))
      (by fun_prop))

@[fun_prop] theorem violation' {d : α → ℕ} {Δ : α → List ℤ} {Λ : α → ZMat}
    (hd : ComputableInPolyTime d input encUnary)
    (hΔ : ComputableInPolyTime Δ input (encList encIntBin))
    (hΛ : ComputableInPolyTime Λ input encZMat) :
    ComputableInPolyTime (fun a ↦ violation (d a) (Δ a) (Λ a)) input (encOption encUnary) :=
  violation_polytime.comp (g := fun a ↦ (d a, Δ a, Λ a)) (hd.prod (hΔ.prod hΛ))

theorem swapCols_polytime : ComputableInPolyTime
    (fun p : ℕ × ZMat × ℕ ↦ swapCols p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair encZMat encUnary)) encZMat := by
  unfold swapCols
  fun_prop

@[fun_prop] theorem swapCols' {d : α → ℕ} {B : α → ZMat} {k : α → ℕ}
    (hd : ComputableInPolyTime d input encUnary) (hB : ComputableInPolyTime B input encZMat)
    (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a ↦ swapCols (d a) (B a) (k a)) input encZMat :=
  swapCols_polytime.comp (g := fun a ↦ (d a, B a, k a)) (hd.prod (hB.prod hk))

theorem bounded_polytime : ComputableInPolyTime (fun p : ℤ × ZMat ↦ bounded p.1 p.2)
    (encPair encIntBin encZMat) encBool := by
  unfold bounded
  fun_prop

@[fun_prop] theorem bounded' {M : α → ℤ} {B : α → ZMat}
    (hM : ComputableInPolyTime M input encIntBin) (hB : ComputableInPolyTime B input encZMat) :
    ComputableInPolyTime (fun a ↦ bounded (M a) (B a)) input encBool :=
  bounded_polytime.comp (g := fun a ↦ (M a, B a)) (hM.prod hB)

theorem reduce_polytime : ComputableInPolyTime (fun p : ℕ × ZMat × ZMat ↦ reduce p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair encZMat encZMat)) encZMat := by
  unfold reduce
  fun_prop

@[fun_prop] theorem reduce' {d : α → ℕ} {B C : α → ZMat}
    (hd : ComputableInPolyTime d input encUnary)
    (hB : ComputableInPolyTime B input encZMat) (hC : ComputableInPolyTime C input encZMat) :
    ComputableInPolyTime (fun a ↦ reduce (d a) (B a) (C a)) input encZMat :=
  reduce_polytime.comp (g := fun a ↦ (d a, B a, C a)) (hd.prod (hB.prod hC))

theorem ident_polytime : ComputableInPolyTime ident encUnary encZMat := by
  unfold ident
  fun_prop

theorem scale_polytime : ComputableInPolyTime (fun p : ℕ × QMat ↦ scale p.1 p.2)
    (encPair encUnary encQMat) encIntBin := by
  unfold scale entQ
  fun_prop

theorem intGram_polytime : ComputableInPolyTime
    (fun p : ℕ × QMat × ℤ ↦ intGram p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair encQMat encIntBin)) encZMat := by
  unfold intGram entQ
  fun_prop

theorem lengths_polytime : ComputableInPolyTime
    (fun p : ℕ × ZMat × ZMat × ℤ ↦ lengths p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encPair encUnary (encPair encZMat (encPair encZMat encIntBin))) encQVec := by
  unfold lengths
  fun_prop

end Turnpike.LLL.Impl
