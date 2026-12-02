module

public import Background.Arith.Data
public import Background.Arith.Main
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import Mathlib.Algebra.Order.Round

/-!
# Polynomial-time arithmetic on rationals: interface

Certificates for Lean's rational arithmetic on the lowest-terms encoding `Background.encQ`, in
cslib-frontier's style (compare `PolyTime/Int/Binary.lean`): for each operation `op`, a
certificate `rat_op` of the uncurried operation and a `fun_prop` composition rule `rat_op'`, so
that `fun_prop` and `polytime` certify programs written with these operations.

Sizes need no bookkeeping: the encoding of a rational in lowest terms is no longer than that of any
fraction equal to it.

The proofs are in `Background/Arith/Main.lean` (namespace `Background.Arith`). Further certificates
(dot products, sums of mapped lists, products, `max`/`min`, `List.ofFn`) are in
`Background/Arith/Extra.lean`.
-/

@[expose] public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

open Background

/-- Addition. -/
@[fun_prop]
theorem rat_add : ComputableInPolyTime (fun p : ℚ × ℚ ↦ p.1 + p.2)
    (encPair encQ encQ) encQ :=
  _root_.Background.Arith.rat_add

/-- Addition of computed rationals. -/
@[fun_prop]
theorem rat_add' {α : Type} {input : α ↪ List Bool} {left right : α → ℚ}
    (hleft : ComputableInPolyTime left input encQ)
    (hright : ComputableInPolyTime right input encQ) :
    ComputableInPolyTime (fun a ↦ left a + right a) input encQ :=
  _root_.Background.Arith.rat_add' hleft hright

/-- Subtraction. -/
@[fun_prop]
theorem rat_sub : ComputableInPolyTime (fun p : ℚ × ℚ ↦ p.1 - p.2)
    (encPair encQ encQ) encQ :=
  _root_.Background.Arith.rat_sub

/-- Subtraction of computed rationals. -/
@[fun_prop]
theorem rat_sub' {α : Type} {input : α ↪ List Bool} {left right : α → ℚ}
    (hleft : ComputableInPolyTime left input encQ)
    (hright : ComputableInPolyTime right input encQ) :
    ComputableInPolyTime (fun a ↦ left a - right a) input encQ :=
  _root_.Background.Arith.rat_sub' hleft hright

/-- Multiplication. -/
@[fun_prop]
theorem rat_mul : ComputableInPolyTime (fun p : ℚ × ℚ ↦ p.1 * p.2)
    (encPair encQ encQ) encQ :=
  _root_.Background.Arith.rat_mul

/-- Multiplication of computed rationals. -/
@[fun_prop]
theorem rat_mul' {α : Type} {input : α ↪ List Bool} {left right : α → ℚ}
    (hleft : ComputableInPolyTime left input encQ)
    (hright : ComputableInPolyTime right input encQ) :
    ComputableInPolyTime (fun a ↦ left a * right a) input encQ :=
  _root_.Background.Arith.rat_mul' hleft hright

/-- Division (`q / 0 = 0`). -/
@[fun_prop]
theorem rat_div : ComputableInPolyTime (fun p : ℚ × ℚ ↦ p.1 / p.2)
    (encPair encQ encQ) encQ :=
  _root_.Background.Arith.rat_div

/-- Division (`q / 0 = 0`) of computed rationals. -/
@[fun_prop]
theorem rat_div' {α : Type} {input : α ↪ List Bool} {left right : α → ℚ}
    (hleft : ComputableInPolyTime left input encQ)
    (hright : ComputableInPolyTime right input encQ) :
    ComputableInPolyTime (fun a ↦ left a / right a) input encQ :=
  _root_.Background.Arith.rat_div' hleft hright

/-- Strict comparison. -/
@[fun_prop]
theorem rat_lt : ComputableInPolyTime (fun p : ℚ × ℚ ↦ decide (p.1 < p.2))
    (encPair encQ encQ) encBool :=
  _root_.Background.Arith.rat_lt

/-- Strict comparison of computed rationals. -/
@[fun_prop]
theorem rat_lt' {α : Type} {input : α ↪ List Bool} {left right : α → ℚ}
    (hleft : ComputableInPolyTime left input encQ)
    (hright : ComputableInPolyTime right input encQ) :
    ComputableInPolyTime (fun a ↦ decide (left a < right a)) input encBool :=
  _root_.Background.Arith.rat_lt' hleft hright

/-- Comparison. -/
@[fun_prop]
theorem rat_le : ComputableInPolyTime (fun p : ℚ × ℚ ↦ decide (p.1 ≤ p.2))
    (encPair encQ encQ) encBool :=
  _root_.Background.Arith.rat_le

/-- Comparison of computed rationals. -/
@[fun_prop]
theorem rat_le' {α : Type} {input : α ↪ List Bool} {left right : α → ℚ}
    (hleft : ComputableInPolyTime left input encQ)
    (hright : ComputableInPolyTime right input encQ) :
    ComputableInPolyTime (fun a ↦ decide (left a ≤ right a)) input encBool :=
  _root_.Background.Arith.rat_le' hleft hright

/-- Equality test. -/
@[fun_prop]
theorem rat_beq : ComputableInPolyTime (fun p : ℚ × ℚ ↦ decide (p.1 = p.2))
    (encPair encQ encQ) encBool :=
  _root_.Background.Arith.rat_beq

/-- Equality test of computed rationals. -/
@[fun_prop]
theorem rat_beq' {α : Type} {input : α ↪ List Bool} {left right : α → ℚ}
    (hleft : ComputableInPolyTime left input encQ)
    (hright : ComputableInPolyTime right input encQ) :
    ComputableInPolyTime (fun a ↦ decide (left a = right a)) input encBool :=
  _root_.Background.Arith.rat_beq' hleft hright

/-- Negation. -/
@[fun_prop]
theorem rat_neg : ComputableInPolyTime (fun q : ℚ ↦ -q) encQ encQ :=
  _root_.Background.Arith.rat_neg

/-- Negation, of a computed argument. -/
@[fun_prop]
theorem rat_neg' {α : Type} {input : α ↪ List Bool} {arg : α → ℚ}
    (harg : ComputableInPolyTime arg input encQ) :
    ComputableInPolyTime (fun a ↦ -(arg a)) input encQ :=
  _root_.Background.Arith.rat_neg' harg

/-- Inverse (`0⁻¹ = 0`). -/
@[fun_prop]
theorem rat_inv : ComputableInPolyTime (fun q : ℚ ↦ q⁻¹) encQ encQ :=
  _root_.Background.Arith.rat_inv

/-- Inverse (`0⁻¹ = 0`), of a computed argument. -/
@[fun_prop]
theorem rat_inv' {α : Type} {input : α ↪ List Bool} {arg : α → ℚ}
    (harg : ComputableInPolyTime arg input encQ) :
    ComputableInPolyTime (fun a ↦ (arg a)⁻¹) input encQ :=
  _root_.Background.Arith.rat_inv' harg

/-- Absolute value. -/
@[fun_prop]
theorem rat_abs : ComputableInPolyTime (fun q : ℚ ↦ |q|) encQ encQ :=
  _root_.Background.Arith.rat_abs

/-- Absolute value, of a computed argument. -/
@[fun_prop]
theorem rat_abs' {α : Type} {input : α ↪ List Bool} {arg : α → ℚ}
    (harg : ComputableInPolyTime arg input encQ) :
    ComputableInPolyTime (fun a ↦ |(arg a)|) input encQ :=
  _root_.Background.Arith.rat_abs' harg

/-- Floor. -/
@[fun_prop]
theorem rat_floor : ComputableInPolyTime (fun q : ℚ ↦ ⌊q⌋) encQ encIntBin :=
  _root_.Background.Arith.rat_floor

/-- Floor, of a computed argument. -/
@[fun_prop]
theorem rat_floor' {α : Type} {input : α ↪ List Bool} {arg : α → ℚ}
    (harg : ComputableInPolyTime arg input encQ) :
    ComputableInPolyTime (fun a ↦ ⌊(arg a)⌋) input encIntBin :=
  _root_.Background.Arith.rat_floor' harg

/-- Ceiling. -/
@[fun_prop]
theorem rat_ceil : ComputableInPolyTime (fun q : ℚ ↦ ⌈q⌉) encQ encIntBin :=
  _root_.Background.Arith.rat_ceil

/-- Ceiling, of a computed argument. -/
@[fun_prop]
theorem rat_ceil' {α : Type} {input : α ↪ List Bool} {arg : α → ℚ}
    (harg : ComputableInPolyTime arg input encQ) :
    ComputableInPolyTime (fun a ↦ ⌈(arg a)⌉) input encIntBin :=
  _root_.Background.Arith.rat_ceil' harg

/-- Numerator. -/
@[fun_prop]
theorem rat_num : ComputableInPolyTime (fun q : ℚ ↦ q.num) encQ encIntBin :=
  _root_.Background.Arith.rat_num

/-- Numerator, of a computed argument. -/
@[fun_prop]
theorem rat_num' {α : Type} {input : α ↪ List Bool} {arg : α → ℚ}
    (harg : ComputableInPolyTime arg input encQ) :
    ComputableInPolyTime (fun a ↦ (arg a).num) input encIntBin :=
  _root_.Background.Arith.rat_num' harg

/-- Denominator. -/
@[fun_prop]
theorem rat_den : ComputableInPolyTime (fun q : ℚ ↦ q.den) encQ encNat :=
  _root_.Background.Arith.rat_den

/-- Denominator, of a computed argument. -/
@[fun_prop]
theorem rat_den' {α : Type} {input : α ↪ List Bool} {arg : α → ℚ}
    (harg : ComputableInPolyTime arg input encQ) :
    ComputableInPolyTime (fun a ↦ (arg a).den) input encNat :=
  _root_.Background.Arith.rat_den' harg

/-- Integers as rationals. -/
@[fun_prop]
theorem rat_ofInt : ComputableInPolyTime (fun z : ℤ ↦ (z : ℚ)) encIntBin encQ :=
  _root_.Background.Arith.rat_ofInt

/-- Integers as rationals, of a computed argument. -/
@[fun_prop]
theorem rat_ofInt' {α : Type} {input : α ↪ List Bool} {arg : α → ℤ}
    (harg : ComputableInPolyTime arg input encIntBin) :
    ComputableInPolyTime (fun a ↦ ((arg a) : ℚ)) input encQ :=
  _root_.Background.Arith.rat_ofInt' harg

/-- Binary naturals as rationals. -/
@[fun_prop]
theorem rat_ofNat : ComputableInPolyTime (fun n : ℕ ↦ (n : ℚ)) encNat encQ :=
  _root_.Background.Arith.rat_ofNat

/-- Binary naturals as rationals, of a computed argument. -/
@[fun_prop]
theorem rat_ofNat' {α : Type} {input : α ↪ List Bool} {arg : α → ℕ}
    (harg : ComputableInPolyTime arg input encNat) :
    ComputableInPolyTime (fun a ↦ ((arg a) : ℚ)) input encQ :=
  _root_.Background.Arith.rat_ofNat' harg

/-- Unary naturals as rationals. -/
@[fun_prop]
theorem rat_ofUnary : ComputableInPolyTime (fun n : ℕ ↦ (n : ℚ)) encUnary encQ :=
  _root_.Background.Arith.rat_ofUnary

/-- Unary naturals as rationals, of a computed argument. -/
@[fun_prop]
theorem rat_ofUnary' {α : Type} {input : α ↪ List Bool} {arg : α → ℕ}
    (harg : ComputableInPolyTime arg input encUnary) :
    ComputableInPolyTime (fun a ↦ ((arg a) : ℚ)) input encQ :=
  _root_.Background.Arith.rat_ofUnary' harg

/-- The sum of a list. -/
@[fun_prop]
theorem rat_sum : ComputableInPolyTime (fun l : List ℚ ↦ l.sum) encQVec encQ :=
  _root_.Background.Arith.rat_sum

/-- The sum of a list, of a computed argument. -/
@[fun_prop]
theorem rat_sum' {α : Type} {input : α ↪ List Bool} {arg : α → List ℚ}
    (harg : ComputableInPolyTime arg input encQVec) :
    ComputableInPolyTime (fun a ↦ (arg a).sum) input encQ :=
  _root_.Background.Arith.rat_sum' harg

/-- Powers with a unary exponent. -/
@[fun_prop]
theorem rat_pow : ComputableInPolyTime (fun p : ℚ × ℕ ↦ p.1 ^ p.2)
    (encPair encQ encUnary) encQ :=
  _root_.Background.Arith.rat_pow

/-- Powers of a computed rational with a computed unary exponent. -/
@[fun_prop]
theorem rat_pow' {α : Type} {input : α ↪ List Bool} {base : α → ℚ} {exponent : α → ℕ}
    (hbase : ComputableInPolyTime base input encQ)
    (hexponent : ComputableInPolyTime exponent input encUnary) :
    ComputableInPolyTime (fun a ↦ base a ^ exponent a) input encQ :=
  _root_.Background.Arith.rat_pow' hbase hexponent

end Turing.MultiTapeTM.ComputableInPolyTime
