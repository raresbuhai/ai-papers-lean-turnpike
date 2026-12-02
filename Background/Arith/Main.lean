module

public import Background.Arith.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Polynomial-time arithmetic on rationals

Polynomial-time certificates for Lean's rational operations on the lowest-terms encoding
`Background.encQ`, and their composition rules (the primed forms), as stated in
`Background/Arith/API.lean`.

Each operation is a program on numerators and denominators (`Background.Arith.numDen`,
`Background.Arith.of_numDen`), with Mathlib's characterizations:
* sums and products are normalized fractions (`Rat.add_def'`, `Rat.mul_def'`), normalized by
  `Background.Arith.rat_mkRat` (Euclid's algorithm and binary division);
* negation, inverse and powers act on numerator and denominator directly (`Rat.neg_num`,
  `Rat.num_inv`, `Rat.den_inv`, `Rat.num_pow`, `Rat.den_pow`);
* `q / r = q * r⁻¹`, `q - r = q + (-r)`;
* `q < r` exactly when `(r - q).num > 0`;
* `⌊q⌋ = q.num / q.den` (Euclidean division), `⌈q⌉ = -⌊-q⌋`, `|q|` by the sign of `q.num`;
* the sum of a list is a left fold of additions; its intermediate sums are bounded by
  `Background.Arith.length_encQ_sum_le`.

The composition rules are proved by elaborating `rat_op.comp (hleft.prod hright)` without an
expected type first: unifying the composite with `fun a ↦ left a + right a` before the inner
function is known makes Lean unfold the rational operations, which times out.

The composition rules are not registered with `fun_prop` here (the interface file does that);
files of this folder that want them register them locally.
-/

public section

namespace Background.Arith

open Turing.MultiTapeTM ComputableInPolyTime

attribute [local fun_prop] num' den' int_div' int_natCast' int_neg' int_sign' int_isZero'

/-! ### Negation, addition, subtraction, multiplication -/

/-- Negation. -/
theorem rat_neg : ComputableInPolyTime (fun q : ℚ ↦ -q) encQ encQ := by
  refine of_numDen ?_
  have h : ComputableInPolyTime (fun q : ℚ ↦ (-q.num, q.den)) encQ
      (encPair encIntBin encNat) := by
    fun_prop
  simpa only [Rat.neg_num, Rat.neg_den] using h

/-- Negation, of a computed argument. -/
theorem rat_neg' {α : Type} {input : α ↪ List Bool} {arg : α → ℚ}
    (harg : ComputableInPolyTime arg input encQ) :
    ComputableInPolyTime (fun a ↦ -(arg a)) input encQ := by
  have h := rat_neg.comp harg
  exact h

/-- Addition. -/
theorem rat_add : ComputableInPolyTime (fun p : ℚ × ℚ ↦ p.1 + p.2)
    (encPair encQ encQ) encQ := by
  have h : ComputableInPolyTime (fun p : ℚ × ℚ ↦
      (p.1.num * p.2.den + p.2.num * p.1.den, p.1.den * p.2.den))
      (encPair encQ encQ) (encPair encIntBin encNat) := by
    fun_prop
  exact (rat_mkRat.comp h).of_enc_eq fun p ↦ congrArg encQ (Rat.add_def' p.1 p.2)

/-- Addition of computed rationals. -/
theorem rat_add' {α : Type} {input : α ↪ List Bool} {left right : α → ℚ}
    (hleft : ComputableInPolyTime left input encQ)
    (hright : ComputableInPolyTime right input encQ) :
    ComputableInPolyTime (fun a ↦ left a + right a) input encQ := by
  have h := rat_add.comp (hleft.prod hright)
  exact h

/-- Subtraction. -/
theorem rat_sub : ComputableInPolyTime (fun p : ℚ × ℚ ↦ p.1 - p.2)
    (encPair encQ encQ) encQ := by
  have h := rat_add.comp ((fst encQ encQ).prod (rat_neg.comp (snd encQ encQ)))
  exact h.of_enc_eq fun p ↦ congrArg encQ (sub_eq_add_neg p.1 p.2)

/-- Subtraction of computed rationals. -/
theorem rat_sub' {α : Type} {input : α ↪ List Bool} {left right : α → ℚ}
    (hleft : ComputableInPolyTime left input encQ)
    (hright : ComputableInPolyTime right input encQ) :
    ComputableInPolyTime (fun a ↦ left a - right a) input encQ := by
  have h := rat_sub.comp (hleft.prod hright)
  exact h

/-- Multiplication. -/
theorem rat_mul : ComputableInPolyTime (fun p : ℚ × ℚ ↦ p.1 * p.2)
    (encPair encQ encQ) encQ := by
  have h : ComputableInPolyTime (fun p : ℚ × ℚ ↦
      (p.1.num * p.2.num, p.1.den * p.2.den))
      (encPair encQ encQ) (encPair encIntBin encNat) := by
    fun_prop
  exact (rat_mkRat.comp h).of_enc_eq fun p ↦ congrArg encQ (Rat.mul_def' p.1 p.2)

/-- Multiplication of computed rationals. -/
theorem rat_mul' {α : Type} {input : α ↪ List Bool} {left right : α → ℚ}
    (hleft : ComputableInPolyTime left input encQ)
    (hright : ComputableInPolyTime right input encQ) :
    ComputableInPolyTime (fun a ↦ left a * right a) input encQ := by
  have h := rat_mul.comp (hleft.prod hright)
  exact h

/-! ### Inverse and division -/

/-- Inverse (`0⁻¹ = 0`). -/
theorem rat_inv : ComputableInPolyTime (fun q : ℚ ↦ q⁻¹) encQ encQ := by
  refine of_numDen ?_
  have h : ComputableInPolyTime (fun q : ℚ ↦
      (q.num.sign * q.den, if q.num = 0 then 1 else q.num.natAbs))
      encQ (encPair encIntBin encNat) := by
    fun_prop
  simpa only [Rat.num_inv, Rat.den_inv] using h

/-- Inverse (`0⁻¹ = 0`), of a computed argument. -/
theorem rat_inv' {α : Type} {input : α ↪ List Bool} {arg : α → ℚ}
    (harg : ComputableInPolyTime arg input encQ) :
    ComputableInPolyTime (fun a ↦ (arg a)⁻¹) input encQ := by
  have h := rat_inv.comp harg
  exact h

/-- Division (`q / 0 = 0`). -/
theorem rat_div : ComputableInPolyTime (fun p : ℚ × ℚ ↦ p.1 / p.2)
    (encPair encQ encQ) encQ := by
  have h := rat_mul.comp ((fst encQ encQ).prod (rat_inv.comp (snd encQ encQ)))
  exact h.of_enc_eq fun p ↦ congrArg encQ (div_eq_mul_inv p.1 p.2)

/-- Division (`q / 0 = 0`) of computed rationals. -/
theorem rat_div' {α : Type} {input : α ↪ List Bool} {left right : α → ℚ}
    (hleft : ComputableInPolyTime left input encQ)
    (hright : ComputableInPolyTime right input encQ) :
    ComputableInPolyTime (fun a ↦ left a / right a) input encQ := by
  have h := rat_div.comp (hleft.prod hright)
  exact h

/-! ### Comparisons -/

/-- Strict comparison. -/
theorem rat_lt : ComputableInPolyTime (fun p : ℚ × ℚ ↦ decide (p.1 < p.2))
    (encPair encQ encQ) encBool := by
  have h := ComputableInPolyTime.intBin_isPos.comp
    (num.comp (rat_sub.comp ((snd encQ encQ).prod (fst encQ encQ))))
  refine h.of_enc_eq fun p ↦ congrArg encBool ?_
  simp only [Function.comp_apply, Rat.num_pos, sub_pos]

/-- Strict comparison of computed rationals. -/
theorem rat_lt' {α : Type} {input : α ↪ List Bool} {left right : α → ℚ}
    (hleft : ComputableInPolyTime left input encQ)
    (hright : ComputableInPolyTime right input encQ) :
    ComputableInPolyTime (fun a ↦ decide (left a < right a)) input encBool := by
  have h := rat_lt.comp (hleft.prod hright)
  exact h

/-- Comparison. -/
theorem rat_le : ComputableInPolyTime (fun p : ℚ × ℚ ↦ decide (p.1 ≤ p.2))
    (encPair encQ encQ) encBool := by
  have h := bool_not.comp (rat_lt.comp ((snd encQ encQ).prod (fst encQ encQ)))
  refine h.of_enc_eq fun p ↦ congrArg encBool ?_
  simp only [Function.comp_apply, ← decide_not, not_lt]

/-- Comparison of computed rationals. -/
theorem rat_le' {α : Type} {input : α ↪ List Bool} {left right : α → ℚ}
    (hleft : ComputableInPolyTime left input encQ)
    (hright : ComputableInPolyTime right input encQ) :
    ComputableInPolyTime (fun a ↦ decide (left a ≤ right a)) input encBool := by
  have h := rat_le.comp (hleft.prod hright)
  exact h

/-- Equality test. -/
theorem rat_beq : ComputableInPolyTime (fun p : ℚ × ℚ ↦ decide (p.1 = p.2))
    (encPair encQ encQ) encBool :=
  decide_eq' (fst encQ encQ) (snd encQ encQ)

/-- Equality test of computed rationals. -/
theorem rat_beq' {α : Type} {input : α ↪ List Bool} {left right : α → ℚ}
    (hleft : ComputableInPolyTime left input encQ)
    (hright : ComputableInPolyTime right input encQ) :
    ComputableInPolyTime (fun a ↦ decide (left a = right a)) input encBool := by
  have h := rat_beq.comp (hleft.prod hright)
  exact h

/-! ### Absolute value, floor, ceiling -/

/-- Absolute value. -/
theorem rat_abs : ComputableInPolyTime (fun q : ℚ ↦ |q|) encQ encQ := by
  have h := (ComputableInPolyTime.intBin_isNeg.comp num).ite' rat_neg id'
  refine h.of_enc_eq fun q ↦ congrArg encQ ?_
  by_cases hq : q < 0
  · simp only [Function.comp_apply, Rat.num_neg.mpr hq, decide_true, ↓reduceIte, abs_of_neg hq]
  · simp only [Function.comp_apply, Rat.num_neg, hq, decide_false, Bool.false_eq_true,
      ↓reduceIte, abs_of_nonneg (not_lt.mp hq)]

/-- Absolute value, of a computed argument. -/
theorem rat_abs' {α : Type} {input : α ↪ List Bool} {arg : α → ℚ}
    (harg : ComputableInPolyTime arg input encQ) :
    ComputableInPolyTime (fun a ↦ |(arg a)|) input encQ := by
  have h := rat_abs.comp harg
  exact h

/-- Floor. -/
theorem rat_floor : ComputableInPolyTime (fun q : ℚ ↦ ⌊q⌋) encQ encIntBin := by
  have h : ComputableInPolyTime (fun q : ℚ ↦ q.num / (q.den : ℤ)) encQ encIntBin := by
    fun_prop
  exact h.of_enc_eq fun q ↦ congrArg encIntBin Rat.floor_def'

/-- Floor, of a computed argument. -/
theorem rat_floor' {α : Type} {input : α ↪ List Bool} {arg : α → ℚ}
    (harg : ComputableInPolyTime arg input encQ) :
    ComputableInPolyTime (fun a ↦ ⌊(arg a)⌋) input encIntBin := by
  have h := rat_floor.comp harg
  exact h

/-- Ceiling. -/
theorem rat_ceil : ComputableInPolyTime (fun q : ℚ ↦ ⌈q⌉) encQ encIntBin := by
  have h := ComputableInPolyTime.intBin_neg.comp (rat_floor.comp rat_neg)
  exact h.of_enc_eq fun q ↦ congrArg encIntBin (by
    simp only [Function.comp_apply, Int.floor_neg, neg_neg])

/-- Ceiling, of a computed argument. -/
theorem rat_ceil' {α : Type} {input : α ↪ List Bool} {arg : α → ℚ}
    (harg : ComputableInPolyTime arg input encQ) :
    ComputableInPolyTime (fun a ↦ ⌈(arg a)⌉) input encIntBin := by
  have h := rat_ceil.comp harg
  exact h

/-! ### Numerator, denominator, casts -/

/-- Numerator. -/
theorem rat_num : ComputableInPolyTime (fun q : ℚ ↦ q.num) encQ encIntBin :=
  num

/-- Numerator, of a computed argument. -/
theorem rat_num' {α : Type} {input : α ↪ List Bool} {arg : α → ℚ}
    (harg : ComputableInPolyTime arg input encQ) :
    ComputableInPolyTime (fun a ↦ (arg a).num) input encIntBin :=
  num' harg

/-- Denominator. -/
theorem rat_den : ComputableInPolyTime (fun q : ℚ ↦ q.den) encQ encNat :=
  den

/-- Denominator, of a computed argument. -/
theorem rat_den' {α : Type} {input : α ↪ List Bool} {arg : α → ℚ}
    (harg : ComputableInPolyTime arg input encQ) :
    ComputableInPolyTime (fun a ↦ (arg a).den) input encNat :=
  den' harg

/-- Integers as rationals. -/
theorem rat_ofInt : ComputableInPolyTime (fun z : ℤ ↦ (z : ℚ)) encIntBin encQ := by
  refine of_numDen ?_
  have h : ComputableInPolyTime (fun z : ℤ ↦ (z, 1)) encIntBin
      (encPair encIntBin encNat) := by
    fun_prop
  simpa only [Rat.num_intCast, Rat.den_intCast] using h

/-- Integers as rationals, of a computed argument. -/
theorem rat_ofInt' {α : Type} {input : α ↪ List Bool} {arg : α → ℤ}
    (harg : ComputableInPolyTime arg input encIntBin) :
    ComputableInPolyTime (fun a ↦ ((arg a) : ℚ)) input encQ := by
  have h := rat_ofInt.comp harg
  exact h

/-- Binary naturals as rationals. -/
theorem rat_ofNat : ComputableInPolyTime (fun n : ℕ ↦ (n : ℚ)) encNat encQ := by
  refine of_numDen ?_
  have h : ComputableInPolyTime (fun n : ℕ ↦ ((n : ℤ), 1)) encNat
      (encPair encIntBin encNat) := by
    fun_prop
  simpa only [Rat.num_natCast, Rat.den_natCast] using h

/-- Binary naturals as rationals, of a computed argument. -/
theorem rat_ofNat' {α : Type} {input : α ↪ List Bool} {arg : α → ℕ}
    (harg : ComputableInPolyTime arg input encNat) :
    ComputableInPolyTime (fun a ↦ ((arg a) : ℚ)) input encQ := by
  have h := rat_ofNat.comp harg
  exact h

/-- Unary naturals as rationals. -/
theorem rat_ofUnary : ComputableInPolyTime (fun n : ℕ ↦ (n : ℚ)) encUnary encQ := by
  have h := rat_ofNat.comp unary_to_binary
  exact h

/-- Unary naturals as rationals, of a computed argument. -/
theorem rat_ofUnary' {α : Type} {input : α ↪ List Bool} {arg : α → ℕ}
    (harg : ComputableInPolyTime arg input encUnary) :
    ComputableInPolyTime (fun a ↦ ((arg a) : ℚ)) input encQ := by
  have h := rat_ofUnary.comp harg
  exact h

/-! ### Sums and powers -/

/-- The sum of a list. -/
theorem rat_sum : ComputableInPolyTime (fun l : List ℚ ↦ l.sum) encQVec encQ := by
  have h := foldl' (encA := encQ) (encL := encQVec) (encB := encQ) (list := fun l ↦ l)
    (init := fun _ ↦ 0) (step := fun s q ↦ s + q) id' (const 0) rat_add
    (B := fun l ↦ 7 * (encQVec l).length + 6) ((PolyBounded.const 7).mul .self |>.add (.const 6))
    (fun l i _ ↦ by
      rw [← List.sum_eq_foldl]
      have := length_encList_sublist encQ (List.take_sublist i l)
      have := length_encQ_sum_le (l.take i)
      lia)
  simpa only [← List.sum_eq_foldl] using h

/-- The sum of a list, of a computed argument. -/
theorem rat_sum' {α : Type} {input : α ↪ List Bool} {arg : α → List ℚ}
    (harg : ComputableInPolyTime arg input encQVec) :
    ComputableInPolyTime (fun a ↦ (arg a).sum) input encQ := by
  have h := rat_sum.comp harg
  exact h

/-- Powers with a unary exponent. -/
theorem rat_pow : ComputableInPolyTime (fun p : ℚ × ℕ ↦ p.1 ^ p.2)
    (encPair encQ encUnary) encQ := by
  refine of_numDen ?_
  have h : ComputableInPolyTime (fun p : ℚ × ℕ ↦ (p.1.num ^ p.2, p.1.den ^ p.2))
      (encPair encQ encUnary) (encPair encIntBin encNat) := by
    fun_prop
  simpa only [Rat.num_pow, Rat.den_pow] using h

/-- Powers of a computed rational with a computed unary exponent. -/
theorem rat_pow' {α : Type} {input : α ↪ List Bool} {base : α → ℚ} {exponent : α → ℕ}
    (hbase : ComputableInPolyTime base input encQ)
    (hexponent : ComputableInPolyTime exponent input encUnary) :
    ComputableInPolyTime (fun a ↦ base a ^ exponent a) input encQ := by
  have h := rat_pow.comp (hbase.prod hexponent)
  exact h

end Background.Arith
