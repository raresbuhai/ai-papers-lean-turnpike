module

public import Background.Arith.Enc
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
public import CslibFrontier.Computability.PolyTime.Int.ExactDiv
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Order.Round

/-!
# Rationals through their numerators and denominators

The encoding `Background.encQ` of a rational is, by definition, the encoding of the pair of its
numerator (`encIntBin`) and its denominator (`encNat`). So a rational-valued function is computed
in polynomial time exactly when the pair of its numerator and denominator is
(`Background.Arith.of_numDen`), and the numerator and denominator of an input are read off for free
(`Background.Arith.numDen`). Every rational operation is then a program on integers and naturals.
The only normalization needed is `mkRat`, certified by `Background.Arith.rat_mkRat` from Euclid's
algorithm and binary division (`Rat.num_mkRat`, `Rat.den_mkRat`).

Sizes: since a rational is stored in lowest terms, its encoding is no longer than that of any
fraction equal to it (`Background.Arith.length_encQ_le_of_eq_div`). For sums of lists, the common
denominator `∏ dᵢ` and the numerator bound `(∑ |nᵢ|) ∏ dᵢ` give
`Background.Arith.length_encQ_sum_le`: the sum of a list is at most about seven times as long as the
encoded list.

## Main results

* `Background.Arith.numDen`, `Background.Arith.of_numDen`: the encoding of a rational is that of its
  numerator and denominator.
* `Background.Arith.num'`, `Background.Arith.den'`: composition rules for numerators and
  denominators.
* `Background.Arith.nat_gcd'`, `Background.Arith.int_div'`, `Background.Arith.int_natCast'`,
  `Background.Arith.int_neg'`, `Background.Arith.int_sign'`, `Background.Arith.int_isZero'`,
  `Background.Arith.int_toNat'`, `Background.Arith.int_prod'`: composition rules for
  cslib-frontier's certificates for `Nat.gcd` and for operations on binary integers.

The composition rules are registered with `fun_prop` only locally, in the files that use them.
* `Background.Arith.rat_mkRat`: normalization of a fraction.
* `Background.Arith.length_encQ`, `Background.Arith.length_encQ_le_of_eq_div`,
  `Background.Arith.length_encQ_sum_le`: sizes.
-/

public section

namespace Background.Arith

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Numerators and denominators -/

/-- The numerator and denominator of an encoded rational are its encoding. -/
theorem numDen : ComputableInPolyTime (fun q : ℚ ↦ (q.num, q.den)) encQ
    (encPair encIntBin encNat) :=
  .of_eq fun _ ↦ rfl

/-- A rational is computed when its numerator and denominator are. -/
theorem of_numDen {α : Type} {input : α ↪ List Bool} {f : α → ℚ}
    (h : ComputableInPolyTime (fun a ↦ ((f a).num, (f a).den)) input
      (encPair encIntBin encNat)) :
    ComputableInPolyTime f input encQ :=
  h.of_enc_eq fun _ ↦ rfl

/-- The numerator of an encoded rational. -/
theorem num : ComputableInPolyTime (fun q : ℚ ↦ q.num) encQ encIntBin :=
  (fst encIntBin encNat).comp numDen

/-- The denominator of an encoded rational. -/
theorem den : ComputableInPolyTime (fun q : ℚ ↦ q.den) encQ encNat :=
  (snd encIntBin encNat).comp numDen

/-- The numerator of a computed rational. -/
theorem num' {α : Type} {input : α ↪ List Bool} {arg : α → ℚ}
    (harg : ComputableInPolyTime arg input encQ) :
    ComputableInPolyTime (fun a ↦ (arg a).num) input encIntBin :=
  num.comp harg

/-- The denominator of a computed rational. -/
theorem den' {α : Type} {input : α ↪ List Bool} {arg : α → ℚ}
    (harg : ComputableInPolyTime arg input encQ) :
    ComputableInPolyTime (fun a ↦ (arg a).den) input encNat :=
  den.comp harg

/-! ### Composition rules for integer and natural certificates -/

/-- `Nat.gcd` of computed binary naturals. -/
theorem nat_gcd' {α : Type} {input : α ↪ List Bool} {left right : α → ℕ}
    (hleft : ComputableInPolyTime left input encNat)
    (hright : ComputableInPolyTime right input encNat) :
    ComputableInPolyTime (fun a ↦ Nat.gcd (left a) (right a)) input encNat :=
  ComputableInPolyTime.binary_gcd.comp (hleft.prod hright)

/-- Integer (Euclidean) division of computed binary integers. -/
theorem int_div' {α : Type} {input : α ↪ List Bool} {left right : α → ℤ}
    (hleft : ComputableInPolyTime left input encIntBin)
    (hright : ComputableInPolyTime right input encIntBin) :
    ComputableInPolyTime (fun a ↦ left a / right a) input encIntBin :=
  ComputableInPolyTime.intBin_div.comp (hleft.prod hright)

/-- A computed binary natural as a binary integer. -/
theorem int_natCast' {α : Type} {input : α ↪ List Bool} {arg : α → ℕ}
    (harg : ComputableInPolyTime arg input encNat) :
    ComputableInPolyTime (fun a ↦ ((arg a : ℕ) : ℤ)) input encIntBin :=
  intBin_natCast.comp harg

/-- The negation of a computed binary integer. -/
theorem int_neg' {α : Type} {input : α ↪ List Bool} {arg : α → ℤ}
    (harg : ComputableInPolyTime arg input encIntBin) :
    ComputableInPolyTime (fun a ↦ -arg a) input encIntBin :=
  ComputableInPolyTime.intBin_neg.comp harg

/-- The sign of a computed binary integer. -/
theorem int_sign' {α : Type} {input : α ↪ List Bool} {arg : α → ℤ}
    (harg : ComputableInPolyTime arg input encIntBin) :
    ComputableInPolyTime (fun a ↦ (arg a).sign) input encIntBin :=
  ComputableInPolyTime.intBin_sign.comp harg

/-- Whether a computed binary integer is zero. -/
theorem int_isZero' {α : Type} {input : α ↪ List Bool} {arg : α → ℤ}
    (harg : ComputableInPolyTime arg input encIntBin) :
    ComputableInPolyTime (fun a ↦ decide (arg a = 0)) input encBool :=
  ComputableInPolyTime.intBin_isZero.comp harg

/-- A computed binary integer truncated at zero, as a binary natural. -/
theorem int_toNat' {α : Type} {input : α ↪ List Bool} {arg : α → ℤ}
    (harg : ComputableInPolyTime arg input encIntBin) :
    ComputableInPolyTime (fun a ↦ (arg a).toNat) input encNat :=
  ComputableInPolyTime.intBin_toNat.comp harg

/-- The product of a computed list of binary integers. -/
theorem int_prod' {α : Type} {input : α ↪ List Bool} {arg : α → List ℤ}
    (harg : ComputableInPolyTime arg input (encList encIntBin)) :
    ComputableInPolyTime (fun a ↦ (arg a).prod) input encIntBin :=
  ComputableInPolyTime.intBin_prod.comp harg

attribute [local fun_prop] num' den' nat_gcd' int_div' int_natCast'

/-! ### Normalization -/

/-- Normalization `mkRat n d` of a fraction: divide by `gcd(d, |n|)` (and `mkRat n 0 = 0`). -/
theorem rat_mkRat : ComputableInPolyTime (fun p : ℤ × ℕ ↦ mkRat p.1 p.2)
    (encPair encIntBin encNat) encQ := by
  refine of_numDen ?_
  have h : ComputableInPolyTime (fun p : ℤ × ℕ ↦
      (if p.2 = 0 then 0 else p.1 / ((p.2.gcd p.1.natAbs : ℕ) : ℤ),
        if p.2 = 0 then 1 else p.2 / p.2.gcd p.1.natAbs))
      (encPair encIntBin encNat) (encPair encIntBin encNat) := by
    fun_prop
  simpa only [Rat.num_mkRat, Rat.den_mkRat] using h

/-- Normalization of a computed fraction. -/
theorem rat_mkRat' {α : Type} {input : α ↪ List Bool} {n : α → ℤ} {d : α → ℕ}
    (hn : ComputableInPolyTime n input encIntBin)
    (hd : ComputableInPolyTime d input encNat) :
    ComputableInPolyTime (fun a ↦ mkRat (n a) (d a)) input encQ := by
  have h := rat_mkRat.comp (hn.prod hd)
  exact h

/-! ### Sizes -/

/-- The length of the encoding of a rational. -/
theorem length_encQ (q : ℚ) : (encQ q).length = 2 * q.num.natAbs.size + q.den.size + 3 := by
  change (encPair encIntBin encNat (q.num, q.den)).length = _
  simp only [length_encPair, length_encIntBin, encNat_apply, Nat.size_eq_bits_len]
  ring

/-- A rational equal to a fraction `n / d` has numerator and denominator at most `|n|` and `d`. -/
theorem natAbs_num_le_and_den_le {q : ℚ} {n : ℤ} {d : ℕ} (hd : d ≠ 0)
    (h : q = (n : ℚ) / (d : ℚ)) : q.num.natAbs ≤ n.natAbs ∧ q.den ≤ d := by
  have hq : q = Rat.divInt n d := by rw [h, Rat.divInt_eq_div]; rfl
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd
  constructor
  · by_cases hn : n = 0
    · subst hn
      simp [hq]
    · rw [hq]
      exact Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd n hd') hn
  · have := Rat.den_dvd n d
    rw [← hq] at this
    have := Int.le_of_dvd (by positivity) this
    exact_mod_cast this

/-- The encoding of a rational equal to `n / d` is no longer than that of the pair `(n, d)`. -/
theorem length_encQ_le_of_eq_div {q : ℚ} {n : ℤ} {d : ℕ} (hd : d ≠ 0)
    (h : q = (n : ℚ) / (d : ℚ)) :
    (encQ q).length ≤ 2 * n.natAbs.size + d.size + 3 := by
  obtain ⟨h₁, h₂⟩ := natAbs_num_le_and_den_le hd h
  rw [length_encQ]
  have := Nat.size_le_size h₁
  have := Nat.size_le_size h₂
  lia

/-- The sum of a list has denominator at most the product of the denominators, and numerator at
most the sum of the absolute numerators times that product. -/
theorem sum_num_den_le (l : List ℚ) :
    l.sum.den ≤ (l.map Rat.den).prod ∧
      l.sum.num.natAbs ≤ (l.map fun q ↦ q.num.natAbs).sum * (l.map Rat.den).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    simp only [List.sum_cons, List.map_cons, List.prod_cons]
    set D := (l.map Rat.den).prod
    set S := (l.map fun q ↦ q.num.natAbs).sum
    set s := l.sum
    have hD : 0 < D := List.prod_pos (by simp [Rat.den_pos])
    have ha : 0 < a.den := a.den_pos
    have hs : 0 < s.den := s.den_pos
    -- `a + s = (a.num * s.den + s.num * a.den) / (a.den * s.den)`
    have hsum : a + s = ((a.num * s.den + s.num * a.den : ℤ) : ℚ) / ((a.den * s.den : ℕ) : ℚ) := by
      rw [Rat.add_def', Rat.mkRat_eq_div]
    obtain ⟨h₂, h₁⟩ := natAbs_num_le_and_den_le (by positivity) hsum
    constructor
    · exact h₁.trans (Nat.mul_le_mul_left _ ih₁)
    · refine h₂.trans ?_
      refine (Int.natAbs_add_le _ _).trans ?_
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
      have e₁ : a.num.natAbs * s.den ≤ a.num.natAbs * (a.den * D) :=
        Nat.mul_le_mul_left _ (ih₁.trans (Nat.le_mul_of_pos_left _ ha))
      have e₂ : s.num.natAbs * a.den ≤ S * (a.den * D) := by
        calc s.num.natAbs * a.den ≤ S * D * a.den := Nat.mul_le_mul_right _ ih₂
          _ = S * (a.den * D) := by ring
      nlinarith

/-- The binary lengths of a list of naturals add up to at most the encoded length of the list. -/
theorem sum_length_le_length_encList {β : Type} (enc : β ↪ List Bool) (l : List β) :
    (l.map fun b ↦ (enc b).length).sum ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, encList_cons, List.length_append, length_frame]
    lia

/-- The binary length of a product is at most the sum of the binary lengths, plus one for the
empty product. -/
theorem size_prod_le (l : List ℕ) : l.prod.size ≤ (l.map Nat.size).sum + 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    have := Nat.size_mul_le a l.prod
    lia

/-- The sum of a list of rationals is at most about seven times as long as the encoded list. -/
theorem length_encQ_sum_le (l : List ℚ) :
    (encQ l.sum).length ≤ 7 * (encQVec l).length + 6 := by
  set N := (encQVec l).length
  obtain ⟨h₁, h₂⟩ := sum_num_den_le l
  set D := (l.map Rat.den).prod
  set S := (l.map fun q ↦ q.num.natAbs).sum
  have hlen := sum_length_le_length_encList encQ l
  have hD : D.size ≤ N + 1 := by
    refine (size_prod_le _).trans (Nat.add_le_add_right (le_trans ?_ hlen) 1)
    rw [List.map_map]
    refine List.sum_le_sum fun q _ ↦ ?_
    simp only [Function.comp_apply, length_encQ]
    lia
  have hS : S.size ≤ 2 * N := by
    have hl : l.length ≤ N := SizedListEncoding.length_le (encA := encQ) l
    have := Nat.size_sum_le (l := l.map fun q ↦ q.num.natAbs) (b := N) (by
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      intro q hq
      have := SizedListEncoding.length_elem_le (encA := encQ) (encL := encQVec) l q hq
      rw [length_encQ] at this
      lia)
    rw [List.length_map] at this
    have := Nat.size_le_size hl
    have := Nat.size_le_self N
    lia
  rw [length_encQ]
  have := (Nat.size_le_size h₂).trans (Nat.size_mul_le S D)
  have := Nat.size_le_size h₁
  lia

end Background.Arith
