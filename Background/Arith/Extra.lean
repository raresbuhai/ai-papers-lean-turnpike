module

public import Background.Arith.Main

/-!
# Further rational certificates for computations on lists

Polynomial-time certificates, beyond the interface, for the list computations of exact linear
algebra over `ℚ`, each with a composition rule (primed) suitable for `fun_prop`:

* `Background.Arith.zipWith'`: `List.zipWith` of a certified two-argument function (any encodings),
  via `List.zip` and `List.map`;
* `Background.Arith.rat_dot`, `Background.Arith.rat_dot'`: the dot product
  `(List.zipWith (· * ·) u v).sum` of two rational lists;
* `Background.Arith.rat_sum_map'`: the sum of a list mapped by a function that may also read the
  input;
* `Background.Arith.rat_sum_range'`: `∑ i ∈ Finset.range (r a), f a i` over a computed unary
  range;
* `Background.Arith.rat_prod`, `Background.Arith.rat_prod'`: the product of a list (a left fold of
  multiplications; the encoding of a product is at most as long as those of the factors together,
  `Background.Arith.length_encQ_mul_le`);
* `Background.Arith.rat_max`, `Background.Arith.rat_min` and their primed forms;
* `Background.Arith.ofFn_range'`: `List.ofFn` of a certified function of the index, over a computed
  unary length (`Background.Arith.ofFn_eq_map_range`).

Sizes of fractions are bounded by `Background.Arith.length_encQ_le_of_eq_div`
(`Background/Arith/Basic.lean`).

The primed rules here, except `Background.Arith.ofFn_range'`, are registered with `fun_prop`; the
interface rules of `Background/Arith/Main.lean` are registered only locally (the interface file
registers them).
-/

public section

namespace Background.Arith

open Turing.MultiTapeTM ComputableInPolyTime

attribute [local fun_prop] rat_add' rat_sub' rat_mul' rat_div' rat_lt' rat_le' rat_beq' rat_neg'
  rat_inv' rat_abs' rat_floor' rat_ceil' rat_num' rat_den' rat_ofInt' rat_ofNat' rat_ofUnary'
  rat_sum' rat_pow'

/-! ### `zipWith` and dot products -/

/-- `List.zipWith` of a certified two-argument function over two computed lists. The list
certificates come first, so that `fun_prop` infers the element encodings before certifying the
function. -/
@[fun_prop]
theorem zipWith' {α β δ ε : Type} {input : α ↪ List Bool} {encB : β ↪ List Bool}
    {encD : δ ↪ List Bool} {encE : ε ↪ List Bool} {f : β → δ → ε} {u : α → List β}
    {v : α → List δ}
    (hu : ComputableInPolyTime u input (encList encB))
    (hv : ComputableInPolyTime v input (encList encD))
    (hf : ComputableInPolyTime (fun p : β × δ ↦ f p.1 p.2) (encPair encB encD) encE) :
    ComputableInPolyTime (fun a ↦ List.zipWith f (u a) (v a)) input (encList encE) := by
  have h := (map hf).comp ((zip encB encD).comp (hu.prod hv))
  refine h.of_enc_eq fun a ↦ congrArg (encList encE) ?_
  exact List.map_uncurry_zip_eq_zipWith.symm

/-- The dot product of two rational lists (the shorter list decides the length). -/
theorem rat_dot : ComputableInPolyTime
    (fun p : List ℚ × List ℚ ↦ (List.zipWith (· * ·) p.1 p.2).sum)
    (encPair encQVec encQVec) encQ :=
  rat_sum.comp (zipWith' (fst encQVec encQVec) (snd encQVec encQVec) rat_mul)

/-- The dot product of two computed rational lists. -/
@[fun_prop]
theorem rat_dot' {α : Type} {input : α ↪ List Bool} {u v : α → List ℚ}
    (hu : ComputableInPolyTime u input encQVec)
    (hv : ComputableInPolyTime v input encQVec) :
    ComputableInPolyTime (fun a ↦ (List.zipWith (· * ·) (u a) (v a)).sum) input encQ := by
  have h := rat_dot.comp (hu.prod hv)
  exact h

/-! ### Sums of mapped lists and over ranges -/

/-- The sum of a computed list mapped by a function that may also read the input. -/
@[fun_prop]
theorem rat_sum_map' {α β : Type} {input : α ↪ List Bool} {encB : β ↪ List Bool}
    {list : α → List β} {f : α → β → ℚ}
    (hlist : ComputableInPolyTime list input (encList encB))
    (hf : ComputableInPolyTime (fun p : α × β ↦ f p.1 p.2) (encPair input encB) encQ) :
    ComputableInPolyTime (fun a ↦ ((list a).map (f a)).sum) input encQ :=
  rat_sum' (mapWithInput hlist hf)

/-- A sum `∑ i ∈ Finset.range (r a), f a i` of a certified family over a computed unary
range. -/
@[fun_prop]
theorem rat_sum_range' {α : Type} {input : α ↪ List Bool} {f : α → ℕ → ℚ} {r : α → ℕ}
    (hr : ComputableInPolyTime r input encUnary)
    (hf : ComputableInPolyTime (fun p : α × ℕ ↦ f p.1 p.2) (encPair input encUnary) encQ) :
    ComputableInPolyTime (fun a ↦ ∑ i ∈ Finset.range (r a), f a i) input encQ := by
  have h := rat_sum_map' (range.comp hr) hf
  refine h.of_enc_eq fun a ↦ congrArg encQ ?_
  have he : (List.range (r a)).toFinset = Finset.range (r a) := by ext; simp
  simpa only [he, Function.comp_apply] using
    List.sum_toFinset (f a) (l := List.range (r a)) List.nodup_range

/-! ### Products -/

/-- The encoding of a product is at most as long as those of the factors together. -/
theorem length_encQ_mul_le (q r : ℚ) :
    (encQ (q * r)).length ≤ (encQ q).length + (encQ r).length := by
  have h : q * r = ((q.num * r.num : ℤ) : ℚ) / ((q.den * r.den : ℕ) : ℚ) := by
    rw [Rat.mul_def', Rat.mkRat_eq_div]
  have h₁ := length_encQ_le_of_eq_div (by positivity) h
  have h₂ := Int.size_natAbs_mul_le q.num r.num
  have h₃ := Nat.size_mul_le q.den r.den
  rw [length_encQ q, length_encQ r]
  lia

/-- The product of a list. -/
theorem rat_prod : ComputableInPolyTime (fun l : List ℚ ↦ l.prod) encQVec encQ := by
  have hq := fst (encPair encQVec encQ) encQ
  -- elaborated before unification with the expected step, which would unfold `Rat.mul`
  have hstep : ComputableInPolyTime (fun p : (List ℚ × ℚ) × ℚ ↦ p.1.2 * p.2)
      (encPair (encPair encQVec encQ) encQ) encQ := by
    have h := rat_mul.comp (hq.snd'.prod (snd _ _))
    exact h
  have h := foldlWith_of_bounded_growth (encA := encQ) (encL := encQVec)
    (encB := encQ) (par := fun l : List ℚ ↦ l) (list := fun l ↦ l)
    (step := fun _ s q ↦ s * q) id' id' (const 1) hstep
    (growth := fun l ↦ (encQVec l).length) .self
    (fun l s q hq ↦ by
      have := SizedListEncoding.length_elem_le (encA := encQ) (encL := encQVec) l q hq
      have := length_encQ_mul_le s q
      lia)
  simpa only [← List.prod_eq_foldl] using h

/-- The product of a computed list. -/
@[fun_prop]
theorem rat_prod' {α : Type} {input : α ↪ List Bool} {arg : α → List ℚ}
    (harg : ComputableInPolyTime arg input encQVec) :
    ComputableInPolyTime (fun a ↦ (arg a).prod) input encQ := by
  have h := rat_prod.comp harg
  exact h

/-! ### Maximum and minimum -/

/-- The maximum of two rationals. -/
theorem rat_max : ComputableInPolyTime (fun p : ℚ × ℚ ↦ max p.1 p.2)
    (encPair encQ encQ) encQ := by
  have h := rat_le.ite' (snd encQ encQ) (fst encQ encQ)
  refine h.of_enc_eq fun p ↦ congrArg encQ ?_
  simp only [max_def, decide_eq_true_eq]

/-- The maximum of two computed rationals. -/
@[fun_prop]
theorem rat_max' {α : Type} {input : α ↪ List Bool} {left right : α → ℚ}
    (hleft : ComputableInPolyTime left input encQ)
    (hright : ComputableInPolyTime right input encQ) :
    ComputableInPolyTime (fun a ↦ max (left a) (right a)) input encQ := by
  have h := rat_max.comp (hleft.prod hright)
  exact h

/-- The minimum of two rationals. -/
theorem rat_min : ComputableInPolyTime (fun p : ℚ × ℚ ↦ min p.1 p.2)
    (encPair encQ encQ) encQ := by
  have h := rat_le.ite' (fst encQ encQ) (snd encQ encQ)
  refine h.of_enc_eq fun p ↦ congrArg encQ ?_
  simp only [min_def, decide_eq_true_eq]

/-- The minimum of two computed rationals. -/
@[fun_prop]
theorem rat_min' {α : Type} {input : α ↪ List Bool} {left right : α → ℚ}
    (hleft : ComputableInPolyTime left input encQ)
    (hright : ComputableInPolyTime right input encQ) :
    ComputableInPolyTime (fun a ↦ min (left a) (right a)) input encQ := by
  have h := rat_min.comp (hleft.prod hright)
  exact h

/-! ### `List.ofFn` -/

/-- `List.ofFn` of a function of the index value is a map over `List.range`. -/
theorem ofFn_eq_map_range {β : Type} (n : ℕ) (g : ℕ → β) :
    List.ofFn (fun i : Fin n ↦ g i) = (List.range n).map g :=
  List.ext_getElem (by simp) fun i _ _ ↦ by simp

/-- `List.ofFn` over a computed unary length, of a certified function of the input and the index
value. (Not a `fun_prop` rule: the index enters through `Fin.val`, which higher-order unification
cannot invert; rewrite with `Background.Arith.ofFn_eq_map_range` or apply this explicitly.) -/
theorem ofFn_range' {α β : Type} {input : α ↪ List Bool} {encB : β ↪ List Bool}
    {n : α → ℕ} {f : α → ℕ → β}
    (hn : ComputableInPolyTime n input encUnary)
    (hf : ComputableInPolyTime (fun p : α × ℕ ↦ f p.1 p.2) (encPair input encUnary) encB) :
    ComputableInPolyTime (fun a ↦ List.ofFn (fun i : Fin (n a) ↦ f a i)) input
      (encList encB) := by
  have h := mapWithInput (range.comp hn) hf
  refine h.of_enc_eq fun a ↦ congrArg (encList encB) ?_
  exact ofFn_eq_map_range (n a) (f a)

end Background.Arith
