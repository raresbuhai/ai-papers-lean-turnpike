module

public import Turnpike.IntRoots.Defs
public import Background.Arith.API
public import Background.Arith.Extra
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
public import CslibFrontier.Tactic.PolyTime

/-!
# Integer roots of a rational polynomial: polynomial time

Polynomial-time certificates (`ComputableInPolyTime`) for every piece of
`Turnpike.IntRoots.Impl.intRoots`, each with a composition rule for `fun_prop`, ending with
`intRoots_polytime`. Sizes need no bookkeeping except in the lifting loop:

* the value `evalAt`, the denominator product `denProd` and the test `divTest` are compositions
  of the rational certificates of `Background/Arith/API.lean` (sums over a unary range, products,
  denominators);
* the digit search `digit` is a search of the reversed range `0, …, p - 1`
  (`digit_eq_find`, as `Nat.findGreatest`);
* the lifting loop `lift` runs `size Λ` steps (a unary count) on the state `(M, a)`; every reachable
  state has `M = p^{i+1}` and `a < M` (`step_inv`), so its encoding has length at most
  `3 (size Λ + 1) (m + 2) + 1`, quadratic in the encoded input (cslib-frontier's
  `iterateWith_spec`);
* the search bound `searchBound` is computed in unary from bit sizes (`Nat.size`);
* the candidates are a triple loop of `flatMap`s and a `map` over unary ranges, and the roots are
  a filter of them.

Composite rational expressions are certified step by step (`have h := rule …; exact h`), since
proof search on them unfolds the rational operations.
-/

@[expose] public section

open Background

namespace Turnpike.IntRoots.Impl

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Values and the divisibility test -/

/-- The product of the denominators. -/
theorem denProd_polytime : ComputableInPolyTime denProd encQVec encQ := by
  unfold denProd; fun_prop

/-- The product of the denominators of a computed list. -/
@[fun_prop]
theorem denProd_polytime' {α : Type} {input : α ↪ List Bool} {fs : α → List ℚ}
    (hfs : ComputableInPolyTime fs input encQVec) :
    ComputableInPolyTime (fun a ↦ denProd (fs a)) input encQ := by
  have h := denProd_polytime.comp hfs
  exact h

/-- The value of a polynomial at a point. -/
theorem evalAt_polytime : ComputableInPolyTime (fun p : List ℚ × ℚ ↦ evalAt p.1 p.2)
    (encPair encQVec encQ) encQ := by
  unfold evalAt; fun_prop

/-- The value of a computed polynomial at a computed point. -/
@[fun_prop]
theorem evalAt_polytime' {α : Type} {input : α ↪ List Bool} {fs : α → List ℚ} {x : α → ℚ}
    (hfs : ComputableInPolyTime fs input encQVec)
    (hx : ComputableInPolyTime x input encQ) :
    ComputableInPolyTime (fun a ↦ evalAt (fs a) (x a)) input encQ := by
  have h := evalAt_polytime.comp (hfs.prod hx)
  exact h

/-- The divisibility test. -/
theorem divTest_polytime : ComputableInPolyTime (fun p : List ℚ × ℚ × ℚ ↦
    divTest p.1 p.2.1 p.2.2) (encPair encQVec (encPair encQ encQ)) encBool := by
  unfold divTest
  fun_prop

/-- The divisibility test on computed arguments. -/
@[fun_prop]
theorem divTest_polytime' {α : Type} {input : α ↪ List Bool} {fs : α → List ℚ} {x Q : α → ℚ}
    (hfs : ComputableInPolyTime fs input encQVec)
    (hx : ComputableInPolyTime x input encQ)
    (hQ : ComputableInPolyTime Q input encQ) :
    ComputableInPolyTime (fun a ↦ divTest (fs a) (x a) (Q a)) input encBool := by
  have h := divTest_polytime.comp (hfs.prod (hx.prod hQ))
  exact h

/-! ### The digit search -/

/-- `Nat.findGreatest` as a search of the reversed range. -/
theorem findGreatest_eq_find (P : ℕ → Prop) [DecidablePred P] (bound : ℕ) :
    Nat.findGreatest P bound =
      (((List.range (bound + 1)).reverse).find? fun i ↦ decide (P i)).getD 0 := by
  induction bound with
  | zero => by_cases h : P 0 <;> simp [h]
  | succ bound ih =>
    rw [Nat.findGreatest_succ, List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.find?_cons]
    split_ifs <;> simp_all

/-- The digit search as a search of the reversed range. -/
theorem digit_eq_find (fs : List ℚ) (e p M a : ℕ) : digit fs e p M a =
    (((List.range (p - 1 + 1)).reverse).find? fun t : ℕ ↦
      divTest fs ((a : ℚ) + (t : ℚ) * M) ((M : ℚ) ^ e * p)).getD 0 := by
  rw [digit, findGreatest_eq_find]
  simp only [Bool.decide_eq_true]

/-- The encoding of the loop parameters `(fs, e, p)`. -/
abbrev encPar : List ℚ × ℕ × ℕ ↪ List Bool := encPair encQVec (encPair encUnary encUnary)

/-- The encoding of the loop state `(M, a)`. -/
abbrev encState : ℕ × ℕ ↪ List Bool := encPair encNat encNat

/-- The encoding of the input of a step. -/
abbrev encStepIn : (List ℚ × ℕ × ℕ) × (ℕ × ℕ) ↪ List Bool := encPair encPar encState

/-- The digit search, as a function of the loop parameters and the state. -/
theorem digitAt_polytime : ComputableInPolyTime
    (fun y : (List ℚ × ℕ × ℕ) × (ℕ × ℕ) ↦ digit y.1.1 y.1.2.1 y.1.2.2 y.2.1 y.2.2)
    encStepIn encUnary := by
  simp only [digit_eq_find]
  have hfs : ComputableInPolyTime (fun w : ((List ℚ × ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ w.1.1.1)
      (encPair encStepIn encUnary) encQVec := by fun_prop
  have he : ComputableInPolyTime (fun w : ((List ℚ × ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ w.1.1.2.1)
      (encPair encStepIn encUnary) encUnary := by fun_prop
  have hp : ComputableInPolyTime (fun w : ((List ℚ × ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ w.1.1.2.2)
      (encPair encStepIn encUnary) encUnary := by fun_prop
  have hM : ComputableInPolyTime (fun w : ((List ℚ × ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ w.1.2.1)
      (encPair encStepIn encUnary) encNat := by fun_prop
  have ha : ComputableInPolyTime (fun w : ((List ℚ × ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ w.1.2.2)
      (encPair encStepIn encUnary) encNat := by fun_prop
  have ht : ComputableInPolyTime (fun w : ((List ℚ × ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ w.2)
      (encPair encStepIn encUnary) encUnary := by fun_prop
  have hx := rat_add' (rat_ofNat' ha) (rat_mul' (rat_ofUnary' ht) (rat_ofNat' hM))
  have hQ := rat_mul' (rat_pow' (rat_ofNat' hM) he) (rat_ofUnary' hp)
  have htest := divTest_polytime' hfs hx hQ
  have hlist : ComputableInPolyTime
      (fun y : (List ℚ × ℕ × ℕ) × (ℕ × ℕ) ↦ (List.range (y.1.2.2 - 1 + 1)).reverse)
      encStepIn (encList encUnary) := by fun_prop
  have h := optionGetDWithInput (findWithInput
    (test := fun (y : (List ℚ × ℕ × ℕ) × (ℕ × ℕ)) (t : ℕ) ↦
      divTest y.1.1 ((y.2.2 : ℚ) + (t : ℚ) * y.2.1) ((y.2.1 : ℚ) ^ y.1.2.1 * y.1.2.2))
    hlist htest) (const 0)
  exact h

/-- One lifting step. -/
theorem step_polytime : ComputableInPolyTime
    (fun y : (List ℚ × ℕ × ℕ) × (ℕ × ℕ) ↦ step y.1.1 y.1.2.1 y.1.2.2 y.2) encStepIn encState := by
  have hM : ComputableInPolyTime (fun y : (List ℚ × ℕ × ℕ) × (ℕ × ℕ) ↦ y.2.1)
      encStepIn encNat := by fun_prop
  have ha : ComputableInPolyTime (fun y : (List ℚ × ℕ × ℕ) × (ℕ × ℕ) ↦ y.2.2)
      encStepIn encNat := by fun_prop
  have hp : ComputableInPolyTime (fun y : (List ℚ × ℕ × ℕ) × (ℕ × ℕ) ↦ y.1.2.2)
      encStepIn encNat := unary_to_binary.comp (by fun_prop)
  have hd := unary_to_binary.comp digitAt_polytime
  have h := (binary_mul' hM hp).prod (binary_add' ha (binary_mul' hd hM))
  exact h

/-! ### The lifting loop -/

/-- A digit is at most `p - 1`. -/
theorem digit_le (fs : List ℚ) (e p M a : ℕ) : digit fs e p M a ≤ p - 1 :=
  Nat.findGreatest_le _

/-- The bit size of a power. -/
theorem size_pow_le (p k : ℕ) : Nat.size (p ^ (k + 1)) ≤ (k + 1) * Nat.size p := by
  refine Nat.size_le.mpr ?_
  calc p ^ (k + 1) < (2 ^ Nat.size p) ^ (k + 1) :=
        Nat.pow_lt_pow_left (Nat.lt_size_self p) (by lia)
    _ = 2 ^ ((k + 1) * Nat.size p) := by rw [← pow_mul, mul_comm]

/-- The invariant of the loop: the modulus is `p^{i+1}` and the residue is below it. -/
theorem step_inv (fs : List ℚ) (e p i : ℕ) (s : ℕ × ℕ) (h : s.1 = p ^ (i + 1) ∧ s.2 < s.1) :
    (step fs e p s).1 = p ^ (i + 1 + 1) ∧ (step fs e p s).2 < (step fs e p s).1 := by
  obtain ⟨h₁, h₂⟩ := h
  have hd := digit_le fs e p s.1 s.2
  refine ⟨by change s.1 * p = _; rw [h₁]; ring, ?_⟩
  simp only [step]
  have hp : 1 ≤ p := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp [h₁] at h₂
    · exact hp
  have : s.2 + digit fs e p s.1 s.2 * s.1 < s.1 + (p - 1) * s.1 :=
    Nat.add_lt_add_of_lt_of_le h₂ (Nat.mul_le_mul_right _ hd)
  calc s.2 + digit fs e p s.1 s.2 * s.1 < s.1 + (p - 1) * s.1 := this
    _ = s.1 * p := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by lia⟩
      simp only [Nat.add_sub_cancel]; ring

/-- The encoding of the input of `lift`. -/
abbrev encLiftIn : List ℚ × ℕ × ℕ × ℕ × ℕ ↪ List Bool :=
  encPair encQVec (encPair encNat (encPair encUnary (encPair encUnary encUnary)))

/-- The encoded input bounds `size Λ` and `m`. -/
theorem le_length_encLiftIn (z : List ℚ × ℕ × ℕ × ℕ × ℕ) :
    Nat.size z.2.1 ≤ (encLiftIn z).length ∧ z.2.2.2.1 ≤ (encLiftIn z).length := by
  simp only [encLiftIn, length_encPair, encNat_apply, Nat.size_eq_bits_len, encUnary_apply,
    List.length_replicate]
  lia

/-- The lifting loop runs in polynomial time. -/
theorem lift_polytime : ComputableInPolyTime
    (fun z : List ℚ × ℕ × ℕ × ℕ × ℕ ↦ lift z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    encLiftIn encNat := by
  have hm : ComputableInPolyTime (fun z : List ℚ × ℕ × ℕ × ℕ × ℕ ↦ z.2.2.2.1 + 2)
      encLiftIn encUnary := by fun_prop
  have hpar : ComputableInPolyTime
      (fun z : List ℚ × ℕ × ℕ × ℕ × ℕ ↦ (z.1, z.2.2.1, z.2.2.2.1 + 2)) encLiftIn encPar := by
    have h₁ : ComputableInPolyTime (fun z : List ℚ × ℕ × ℕ × ℕ × ℕ ↦ z.1)
        encLiftIn encQVec := by fun_prop
    have h₂ : ComputableInPolyTime (fun z : List ℚ × ℕ × ℕ × ℕ × ℕ ↦ z.2.2.1)
        encLiftIn encUnary := by fun_prop
    exact h₁.prod (h₂.prod hm)
  have hcount : ComputableInPolyTime (fun z : List ℚ × ℕ × ℕ × ℕ × ℕ ↦ Nat.size z.2.1)
      encLiftIn encUnary :=
    ComputableInPolyTime.binary_size.comp (by fun_prop)
  have hinit : ComputableInPolyTime
      (fun z : List ℚ × ℕ × ℕ × ℕ × ℕ ↦ (z.2.2.2.1 + 2, z.2.2.2.2 % (z.2.2.2.1 + 2)))
      encLiftIn encState := by
    have ha : ComputableInPolyTime (fun z : List ℚ × ℕ × ℕ × ℕ × ℕ ↦ z.2.2.2.2)
        encLiftIn encNat := unary_to_binary.comp (by fun_prop)
    have hp := unary_to_binary.comp hm
    exact hp.prod (binary_mod' ha hp)
  have hsize : PolyBounded (fun z ↦ (encLiftIn z).length)
      (fun z : List ℚ × ℕ × ℕ × ℕ × ℕ ↦ 3 * ((Nat.size z.2.1 + 1) * (z.2.2.2.1 + 2)) + 1) := by
    refine PolyBounded.of_forall_le 7 2 fun z ↦ ?_
    obtain ⟨h₁, h₂⟩ := le_length_encLiftIn z
    set N := (encLiftIn z).length
    have : (Nat.size z.2.1 + 1) * (z.2.2.2.1 + 2) ≤ (N + 1) * (N + 2) :=
      Nat.mul_le_mul (by lia) (by lia)
    nlinarith
  have hloop : ComputableInPolyTime (fun z : List ℚ × ℕ × ℕ × ℕ × ℕ ↦
      (step z.1 z.2.2.1 (z.2.2.2.1 + 2))^[Nat.size z.2.1]
        (z.2.2.2.1 + 2, z.2.2.2.2 % (z.2.2.2.1 + 2))) encLiftIn encState := by
    refine (iterateWith_spec
      (step := fun (par : List ℚ × ℕ × ℕ) (s : ℕ × ℕ) ↦ step par.1 par.2.1 par.2.2 s) hpar
      hcount
      hinit step_polytime (fun z i s ↦ s.1 = (z.2.2.2.1 + 2) ^ (i + 1) ∧ s.2 < s.1)
      (fun z ↦ ⟨by simp, Nat.mod_lt _ (by lia)⟩)
      (fun z i s _ hs ↦ step_inv _ _ _ _ _ hs) hsize ?_).1
    intro z i s hi hs
    obtain ⟨h₁, h₂⟩ := hs
    have hi' : i ≤ Nat.size z.2.1 := hi
    have hsz : Nat.size s.2 ≤ Nat.size s.1 := Nat.size_le_size h₂.le
    have hs1 : Nat.size s.1 ≤ (Nat.size z.2.1 + 1) * (z.2.2.2.1 + 2) := by
      rw [h₁]
      have hp : Nat.size (z.2.2.2.1 + 2) ≤ z.2.2.2.1 + 2 := Nat.size_le_self _
      exact (size_pow_le _ _).trans (Nat.mul_le_mul (by lia) hp)
    have hlen : (encState s).length = 2 * Nat.size s.1 + 1 + Nat.size s.2 := by
      simp only [encState, length_encPair, encNat_apply, Nat.size_eq_bits_len]
    change (encState s).length ≤ 3 * ((Nat.size z.2.1 + 1) * (z.2.2.2.1 + 2)) + 1
    lia
  have h := snd' hloop
  simp only [lift]
  exact h

/-- The lifting loop, on computed arguments. -/
@[fun_prop]
theorem lift_polytime' {α : Type} {input : α ↪ List Bool} {fs : α → List ℚ} {Λ e m a : α → ℕ}
    (hfs : ComputableInPolyTime fs input encQVec)
    (hΛ : ComputableInPolyTime Λ input encNat)
    (he : ComputableInPolyTime e input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (ha : ComputableInPolyTime a input encUnary) :
    ComputableInPolyTime (fun x ↦ lift (fs x) (Λ x) (e x) (m x) (a x)) input encNat := by
  have h := lift_polytime.comp (hfs.prod (hΛ.prod (he.prod (hm.prod ha))))
  exact h

/-! ### The search bound -/

/-- The bit size, in unary. -/
theorem size_polytime : ComputableInPolyTime Nat.size encNat encUnary :=
  ComputableInPolyTime.binary_size

/-- The bit size of a computed binary natural, in unary. -/
@[fun_prop]
theorem size_polytime' {α : Type} {input : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n input encNat) :
    ComputableInPolyTime (fun x ↦ Nat.size (n x)) input encUnary := by
  have h := size_polytime.comp hn
  exact h

/-- The sum of the absolute values of the integer coefficients. -/
theorem coeffBound_polytime : ComputableInPolyTime coeffBound encQVec encNat := by
  unfold coeffBound
  have hs : ComputableInPolyTime
      (fun fs : List ℚ ↦ ∑ i ∈ Finset.range fs.length, |fs.getD i 0|) encQVec encQ := by
    fun_prop
  have h := intBin_natAbs.comp (rat_num' (rat_mul' denProd_polytime hs))
  exact h

/-- The search bound, in unary. -/
theorem searchBound_polytime : ComputableInPolyTime (fun x : List ℚ × ℕ ↦ searchBound x.1 x.2)
    (encPair encQVec encNat) encUnary := by
  have hc : ComputableInPolyTime (fun x : List ℚ × ℕ ↦ coeffBound x.1)
      (encPair encQVec encNat) encNat := coeffBound_polytime.comp (fst _ _)
  unfold searchBound bitBound
  fun_prop

/-- The search bound of computed arguments, in unary. -/
@[fun_prop]
theorem searchBound_polytime' {α : Type} {input : α ↪ List Bool} {fs : α → List ℚ} {Λ : α → ℕ}
    (hfs : ComputableInPolyTime fs input encQVec)
    (hΛ : ComputableInPolyTime Λ input encNat) :
    ComputableInPolyTime (fun x ↦ searchBound (fs x) (Λ x)) input encUnary := by
  have h := searchBound_polytime.comp (hfs.prod hΛ)
  exact h

/-! ### The candidates and the roots -/

/-- All candidates. -/
theorem candidates_polytime : ComputableInPolyTime (fun x : List ℚ × ℕ ↦ candidates x.1 x.2)
    (encPair encQVec encNat) (encList encNat) := by
  unfold candidates
  fun_prop

/-- The final root test. -/
theorem isRootBelow_polytime : ComputableInPolyTime
    (fun y : (List ℚ × ℕ) × ℕ ↦ isRootBelow y.1.1 y.1.2 y.2)
    (encPair (encPair encQVec encNat) encNat) encBool := by
  unfold isRootBelow
  have hfs : ComputableInPolyTime (fun y : (List ℚ × ℕ) × ℕ ↦ y.1.1)
      (encPair (encPair encQVec encNat) encNat) encQVec := by fun_prop
  have hΛ : ComputableInPolyTime (fun y : (List ℚ × ℕ) × ℕ ↦ y.1.2)
      (encPair (encPair encQVec encNat) encNat) encNat := by fun_prop
  have hr : ComputableInPolyTime (fun y : (List ℚ × ℕ) × ℕ ↦ y.2)
      (encPair (encPair encQVec encNat) encNat) encNat := by fun_prop
  have h₁ := binary_lt' hr hΛ
  have h₂ := rat_beq' (evalAt_polytime' hfs (rat_ofNat' hr)) (const 0)
  have h := bool_and' h₁ h₂
  exact h

/-- The algorithm runs in polynomial time. -/
theorem intRoots_polytime : ComputableInPolyTime (fun x : List ℚ × ℕ ↦ intRoots x.1 x.2)
    (encPair encQVec encNat) (encList encNat) := by
  unfold intRoots
  have h := filterWithInput (test := fun (x : List ℚ × ℕ) (r : ℕ) ↦ isRootBelow x.1 x.2 r)
    candidates_polytime isRootBelow_polytime
  exact h

end Turnpike.IntRoots.Impl
