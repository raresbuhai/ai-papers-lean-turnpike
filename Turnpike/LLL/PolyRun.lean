module

public import Turnpike.LLL.PolyLoop

/-!
# Polynomial time of the passes

The passes iterate `step` from the identity `fuel d e` times, a unary count computed from the
input. Every pass returns its own state, the same basis with the flag set, or a `d × d` table that
passed the bound check against `bmax d e = 2 ^ E` (or that table with two columns swapped), so one
pass grows the encoded state by at most a polynomial `growth d L` in `d` and the encoded length
`L` of `H` (`length_step_le`). cslib-frontier's bounded-growth iteration rule then gives
`run_polytime`, on every input. With the straight-line input scaling and output lengths, this
gives `Impl.lll_polytime` (`Turnpike/LLL/Main.lean`).
-/

@[expose] public section

open Background

namespace Turnpike.LLL.Impl

open Finset Cslib Cslib.Circuits Turing.MultiTapeTM

attribute [local fun_prop] intPow'

/-- The encoded length of a `d × d` table with entries of absolute value at most `2 ^ E`. -/
theorem length_encZMat_tab_le {d E : ℕ} {f : ℕ → ℕ → ℤ}
    (h : ∀ a < d, ∀ b < d, |f a b| ≤ 2 ^ E) :
    (encZMat (tabulateTable d d f)).length ≤ d * (2 * (d * (2 * (E + 2) + 1)) + 1) := by
  refine (length_encList_le (encList encIntBin) _ (b := d * (2 * (E + 2) + 1))
    fun row hrow ↦ ?_).trans (by simp)
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hrow
  refine length_encList_le_of_abs (by simp) fun z hz ↦ ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
  exact h a (List.mem_range.1 ha) b (List.mem_range.1 hb)

/-- The growth bound of one pass. -/
def growth (d L : ℕ) : ℕ :=
  2 * (d * (2 * (d * (2 * ((d + 1) * (d + 1) * (d + L + 1) + 2) + 1)) + 1)) + 2

theorem length_step_le (d : ℕ) (H : ZMat) (s : ZMat × Bool) :
    (encPair encZMat encBool (step (d, H, bmax d (expo d H)) s)).length ≤
      (encPair encZMat encBool s).length + growth d (encZMat H).length := by
  set E := (d + 1) * (d + 1) * (d + (encZMat H).length + 1) with hE
  set M := bmax d (expo d H) with hM
  have hM' : M = 2 ^ E := rfl
  have hM0 : 0 ≤ M := by rw [hM']; positivity
  have htab : ∀ f : ℕ → ℕ → ℤ, (∀ a < d, ∀ b < d, |f a b| ≤ M) → ∀ c : Bool,
      (encPair encZMat encBool (tabulateTable d d f, c)).length ≤ growth d (encZMat H).length := by
    intro f hf c
    have := length_encZMat_tab_le (E := E) (by rw [← hM']; exact hf)
    rw [length_encPair]
    have hc : (encBool c).length = 1 := by cases c <;> rfl
    simp only [hc, growth]
    rw [← hE]
    omega
  obtain ⟨B, done⟩ := s
  cases done with
  | true => simp [step]
  | false =>
    simp only [step, Bool.false_eq_true, ↓reduceIte, afterReduce]
    by_cases hb : bounded M (reduced d H B) = true
    · simp only [hb, ↓reduceIte]
      have hent : ∀ a b, |ent (reduced d H B) a b| ≤ M := fun a b ↦
        rowEntry_rel_of_mem (P := fun z ↦ |z| ≤ M) (by simpa using hM0)
          (fun row hrow z hz ↦ le_of_bounded hb hrow hz) a b
      cases violation d (deltas d (gram d H (reduced d H B))) (lams d (gram d H (reduced d H B)))
      with
      | none =>
        simp only [Option.elim]
        refine le_trans ?_ (Nat.le_add_left _ _)
        unfold reduced reduce
        refine htab _ (fun a ha b hb ↦ ?_) true
        have := hent a b
        unfold reduced reduce at this
        rw [ent_tab _ ha hb] at this
        exact this
      | some k =>
        simp only [Option.elim]
        refine le_trans ?_ (Nat.le_add_left _ _)
        exact htab _ (fun a _ b _ ↦ hent _ _) false
    · simp only [Bool.not_eq_true] at hb
      rw [hb]
      simp only [Bool.false_eq_true, ↓reduceIte, length_encPair]
      have : (encBool true).length = (encBool false).length := rfl
      omega

theorem growth_le (d L n : ℕ) (hd : d ≤ n) (hL : L ≤ n) : growth d L ≤ growth n n := by
  unfold growth
  gcongr

/-- **The passes run in polynomial time on every input.** -/
theorem run_polytime : ComputableInPolyTime (fun p : ℕ × ZMat ↦ run p.1 p.2)
    (encPair encUnary encZMat) (encPair encZMat encBool) := by
  set enc := encPair encUnary encZMat
  have hlen : ComputableInPolyTime (fun p : ℕ × ZMat ↦ (encZMat p.2).length) enc encUnary :=
    (ComputableInPolyTime.encoding_length encZMat).comp (ComputableInPolyTime.snd _ _)
  have hexpo : ComputableInPolyTime (fun p : ℕ × ZMat ↦ expo p.1 p.2) enc encUnary := by
    unfold expo
    fun_prop
  have hpar : ComputableInPolyTime (fun p : ℕ × ZMat ↦ (p.1, p.2, bmax p.1 (expo p.1 p.2))) enc
      (encPair encUnary (encPair encZMat encIntBin)) := by
    unfold bmax
    fun_prop
  have hcount : ComputableInPolyTime (fun p : ℕ × ZMat ↦ fuel p.1 (expo p.1 p.2)) enc encUnary := by
    unfold fuel
    fun_prop
  have hinit : ComputableInPolyTime (fun p : ℕ × ZMat ↦ (ident p.1, false)) enc
      (encPair encZMat encBool) := by
    have := ident_polytime
    fun_prop
  have hsize : ∀ p : ℕ × ZMat, p.1 ≤ (enc p).length ∧ (encZMat p.2).length ≤ (enc p).length := by
    intro p
    simp only [enc, length_encPair]
    have : (encUnary p.1).length = p.1 := by simp [encUnary_apply]
    omega
  have hgrowth : PolyBounded (fun p ↦ (enc p).length)
      fun p : ℕ × ZMat ↦ growth p.1 (encZMat p.2).length :=
    (PolyBounded.of_polynomiallyBounded (fun p ↦ (enc p).length) (bound := fun n ↦ growth n n)
      (by unfold growth; fun_prop)).mono fun p ↦ growth_le _ _ _ (hsize p).1 (hsize p).2
  have h := ComputableInPolyTime.iterateWith_of_bounded_growth hpar hcount
    hinit step_polytime hgrowth fun p s ↦ length_step_le p.1 p.2 s
  exact h

end Turnpike.LLL.Impl
