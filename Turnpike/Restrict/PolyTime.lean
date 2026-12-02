module

public import Turnpike.Restrict.PolyRound
public import Mathlib.Data.Nat.Size
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
public import Mathlib.Tactic.Linarith

/-!
# The restriction runs in polynomial time

`Impl.restrict` is the answer `result` of the basis after `m + 1` rounds of `step`
(`Turnpike.Restrict.Impl.restrict_polytime`). Each round is polynomial time jointly in the input
and the basis (`step_polytime`), and every basis the loop reaches is the standard basis or passed
the guard `okBasis` (at most `m` vectors of length `m` with entries at most
`S = (m + 1) 2^m (T₀ + 1) < 2^{2m + T₀ + 1}`), so its encoding has length `O(m² (m + T₀))`, cubic
in the encoded input, whose length is at least `m` and `T₀` (unary). cslib-frontier's
`iterateWith_spec` then certifies the loop. This holds on every input; nothing here uses the
correctness of the algorithm.
-/

public section

open Background

namespace Turnpike.Restrict

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Reachable bases -/

/-- A basis returned by a round passed the guard. -/
theorem okBasis_of_next {m T₀ : ℕ} {eqs : MatSys} {D D' : ZMat}
    (h : next m T₀ eqs D = some D') : okBasis m T₀ D' = true := by
  unfold next nextWith at h
  cases hch : solveSys m (primalSys m T₀ eqs (proj m D)) with
  | none => rw [hch] at h; simp at h
  | some ch =>
    rw [hch] at h
    simp only [Option.elim] at h
    cases hp : primalPoint m T₀ (proj m D) ch with
    | some c => rw [hp] at h; simp at h
    | none =>
      rw [hp] at h
      simp only [Option.elim, dualNext] at h
      cases hdch : solveSys m (dualSys m (proj m D) ch.2.1) with
      | none => rw [hdch] at h; simp at h
      | some dch =>
        rw [hdch] at h
        simp only at h
        cases hc : dualPoint m T₀ D.length ch.1 dch with
        | none => rw [hc] at h; simp at h
        | some c =>
          rw [hc] at h
          simp only [guardB] at h
          split_ifs at h with hok
          obtain rfl := Option.some.inj h
          exact hok

/-! ### Sizes -/

theorem length_encList_le' {β : Type} (enc : β ↪ List Bool) (l : List β) {b : ℕ}
    (h : ∀ a ∈ l, (enc a).length ≤ b) : (encList enc l).length ≤ l.length * (2 * b + 1) := by
  rw [length_encList]
  have : ∀ x ∈ l.map fun a ↦ 2 * (enc a).length + 1, x ≤ 2 * b + 1 := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    have := h a ha
    omega
  have := List.sum_le_length_nsmul _ _ this
  simpa using this

/-- An integer matrix with at most `m` rows of length at most `m` and entries below `2^k`. -/
theorem length_encZMat_le {D : ZMat} {m k : ℕ} (hlen : D.length ≤ m)
    (hrow : ∀ w ∈ D, w.length ≤ m) (hent : ∀ w ∈ D, ∀ e ∈ w, e.natAbs < 2 ^ k) :
    (encZMat D).length ≤ m * (2 * (m * (2 * (k + 1) + 1)) + 1) := by
  have hrowlen : ∀ w ∈ D, (encList encIntBin w).length ≤ m * (2 * (k + 1) + 1) := by
    intro w hw
    have := length_encList_le' encIntBin w (b := k + 1) fun e he ↦ by
      rw [length_encIntBin]
      have := Nat.size_le.2 (hent w hw e he)
      omega
    exact this.trans (Nat.mul_le_mul_right _ (hrow w hw))
  exact (length_encList_le' (encList encIntBin) D hrowlen).trans (Nat.mul_le_mul_right _ hlen)

theorem natAbs_lt_of_okBasis {m T₀ : ℕ} {D : ZMat} (h : okBasis m T₀ D = true) :
    ∀ w ∈ D, ∀ e ∈ w, e.natAbs < 2 ^ (2 * m + T₀ + 1) := by
  simp only [okBasis, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  intro w hw e he
  have h1 := (h.2 w hw).2 e he
  have h2 : (e.natAbs : ℚ) ≤ (((m + 1) * 2 ^ m * (T₀ + 1) : ℕ) : ℚ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    push_cast
    exact h1
  have h3 : e.natAbs ≤ (m + 1) * 2 ^ m * (T₀ + 1) := by exact_mod_cast h2
  have hm : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
  have hT : T₀ + 1 ≤ 2 ^ T₀ := Nat.lt_two_pow_self
  have h4 : (m + 1) * 2 ^ m * (T₀ + 1) ≤ 2 ^ m * 2 ^ m * 2 ^ T₀ := by
    gcongr
  have h5 : 2 ^ m * 2 ^ m * 2 ^ T₀ < 2 ^ (2 * m + T₀ + 1) := by
    rw [show 2 * m + T₀ + 1 = m + m + T₀ + 1 by ring, pow_succ, pow_add, pow_add]
    have : 0 < 2 ^ m * 2 ^ m * 2 ^ T₀ := by positivity
    omega
  omega

theorem natAbs_lt_of_idBasis {m k : ℕ} :
    ∀ w ∈ idBasis m, ∀ e ∈ w, e.natAbs < 2 ^ (k + 1) := by
  intro w hw e he
  simp only [idBasis, List.mem_map, List.mem_range] at hw
  obtain ⟨j, -, rfl⟩ := hw
  simp only [vecZ, List.mem_map, List.mem_range] at he
  obtain ⟨i, -, rfl⟩ := he
  have : 2 ≤ 2 ^ (k + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  split_ifs <;> simp

theorem le_length_encInput (p : ℕ × ℕ × MatSys) :
    p.1 ≤ (encInput p).length ∧ p.2.1 ≤ (encInput p).length := by
  simp only [encInput, length_encPair, encUnary_apply, List.length_replicate]
  omega

/-! ### The loop -/

/-- The loop runs in polynomial time. -/
theorem loop_polytime :
    ComputableInPolyTime (fun p : ℕ × ℕ × MatSys ↦
      (step p.1 p.2.1 p.2.2)^[p.1 + 1] (idBasis p.1)) encInput encZMat := by
  set B : ℕ × ℕ × MatSys → ℕ := fun p ↦
    p.1 * (2 * (p.1 * (2 * (2 * p.1 + p.2.1 + 1 + 1) + 1)) + 1) with hB
  have hpoly : PolyBounded (fun p ↦ (encInput p).length) B := by
    refine PolyBounded.of_forall_le 23 3 fun p ↦ ?_
    obtain ⟨h1, h2⟩ := le_length_encInput p
    set N := (encInput p).length
    have hmono : B p ≤ N * (2 * (N * (2 * (2 * N + N + 1 + 1) + 1)) + 1) := by
      simp only [hB]; gcongr
    refine hmono.trans ?_
    nlinarith [Nat.zero_le N, Nat.zero_le (N * N), Nat.zero_le (N * N * N)]
  refine (iterateWith_spec (par := id) (count := fun p : ℕ × ℕ × MatSys ↦ p.1 + 1)
    (init := fun p ↦ idBasis p.1) (step := fun p D ↦ step p.1 p.2.1 p.2.2 D) id' (by fun_prop)
    (idBasis_polytime.comp (fst _ _)) step_polytime
    (fun p _ D ↦ D = idBasis p.1 ∨ okBasis p.1 p.2.1 D = true) (fun _ ↦ Or.inl rfl) ?_ hpoly
    ?_).1
  · intro p i D _ hD
    change step p.1 p.2.1 p.2.2 D = idBasis p.1 ∨ okBasis p.1 p.2.1 (step p.1 p.2.1 p.2.2 D) = true
    unfold step
    cases hn : next p.1 p.2.1 p.2.2 D with
    | none => exact hD
    | some D' => exact Or.inr (okBasis_of_next hn)
  · intro p i D _ hD
    change (encZMat D).length ≤ B p
    rcases hD with rfl | hD
    · exact length_encZMat_le (by simp [idBasis]) (fun w hw ↦ by
        simp only [idBasis, List.mem_map, List.mem_range] at hw
        obtain ⟨j, -, rfl⟩ := hw
        simp [vecZ]) natAbs_lt_of_idBasis
    · have := length_encZMat_le (m := p.1) (k := 2 * p.1 + p.2.1 + 1)
        (by simp only [okBasis, Bool.and_eq_true, decide_eq_true_eq] at hD; exact hD.1)
        (fun w hw ↦ by
          simp only [okBasis, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hD
          exact (hD.2 w hw).1.le) (natAbs_lt_of_okBasis hD)
      exact this

end Turnpike.Restrict
