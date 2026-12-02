module

public import Turnpike.Restrict.Step

/-!
# The loop

Each round either stops or moves to a strictly shorter basis satisfying the invariant
(`next_some`); a stopping round gives a correct answer (`next_none`). Starting from the standard
basis (`inv_idBasis`), after `m + 1` rounds the basis has stopped moving (`iterate_inv`), so
`Impl.restrict` returns the answer of a stopping round (`restrict_eq_result`).
-/

public section

open Background

namespace Turnpike.Restrict

open Matrix

variable {m T₀ : ℕ} {eqs : MatSys}

/-- **A moving round preserves the invariant and shrinks the basis.** -/
theorem next_some {D D' : ZMat} (hinv : Inv m T₀ eqs D)
    (h : next m T₀ eqs D = some D') : Inv m T₀ eqs D' ∧ D'.length < D.length := by
  unfold next nextWith at h
  cases hch : solveSys m (primalSys m T₀ eqs (proj m D)) with
  | none => rw [hch] at h; simp at h
  | some ch =>
    obtain ⟨x₀, dirs, free⟩ := ch
    rw [hch] at h
    simp only [Option.elim] at h
    cases hp : primalPoint m T₀ (proj m D) (x₀, dirs, free) with
    | some c => rw [hp] at h; simp at h
    | none =>
      rw [hp] at h
      simp only [Option.elim, dualNext] at h
      cases hdch : solveSys m (dualSys m (proj m D) dirs) with
      | none => rw [hdch] at h; simp at h
      | some dch =>
        obtain ⟨y₀, ydirs, yfree⟩ := dch
        rw [hdch] at h
        simp only at h
        cases hc : dualPoint m T₀ D.length x₀ (y₀, ydirs, yfree) with
        | none => rw [hc] at h; simp at h
        | some c =>
          rw [hc] at h
          simp only [guardB] at h
          split_ifs at h
          obtain rfl := Option.some.inj h
          have := lll_step hinv hch hdch hc
          exact ⟨this.1, this.2.2⟩

/-- **A stopping round answers correctly.** -/
theorem next_none (hT₀ : 0 < T₀) {D : ZMat} (hinv : Inv m T₀ eqs D)
    (h : next m T₀ eqs D = none) :
    (result m T₀ eqs D = none → ∀ v, ¬ Req m T₀ eqs v) ∧
      ∀ B Gs, result m T₀ eqs D = some (B, Gs) → B = D ∧ InAff m T₀ eqs (matOf m m Gs) ∧
        (∀ x : Fin m → ℚ, (∀ w ∈ D, ∑ i, ((intVecOf m w i : ℤ) : ℚ) * x i = 0) →
          matOf m m Gs *ᵥ x = 0) ∧
        (∀ x ∈ Submodule.span ℚ (Set.range (cols m D)), x ≠ 0 →
          0 < x ⬝ᵥ (matOf m m Gs *ᵥ x)) := by
  unfold next nextWith at h
  unfold result resultWith
  cases hch : solveSys m (primalSys m T₀ eqs (proj m D)) with
  | none =>
    simp only [Option.elim]
    exact ⟨fun _ ↦ no_req_of_chart_none hinv hch, fun _ _ h' ↦ by simp at h'⟩
  | some ch =>
    obtain ⟨x₀, dirs, free⟩ := ch
    rw [hch] at h
    simp only [Option.elim] at h ⊢
    cases hp : primalPoint m T₀ (proj m D) (x₀, dirs, free) with
    | some c =>
      refine ⟨fun h' ↦ by simp at h', fun B Gs h' ↦ ?_⟩
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact ⟨rfl, primal_answer hinv hch hp⟩
    | none =>
      exfalso
      rw [hp] at h
      simp only [Option.elim, dualNext] at h
      obtain ⟨-, y₀, ydirs, yfree, c, hdch, hc⟩ := dual_exists hT₀ hinv hch hp
      rw [hdch] at h
      simp only at h
      rw [hc] at h
      simp only [guardB] at h
      rw [ite_eq_left (lll_step hinv hch hdch hc).2.1] at h
      simp at h

/-! ### The standard basis -/

@[simp] theorem length_idBasis (m : ℕ) : (idBasis m).length = m := by simp [idBasis]

theorem cols_idBasis (m : ℕ) (k : Fin (idBasis m).length) (i : Fin m) :
    cols m (idBasis m) k i = if (i : ℕ) = k then 1 else 0 := by
  have h1 : (idBasis m)[(k : ℕ)] = vecZ m fun i ↦ if i = (k : ℕ) then 1 else 0 := by
    simp [idBasis]
  change ((intVecOf m (idBasis m)[(k : ℕ)] i : ℤ) : ℚ) = _
  rw [h1, intVecOf, getD_vecZ _ i.isLt]
  split_ifs <;> simp

/-- The standard basis satisfies the invariant. -/
theorem inv_idBasis (m T₀ : ℕ) (eqs : MatSys) : Inv m T₀ eqs (idBasis m) := by
  refine ⟨by simp, ?_, fun v _ ↦ ?_⟩
  · refine Fintype.linearIndependent_iff.2 fun g hg k ↦ ?_
    have hk : (k : ℕ) < m := by simpa using k.isLt
    have := congrFun hg ⟨k, hk⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cols_idBasis, Pi.zero_apply,
      mul_ite, mul_one, mul_zero] at this
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by
      rw [ite_eq_right (fun h ↦ hj (Fin.ext h.symm))]) (by simp)] at this
    simpa using this
  · refine ⟨fun k ↦ v ⟨k, by simpa using k.isLt⟩, ?_⟩
    funext i
    rw [bmat_mulVec, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, cols_idBasis, mul_ite, mul_one, mul_zero]
    have hi : (i : ℕ) < (idBasis m).length := by simp
    rw [Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hj ↦ by
      rw [ite_eq_right (fun h ↦ hj (Fin.ext h.symm))]) (by simp)]
    simp

/-! ### The iteration -/

/-- After `i` rounds: the invariant holds, and either the basis has stopped moving or it has at
most `m - i` vectors. -/
theorem iterate_inv (i : ℕ) :
    Inv m T₀ eqs ((step m T₀ eqs)^[i] (idBasis m)) ∧
      (next m T₀ eqs ((step m T₀ eqs)^[i] (idBasis m)) = none ∨
        ((step m T₀ eqs)^[i] (idBasis m)).length + i ≤ m) := by
  induction i with
  | zero => exact ⟨inv_idBasis m T₀ eqs, Or.inr (by simp)⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    set D := (step m T₀ eqs)^[i] (idBasis m)
    obtain ⟨hinv, hor⟩ := ih
    cases hn : next m T₀ eqs D with
    | none =>
      have : step m T₀ eqs D = D := by simp [step, hn]
      rw [this]
      exact ⟨hinv, Or.inl hn⟩
    | some D' =>
      have : step m T₀ eqs D = D' := by simp [step, hn]
      rw [this]
      obtain ⟨hinv', hlt⟩ := next_some hinv hn
      refine ⟨hinv', Or.inr ?_⟩
      rcases hor with h | h
      · rw [hn] at h; simp at h
      · omega

/-- **The loop ends in a stopping round.** -/
theorem restrict_eq_result :
    Inv m T₀ eqs ((step m T₀ eqs)^[m + 1] (idBasis m)) ∧
      next m T₀ eqs ((step m T₀ eqs)^[m + 1] (idBasis m)) = none ∧
      Impl.restrict m T₀ eqs = result m T₀ eqs ((step m T₀ eqs)^[m + 1] (idBasis m)) := by
  obtain ⟨hinv, hor⟩ := iterate_inv (eqs := eqs) (m + 1)
  refine ⟨hinv, ?_, rfl⟩
  rcases hor with h | h
  · exact h
  · omega

end Turnpike.Restrict
