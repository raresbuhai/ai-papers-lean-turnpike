module

public import Turnpike.LLL.Minors
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Size bounds for integer Gram matrices

* `delta_intCast`, `one_le_delta`: the leading minors of an integer matrix are integers, so they
  are at least `1` when the matrix is positive definite; `abs_delta_le`: Leibniz's bound
  `|Δ_k| ≤ k! K^k` for entries bounded by `K`.
* `phi`, the product `∏_{t<n} Δ_{t+1}` of the leading minors, the potential of the reduction.
  For a positive definite integer matrix it is at least `1` and bounds every `Δ_t` and every
  squared Gram–Schmidt length (`one_le_phi`, `delta_le_phi`, `gsD_le_phi`).
* `sq_le_qf_mul`: a coordinate of a vector is bounded by its length in a positive definite integer
  metric `H`: `x_c² ≤ (xᵀ H x) · n! K^n`. With `v` the Cramer solution of `H v = det H · e_c`,
  Cauchy–Schwarz (`cs_dot`) gives `(det H · x_c)² ≤ (det H · v_c)(xᵀ H x)`; `det H ≥ 1` and
  `v_c` is a minor of `H`.
-/

@[expose] public section

namespace Turnpike.LLL

open Finset Matrix

variable {n : ℕ}

/-- The potential `∏_{t<n} Δ_{t+1}`. -/
def phi (n : ℕ) (A : ℕ → ℕ → ℚ) : ℚ :=
  ∏ t ∈ range n, delta A (t + 1)

/-- The leading minors of an integer matrix are integers. -/
theorem delta_intCast (H : ℕ → ℕ → ℤ) (k : ℕ) :
    delta (fun a b ↦ (H a b : ℚ)) k = ((Matrix.of fun a b : Fin k ↦ H a b).det : ℚ) := by
  rw [Int.cast_det]
  rfl

theorem one_le_delta {H : ℕ → ℕ → ℤ} (hH : IsPD n (fun a b ↦ (H a b : ℚ))) {k : ℕ}
    (hk : k ≤ n) : 1 ≤ delta (fun a b ↦ (H a b : ℚ)) k := by
  have hpos := hH.delta_pos hk
  rw [delta_intCast] at hpos ⊢
  have : (0 : ℤ) < (Matrix.of fun a b : Fin k ↦ H a b).det := by exact_mod_cast hpos
  exact_mod_cast this

/-- Leibniz's bound on a leading minor. -/
theorem abs_delta_le (A : ℕ → ℕ → ℚ) {K : ℚ} {k : ℕ} (hAK : ∀ a < k, ∀ b < k, |A a b| ≤ K) :
    |delta A k| ≤ k.factorial * K ^ k := by
  have := Matrix.det_le (A := Matrix.of fun a b : Fin k ↦ A a b) (abv := AbsoluteValue.abs)
    (x := K) fun a b ↦ hAK a a.isLt b b.isLt
  calc |delta A k| = AbsoluteValue.abs (Matrix.of fun a b : Fin k ↦ A a b).det := rfl
    _ ≤ _ := this
    _ = _ := by simp [Fintype.card_fin, nsmul_eq_mul]

theorem one_le_phi {H : ℕ → ℕ → ℤ} (hH : IsPD n (fun a b ↦ (H a b : ℚ))) :
    1 ≤ phi n (fun a b ↦ (H a b : ℚ)) :=
  one_le_prod₀ fun t ht ↦ one_le_delta hH (by simp at ht; omega)

theorem delta_le_phi {H : ℕ → ℕ → ℤ} (hH : IsPD n (fun a b ↦ (H a b : ℚ))) {t : ℕ}
    (ht : t < n) : delta (fun a b ↦ (H a b : ℚ)) (t + 1) ≤ phi n (fun a b ↦ (H a b : ℚ)) := by
  unfold phi
  rw [← mul_prod_erase _ _ (mem_range.2 ht)]
  have h1 : 1 ≤ ∏ s ∈ (range n).erase t, delta (fun a b ↦ (H a b : ℚ)) (s + 1) :=
    one_le_prod₀ fun s hs ↦ one_le_delta hH (by simp at hs; omega)
  have h2 := one_le_delta hH (k := t + 1) (by omega)
  nlinarith

theorem gsD_le_phi {H : ℕ → ℕ → ℤ} (hH : IsPD n (fun a b ↦ (H a b : ℚ))) {t : ℕ}
    (ht : t < n) : gsD (fun a b ↦ (H a b : ℚ)) t ≤ phi n (fun a b ↦ (H a b : ℚ)) := by
  refine le_trans ?_ (delta_le_phi hH ht)
  unfold gsD
  have h1 := one_le_delta hH (k := t) (by omega)
  have h2 := one_le_delta hH (k := t + 1) (by omega)
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- Leibniz's bound on the potential. -/
theorem phi_le {A : ℕ → ℕ → ℚ} (hA : IsPD n A) {K : ℚ} (hK : 1 ≤ K)
    (hAK : ∀ a < n, ∀ b < n, |A a b| ≤ K) : phi n A ≤ (n.factorial * K ^ n) ^ n := by
  unfold phi
  have hle : ∀ t ∈ range n, delta A (t + 1) ≤ (n.factorial : ℚ) * K ^ n := by
    intro t ht
    have ht' : t + 1 ≤ n := by simp at ht; omega
    calc delta A (t + 1) ≤ |delta A (t + 1)| := le_abs_self _
      _ ≤ (t + 1).factorial * K ^ (t + 1) :=
          abs_delta_le A fun a ha b hb ↦ hAK a (by omega) b (by omega)
      _ ≤ n.factorial * K ^ n := by
          gcongr
  calc ∏ t ∈ range n, delta A (t + 1) ≤ ∏ _t ∈ range n, ((n.factorial : ℚ) * K ^ n) :=
        prod_le_prod₀ (fun t ht ↦ (hA.delta_pos (by simp at ht; omega)).le) hle
    _ = _ := by rw [prod_const, card_range]

/-- **Cauchy–Schwarz** for a positive definite matrix. -/
theorem cs_dot {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (hM : Mᵀ = M)
    (hpos : ∀ v, v ≠ 0 → 0 < v ⬝ᵥ (M *ᵥ v)) (u x : Fin m → ℚ) :
    (u ⬝ᵥ (M *ᵥ x)) ^ 2 ≤ (u ⬝ᵥ (M *ᵥ u)) * (x ⬝ᵥ (M *ᵥ x)) := by
  have hsym : x ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ (M *ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]
  have hpsd : ∀ v, 0 ≤ v ⬝ᵥ (M *ᵥ v) := fun v ↦ by
    by_cases hv : v = 0
    · simp [hv]
    · exact (hpos v hv).le
  by_cases hu : u = 0
  · simp [hu]
  have hα := hpos u hu
  set α := u ⬝ᵥ (M *ᵥ u)
  set β := u ⬝ᵥ (M *ᵥ x)
  set γ := x ⬝ᵥ (M *ᵥ x)
  have key := hpsd (α • x - β • u)
  simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, hsym] at key
  have h2 : 0 ≤ α * (α * γ - β ^ 2) := by
    have : α * (α * γ - β ^ 2) = α * (α * γ) - α * (β * β) - (β * (α * β) - β * (β * α)) := by
      ring
    rw [this]
    linarith
  have := (mul_nonneg_iff_of_pos_left hα).mp h2
  nlinarith

/-- **Coordinates of short vectors.** In a positive definite integer metric `H` with entries at
most `K ≥ 1`, `x_c² ≤ (xᵀ H x) · n! K^n`. -/
theorem sq_le_qf_mul (H : ℕ → ℕ → ℤ) (hH : IsPD n (fun a b ↦ (H a b : ℚ))) {K : ℚ}
    (hK : 1 ≤ K) (hHK : ∀ a < n, ∀ b < n, |(H a b : ℚ)| ≤ K) (x : ℕ → ℚ) {c : ℕ}
    (hc : c < n) : x c ^ 2 ≤ qf n (fun a b ↦ (H a b : ℚ)) x * (n.factorial * K ^ n) := by
  set M := toM n (fun a b ↦ (H a b : ℚ)) with hM_def
  have hMt : Mᵀ = M := by
    ext a b
    simp [hM_def, toM, hH.1 a a.isLt b b.isLt]
  have hMpos : ∀ v, v ≠ 0 → 0 < v ⬝ᵥ (M *ᵥ v) := by
    intro v hv
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have := hH.2 (ofV v) ⟨i, i.isLt, by simpa [ofV] using hi⟩
    rwa [qf_eq_dot, toV_ofV] at this
  have hdet : M.det = delta (fun a b ↦ (H a b : ℚ)) n := rfl
  have hdpos : 0 < M.det := hdet ▸ hH.delta_pos le_rfl
  have hdge : 1 ≤ M.det := hdet ▸ one_le_delta hH le_rfl
  set e : Fin n → ℚ := Pi.single ⟨c, hc⟩ 1 with he_def
  set v := M.cramer e with hv_def
  have hv : M *ᵥ v = M.det • e := mulVec_cramer M e
  set X := toV n x with hX_def
  have hβ : v ⬝ᵥ (M *ᵥ X) = M.det * x c := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hMt, dotProduct_comm, hv, dotProduct_smul,
      smul_eq_mul, he_def]
    simp [hX_def, toV]
  have hα : v ⬝ᵥ (M *ᵥ v) = M.det * v ⟨c, hc⟩ := by
    rw [hv, dotProduct_smul, smul_eq_mul, he_def]
    simp
  have hγ : qf n (fun a b ↦ (H a b : ℚ)) x = X ⬝ᵥ (M *ᵥ X) := qf_eq_dot _ _ _
  have hcs := cs_dot M hMt hMpos v X
  rw [hβ, hα, ← hγ] at hcs
  have hγ0 : 0 ≤ qf n (fun a b ↦ (H a b : ℚ)) x := by
    rw [hγ]
    by_cases hX : X = 0
    · simp [hX]
    · exact (hMpos X hX).le
  have hvc : v ⟨c, hc⟩ ≤ n.factorial * K ^ n := by
    rw [hv_def, cramer_apply]
    refine le_trans (le_abs_self _) ?_
    have := Matrix.det_le (A := M.updateCol ⟨c, hc⟩ e) (abv := AbsoluteValue.abs) (x := K)
      fun i j ↦ by
        rw [updateCol_apply]
        split_ifs
        · rw [he_def]
          by_cases hi : i = ⟨c, hc⟩
          · simp [hi, hK]
          · simp [hi]
            linarith
        · simpa [hM_def, toM] using hHK i i.isLt j j.isLt
    simpa [Fintype.card_fin, nsmul_eq_mul] using this
  set γ := qf n (fun a b ↦ (H a b : ℚ)) x
  have h1 : M.det * (M.det * x c ^ 2) ≤ M.det * (v ⟨c, hc⟩ * γ) := by nlinarith
  have h2 := le_of_mul_le_mul_left h1 hdpos
  have h3 : x c ^ 2 ≤ M.det * x c ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hdge
  have h4 : v ⟨c, hc⟩ * γ ≤ n.factorial * K ^ n * γ := mul_le_mul_of_nonneg_right hvc hγ0
  linarith

end Turnpike.LLL
