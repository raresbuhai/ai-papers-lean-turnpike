module

public import Turnpike.Restrict.Algorithm
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

/-!
# The constants of the restriction

Signs and sizes of `S`, `δ`, `a`, `γ` (`Turnpike/Restrict/Algorithm.lean`), and the inequality that
makes the retained span proper: `d² d! S^{d + 1} δ < 1` for `d ≤ m` (`properness_lt_one`).
-/

public section

namespace Turnpike.Restrict

variable {m T₀ : ℕ}

theorem one_le_bigS : 1 ≤ bigS m T₀ := by
  unfold bigS
  have h1 : (1 : ℚ) ≤ (m : ℚ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℚ) ≤ m)]
  have h2 : (1 : ℚ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have h3 : (1 : ℚ) ≤ (T₀ : ℚ) + 1 := by linarith [(Nat.cast_nonneg T₀ : (0 : ℚ) ≤ T₀)]
  calc (1 : ℚ) = 1 * 1 * 1 := by norm_num
    _ ≤ ((m : ℚ) + 1) * 2 ^ m * ((T₀ : ℚ) + 1) := by gcongr

theorem bigS_pos : 0 < bigS m T₀ := lt_of_lt_of_le one_pos one_le_bigS

theorem delta_pos : 0 < delta m T₀ := by
  unfold delta
  have := bigS_pos (m := m) (T₀ := T₀)
  positivity

theorem delta_le : delta m T₀ ≤ 1 / 2 := by
  unfold delta
  have h1 : (1 : ℚ) ≤ ((m : ℚ) + 1) * bigS m T₀ := by
    have := one_le_bigS (m := m) (T₀ := T₀)
    have : (1 : ℚ) ≤ (m : ℚ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℚ) ≤ m)]
    nlinarith
  have h2 : (1 : ℚ) ≤ (((m : ℚ) + 1) * bigS m T₀) ^ (m + 2) := one_le_pow₀ h1
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem aC_pos : 0 < aC m T₀ := by unfold aC; have := delta_pos (m := m) (T₀ := T₀); positivity

theorem two_aC : 2 * aC m T₀ = delta m T₀ / 4 := by unfold aC; ring

theorem gammaC_pos : 0 < gammaC m T₀ := by
  unfold gammaC; have := delta_pos (m := m) (T₀ := T₀); positivity

theorem gammaC_le_one : gammaC m T₀ ≤ 1 := by
  unfold gammaC
  have := delta_le (m := m) (T₀ := T₀)
  have := delta_pos (m := m) (T₀ := T₀)
  rw [div_le_one (by positivity)]
  nlinarith [(Nat.cast_nonneg T₀ : (0 : ℚ) ≤ T₀)]

/-- `γ T₀ / d ≤ δ / 8` for `d ≥ 1`. -/
theorem gammaC_mul_le {d : ℕ} (hd : 0 < d) : gammaC m T₀ / d * T₀ ≤ delta m T₀ / 8 := by
  have hd' : (1 : ℚ) ≤ d := by exact_mod_cast hd
  have hγ := gammaC_pos (m := m) (T₀ := T₀)
  have hδ := delta_pos (m := m) (T₀ := T₀)
  have hT : (0 : ℚ) ≤ T₀ := Nat.cast_nonneg T₀
  calc gammaC m T₀ / d * T₀ ≤ gammaC m T₀ * T₀ := by
        gcongr; exact div_le_self hγ.le hd'
    _ = delta m T₀ / 8 * (T₀ / (1 + T₀)) := by unfold gammaC; field_simp
    _ ≤ delta m T₀ / 8 * 1 := by
        gcongr; rw [div_le_one (by positivity)]; linarith
    _ = delta m T₀ / 8 := by ring

/-- The determinant bound fails: `d² d! S^{d + 1} δ < 1` for `d ≤ m`. -/
theorem properness_lt_one {d : ℕ} (hd : d ≤ m) :
    (d : ℚ) ^ 2 * d.factorial * bigS m T₀ ^ (d + 1) * delta m T₀ < 1 := by
  have hS := one_le_bigS (m := m) (T₀ := T₀)
  have hS0 : 0 < bigS m T₀ := bigS_pos
  have hm1 : (d : ℚ) ≤ (m : ℚ) + 1 := by
    have : (d : ℚ) ≤ m := by exact_mod_cast hd
    linarith
  have hfact : (d.factorial : ℚ) ≤ ((m : ℚ) + 1) ^ d := by
    have h1 : (d.factorial : ℚ) ≤ (d : ℚ) ^ d := by exact_mod_cast Nat.factorial_le_pow d
    exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg d) hm1 d)
  have hpow : ((m : ℚ) + 1) ^ (d + 2) ≤ ((m : ℚ) + 1) ^ (m + 2) :=
    pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg m : (0 : ℚ) ≤ m)]) (by omega)
  have hSpow : bigS m T₀ ^ (d + 1) ≤ bigS m T₀ ^ (m + 2) := pow_le_pow_right₀ hS (by omega)
  have hkey : (d : ℚ) ^ 2 * d.factorial * bigS m T₀ ^ (d + 1) ≤
      (((m : ℚ) + 1) * bigS m T₀) ^ (m + 2) := by
    rw [mul_pow]
    calc (d : ℚ) ^ 2 * d.factorial * bigS m T₀ ^ (d + 1)
        ≤ ((m : ℚ) + 1) ^ 2 * ((m : ℚ) + 1) ^ d * bigS m T₀ ^ (m + 2) := by
          gcongr
      _ = ((m : ℚ) + 1) ^ (d + 2) * bigS m T₀ ^ (m + 2) := by ring
      _ ≤ ((m : ℚ) + 1) ^ (m + 2) * bigS m T₀ ^ (m + 2) := by gcongr
  have hpos : 0 < (((m : ℚ) + 1) * bigS m T₀) ^ (m + 2) := by positivity
  calc (d : ℚ) ^ 2 * d.factorial * bigS m T₀ ^ (d + 1) * delta m T₀
      ≤ (((m : ℚ) + 1) * bigS m T₀) ^ (m + 2) * delta m T₀ := by
        gcongr; exact delta_pos.le
    _ = 1 / 2 := by unfold delta; field_simp
    _ < 1 := by norm_num

/-- The bound on retained vectors: `(d + 1) 2^d (T₀ + 1) ≤ S` for `d ≤ m`. -/
theorem retained_le_bigS {d : ℕ} (hd : d ≤ m) :
    ((d : ℚ) + 1) * 2 ^ d * ((T₀ : ℚ) + 1) ≤ bigS m T₀ := by
  unfold bigS
  have : (d : ℚ) ≤ m := by exact_mod_cast hd
  have h2 : (2 : ℚ) ^ d ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hd
  have hT : (0 : ℚ) ≤ (T₀ : ℚ) + 1 := by positivity
  gcongr

end Turnpike.Restrict
