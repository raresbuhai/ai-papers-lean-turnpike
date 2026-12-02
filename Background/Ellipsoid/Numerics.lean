module

public import Background.Ellipsoid.Round
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The numbers of the method

The parameters are chosen so that: the square roots are accurate to `ε` (`two_pow_sqrtExp`), the
grid step is at most `ε / 2` (`two_pow_gridExp`), and the factor by which the determinant of the
comparison matrices shrinks in a round, `φ = μ^d κ^d (1 - β)`, satisfies
`φ ≤ exp (-1 / (2 (d + 2)))` (from `1 + x ≤ eˣ`: `κ^d ≤ e^{1/(d+2)}`, `1 - β ≤ e^{-2/(d+2)}`,
`μ^d ≤ e^{1/(2(d+2))}`). Hence after `steps d R ρ = 2 (d + 2) (2 d (a + b) + 1)` rounds,
`φ^T (4^a)^d < ρ^{2d}` (`phi_pow_lt`), which is the contradiction that ends the proof of the
method.
-/

@[expose] public section

namespace Background.Ellipsoid.Impl

open Real

variable {d : ℕ}

theorem two_pow_ge (n : ℕ) : (n : ℝ) ≤ 2 ^ n := by
  have := Nat.lt_two_pow_self (n := n)
  exact_mod_cast this.le

theorem radExp_spec (R : ℚ) : (R : ℝ) ≤ 2 ^ radExp R := by
  have hden : (1 : ℝ) ≤ R.den := by exact_mod_cast R.den_pos
  have h1 : (R : ℝ) ≤ |(R.num : ℝ)| := by
    rw [Rat.cast_def]
    exact (div_le_div_of_nonneg_right (le_abs_self _) (by linarith)).trans
      (div_le_self (abs_nonneg _) hden)
  have h2 : (R.num.natAbs : ℝ) < 2 ^ radExp R := by
    exact_mod_cast Nat.lt_size_self _
  rw [Nat.cast_natAbs] at h2
  push_cast at h2
  linarith

theorem invExp_spec {ρ : ℚ} (hρ : 0 < ρ) : (1 : ℝ) / 2 ^ invExp ρ < ρ := by
  have hnum : (1 : ℝ) ≤ ρ.num := by exact_mod_cast Rat.num_pos.mpr hρ
  have hden : (0 : ℝ) < ρ.den := by exact_mod_cast ρ.den_pos
  have h2 : (ρ.den : ℝ) < 2 ^ invExp ρ := by exact_mod_cast Nat.lt_size_self _
  rw [Rat.cast_def]
  calc (1 : ℝ) / 2 ^ invExp ρ < 1 / ρ.den := one_div_lt_one_div_of_lt hden h2
    _ ≤ ρ.num / ρ.den := div_le_div_of_nonneg_right hnum hden.le

theorem two_pow_sqrtExp : (1 : ℝ) / 2 ^ sqrtExp d ≤ eps d := by
  rw [eps_eq, div_le_div_iff₀ (by positivity) (by positivity), one_mul, sqrtExp]
  have h1 := two_pow_ge (d + 1)
  have h2 := two_pow_ge (d + 2)
  have e : (2 : ℝ) ^ (2 * d + 7) = 2 ^ (d + 1) * 2 ^ (d + 2) * 16 := by
    rw [← pow_add, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add]; ring_nf
  rw [e]
  push_cast at h1 h2
  have : (0 : ℝ) ≤ d := by positivity
  nlinarith [mul_le_mul h1 h2 (by positivity) (by positivity)]

theorem two_pow_three_mul (d : ℕ) :
    (2 : ℝ) ^ (3 * d + 10) = 2 ^ (d + 2) * 2 ^ (d + 2) * 2 ^ (d + 2) * 16 := by
  rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add, ← pow_add, ← pow_add]; ring_nf

theorem two_pow_gridExp (ρ : ℚ) : (1 : ℝ) / 2 ^ gridExp d ρ ≤ eps d / 2 := by
  have h1 : (1 : ℝ) / 2 ^ gridExp d ρ ≤ 1 / 2 ^ (3 * d + 10) :=
    one_div_pow_le_one_div_pow_of_le (by norm_num) (by rw [gridExp]; omega)
  refine h1.trans ?_
  rw [eps_eq, two_pow_three_mul, div_div, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  have h2 := two_pow_ge (d + 2)
  push_cast at h2
  have : (0 : ℝ) ≤ d := by positivity
  have h3 : ((d : ℝ) + 2) ^ 3 ≤ 2 ^ (d + 2) * 2 ^ (d + 2) * 2 ^ (d + 2) := by
    have := pow_le_pow_left₀ (by positivity) h2 3
    rw [pow_succ, pow_succ, pow_one] at this
    nlinarith
  nlinarith

theorem grid_rho {ρ : ℚ} (hρ : 0 < ρ) :
    (d : ℝ) * (3 * d * (1 / 2 ^ gridExp d ρ) / (ρ : ℝ) ^ 2) ≤ 1 / (4 * ((d : ℝ) + 2)) := by
  have hb := invExp_spec hρ
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hb2 : (1 / 2 ^ invExp ρ : ℝ) ^ 2 < (ρ : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hb (by positivity) (by norm_num)
  have e : (1 : ℝ) / 2 ^ gridExp d ρ = (1 / 2 ^ invExp ρ) ^ 2 * (1 / 2 ^ (3 * d + 10)) := by
    rw [gridExp, div_pow, one_pow, ← pow_mul, div_mul_div_comm, one_mul, ← pow_add]
    ring_nf
  have h1 : (1 : ℝ) / 2 ^ gridExp d ρ / (ρ : ℝ) ^ 2 ≤ 1 / 2 ^ (3 * d + 10) := by
    rw [e, div_le_iff₀ (by positivity)]
    have : (0 : ℝ) < 1 / 2 ^ (3 * d + 10) := by positivity
    nlinarith
  have h2 : (d : ℝ) * (3 * d * (1 / 2 ^ gridExp d ρ) / (ρ : ℝ) ^ 2) =
      3 * d ^ 2 * (1 / 2 ^ gridExp d ρ / (ρ : ℝ) ^ 2) := by ring
  rw [h2]
  have hd0 : (0 : ℝ) ≤ d := by positivity
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  rw [two_pow_three_mul, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h3 := two_pow_ge (d + 2)
  push_cast at h3
  have h4 : ((d : ℝ) + 2) ^ 3 ≤ 2 ^ (d + 2) * 2 ^ (d + 2) * 2 ^ (d + 2) := by
    have := pow_le_pow_left₀ (by positivity) h3 3
    rw [pow_succ, pow_succ, pow_one] at this
    nlinarith
  nlinarith

/-- The determinant factor of one round. -/
theorem phi_le (hd : 1 ≤ d) {ρ : ℚ} (hρ : 0 < ρ) :
    (mu d (gridExp d ρ) ρ) ^ d * ((cutK d : ℝ) ^ d * (1 - cutB d)) ≤
      exp (-(1 / (2 * ((d : ℝ) + 2)))) := by
  set x : ℝ := ((d : ℕ) : ℝ) with hx
  have hx1 : (1 : ℝ) ≤ x := by rw [hx]; exact_mod_cast hd
  have hκ : (cutK d : ℝ) = 1 / (x * (x + 2)) + 1 := by
    rw [cutK]; push_cast; rw [← hx]; field_simp; ring
  have hβ : 1 - (cutB d : ℝ) = -(2 / (x + 2)) + 1 := by
    rw [cutB]; push_cast; rw [← hx]; ring
  have hε := eps_le (d := d)
  have hε0 := eps_pos (d := d)
  have hinfl : (infl d : ℝ) ≤ 4 * eps d + 1 := by
    rw [infl_eq]
    have e : (1 + (eps d : ℝ)) ^ 3 = 1 + 3 * eps d + eps d * (3 * eps d + eps d ^ 2) := by ring
    have : 3 * (eps d : ℝ) + eps d ^ 2 ≤ 1 := by nlinarith
    nlinarith
  set t := 3 * x * (1 / 2 ^ gridExp d ρ) / (ρ : ℝ) ^ 2 with ht
  have ht0 : 0 ≤ t := by positivity
  have hdt : x * t ≤ 1 / (4 * (x + 2)) := grid_rho hρ
  have hdε : x * (4 * eps d) ≤ 1 / (4 * (x + 2)) := by
    have e : x * (4 * (eps d : ℝ)) = x / (4 * (x + 1) * (x + 2)) := by
      rw [eps_eq, ← hx]; field_simp; ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hmu : mu d (gridExp d ρ) ρ ≤ 4 * eps d + t + 1 := by
    rw [mu, ← hx]; linarith
  have hmu0 : 0 ≤ mu d (gridExp d ρ) ρ := by
    rw [mu]; have : (0 : ℝ) ≤ infl d := by rw [infl_eq]; positivity
    positivity
  have e1 : (mu d (gridExp d ρ) ρ) ^ d ≤ exp (x * (4 * eps d + t)) := by
    calc (mu d (gridExp d ρ) ρ) ^ d ≤ exp (4 * eps d + t) ^ d :=
          pow_le_pow_left₀ hmu0 (hmu.trans (add_one_le_exp _)) d
      _ = exp (x * (4 * eps d + t)) := by rw [← exp_natCast_mul]
  have e2 : (cutK d : ℝ) ^ d ≤ exp (1 / (x + 2)) := by
    calc (cutK d : ℝ) ^ d ≤ exp (1 / (x * (x + 2))) ^ d :=
          pow_le_pow_left₀ (by rw [hκ]; positivity) (by rw [hκ]; exact add_one_le_exp _) d
      _ = exp (1 / (x + 2)) := by rw [← exp_natCast_mul, ← hx]; congr 1; field_simp
  have e3 : 1 - (cutB d : ℝ) ≤ exp (-(2 / (x + 2))) := by rw [hβ]; exact add_one_le_exp _
  have e3' : 0 ≤ 1 - (cutB d : ℝ) := by
    have : 2 / (x + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    rw [hβ]; linarith
  have e2' : 0 ≤ (cutK d : ℝ) ^ d := by rw [hκ]; positivity
  calc (mu d (gridExp d ρ) ρ) ^ d * ((cutK d : ℝ) ^ d * (1 - cutB d))
      ≤ exp (x * (4 * eps d + t)) * (exp (1 / (x + 2)) * exp (-(2 / (x + 2)))) :=
        mul_le_mul e1 (mul_le_mul e2 e3 e3' (exp_pos _).le) (mul_nonneg e2' e3') (exp_pos _).le
    _ = exp (x * (4 * eps d + t) + (1 / (x + 2) + -(2 / (x + 2)))) := by
        rw [← exp_add, ← exp_add]
    _ ≤ exp (-(1 / (2 * (x + 2)))) := by
        rw [exp_le_exp]
        have e4 : 1 / (x + 2) + -(2 / (x + 2)) = -(1 / (x + 2)) := by ring
        have e5 : 1 / (4 * (x + 2)) + 1 / (4 * (x + 2)) = 1 / (2 * (x + 2)) := by
          field_simp; ring
        have e6 : 1 / (2 * (x + 2)) - 1 / (x + 2) = -(1 / (2 * (x + 2))) := by
          field_simp; ring
        nlinarith

/-- **The rounds suffice**: the comparison determinant falls below `ρ^{2d}`. -/
theorem phi_pow_lt {R ρ : ℚ} (hρ : 0 < ρ) :
    ((mu d (gridExp d ρ) ρ) ^ d * ((cutK d : ℝ) ^ d * (1 - cutB d))) ^ steps d R ρ *
      ((4 : ℝ) ^ radExp R) ^ d < (ρ : ℝ) ^ (2 * d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [cutB, steps]
  set x : ℝ := ((d : ℕ) : ℝ) with hx
  have hx1 : (1 : ℝ) ≤ x := by rw [hx]; exact_mod_cast hd
  set φ := (mu d (gridExp d ρ) ρ) ^ d * ((cutK d : ℝ) ^ d * (1 - cutB d)) with hφdef
  have hφ := phi_le hd hρ
  have hφ0 : 0 ≤ φ := by
    have h1 : 0 ≤ mu d (gridExp d ρ) ρ := by
      rw [mu]; have : (0 : ℝ) ≤ infl d := by rw [infl_eq]; have := eps_pos (d := d); positivity
      positivity
    have h2 : (0 : ℝ) ≤ cutK d := by rw [cutK]; push_cast; positivity
    have h3 : 0 ≤ 1 - (cutB d : ℝ) := by
      rw [cutB]; push_cast
      have : 2 / ((d : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    positivity
  set a := radExp R
  set b := invExp ρ
  set n := 2 * d * (a + b) + 1 with hn
  have hT : steps d R ρ = 2 * (d + 2) * n := rfl
  have hexp : exp (-1) ≤ 1 / 2 := by
    rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos 1) (by norm_num)]
    have := add_one_le_exp (1 : ℝ)
    linarith
  have h1 : φ ^ steps d R ρ ≤ (1 / 2) ^ n := by
    calc φ ^ steps d R ρ ≤ exp (-(1 / (2 * (x + 2)))) ^ steps d R ρ :=
          pow_le_pow_left₀ hφ0 hφ _
      _ = exp (-1) ^ n := by
          rw [← exp_natCast_mul, ← exp_natCast_mul, hT]
          congr 1
          push_cast
          rw [← hx]
          field_simp
      _ ≤ (1 / 2) ^ n := pow_le_pow_left₀ (exp_pos _).le hexp n
  have h2 : (1 / 2 : ℝ) ^ n * ((4 : ℝ) ^ a) ^ d = 1 / 2 * ((1 : ℝ) / 2 ^ b) ^ (2 * d) := by
    rw [hn, show (4 : ℝ) = 2 ^ 2 by norm_num]
    rw [div_pow, one_pow, ← pow_mul, div_pow, one_pow, ← pow_mul, ← pow_mul]
    have : 0 < (2 : ℝ) ^ (2 * d * (a + b) + 1) := by positivity
    field_simp
    ring
  have h3 : ((1 : ℝ) / 2 ^ b) ^ (2 * d) < (ρ : ℝ) ^ (2 * d) :=
    pow_lt_pow_left₀ (invExp_spec hρ) (by positivity) (by omega)
  have h4 : 0 < ((1 : ℝ) / 2 ^ b) ^ (2 * d) := by positivity
  calc φ ^ steps d R ρ * ((4 : ℝ) ^ a) ^ d ≤ (1 / 2) ^ n * ((4 : ℝ) ^ a) ^ d :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 1 / 2 * ((1 : ℝ) / 2 ^ b) ^ (2 * d) := h2
    _ < (ρ : ℝ) ^ (2 * d) := by linarith

end Background.Ellipsoid.Impl
