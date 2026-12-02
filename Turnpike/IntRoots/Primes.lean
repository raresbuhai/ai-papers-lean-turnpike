module

public import Mathlib.NumberTheory.Chebyshev

/-!
# A small prime not dividing a nonzero integer

A nonzero integer `N` with `|N| < 2^b` is not divisible by some prime `p ≤ 4 (b + 1)²`
(`Turnpike.IntRoots.exists_prime_not_dvd`). Otherwise every prime up to `n = 4 (b + 1)²` divides
`N`, so their product divides `N`; since each is at least `2`, there are fewer than `b` of them.
The least common multiple of `1, …, n` is the product of the largest prime powers up to `n`
(`Nat.lcmUpto_eq_prod_pow_log`), each at most `n`, so it is at most `n^{b-1}`; but it is at least
`2^n / (n + 1)` (`Chebyshev.two_pow_le_mul_lcmUpto`, from the binomial coefficients), and
`2^n > (n + 1)^b` for this `n`.
-/

public section

namespace Turnpike.IntRoots

open Finset

/-- `4x² + 1 < 16^x` for `x ≥ 1`. -/
theorem four_mul_sq_add_one_lt (x : ℕ) (hx : 1 ≤ x) : 4 * x ^ 2 + 1 < 16 ^ x := by
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ x hx ih =>
    have h : (16 : ℕ) ^ (x + 1) = 16 * 16 ^ x := by ring
    rw [h]
    nlinarith [ih]

/-- The key inequality: `(n + 1)^b < 2^n` for `n = 4 (b + 1)²`. -/
theorem pow_lt_two_pow (b : ℕ) : (4 * (b + 1) ^ 2 + 1) ^ b < 2 ^ (4 * (b + 1) ^ 2) := by
  have h₁ := four_mul_sq_add_one_lt (b + 1) (by lia)
  have h₂ : (16 : ℕ) ^ (b + 1) = 2 ^ (4 * (b + 1)) := by
    rw [pow_mul]; norm_num
  calc (4 * (b + 1) ^ 2 + 1) ^ b ≤ (2 ^ (4 * (b + 1))) ^ b :=
        Nat.pow_le_pow_left (h₂ ▸ h₁.le) b
    _ = 2 ^ (4 * (b + 1) * b) := by rw [← pow_mul]
    _ < 2 ^ (4 * (b + 1) ^ 2) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)

/-- A nonzero integer `N` with `|N| < 2^b` is not divisible by some prime `p ≤ 4 (b + 1)²`. -/
theorem exists_prime_not_dvd {N : ℤ} (hN : N ≠ 0) {b : ℕ} (hb : N.natAbs < 2 ^ b) :
    ∃ p, p.Prime ∧ p ≤ 4 * (b + 1) ^ 2 ∧ ¬ (p : ℤ) ∣ N := by
  by_contra hcon
  push Not at hcon
  set n := 4 * (b + 1) ^ 2 with hn
  have hn0 : n ≠ 0 := by positivity
  have hdvd : ∀ p ∈ Nat.primesLE n, p ∣ N.natAbs := fun p hp ↦
    Int.natCast_dvd.mp (hcon p (Nat.prime_of_mem_primesLE hp) (Nat.le_of_mem_primesLE hp))
  -- the product of the primes up to `n` divides `N`
  have hprod : ∏ p ∈ Nat.primesLE n, p ∣ N.natAbs :=
    Finset.prod_primes_dvd _ (fun p hp ↦ (Nat.prime_of_mem_primesLE hp).prime) hdvd
  have hprod_le : ∏ p ∈ Nat.primesLE n, p ≤ N.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hN) hprod
  -- so there are fewer than `b` primes up to `n`
  have hcard : 2 ^ (Nat.primesLE n).card ≤ ∏ p ∈ Nat.primesLE n, p :=
    Finset.pow_card_le_prod _ _ _ fun p hp ↦ (Nat.prime_of_mem_primesLE hp).two_le
  have hcb : (Nat.primesLE n).card < b :=
    (Nat.pow_lt_pow_iff_right (by norm_num)).mp (hcard.trans_lt (hprod_le.trans_lt hb))
  -- the least common multiple of `1, …, n` is at most `n ^ card`
  have hlcm : Nat.lcmUpto n ≤ n ^ (Nat.primesLE n).card := by
    rw [Nat.lcmUpto_eq_prod_pow_log]
    exact Finset.prod_le_pow_card _ _ _ fun p _ ↦ Nat.pow_log_le_self p hn0
  have h2 := Chebyshev.two_pow_le_mul_lcmUpto n
  have h3 : (n + 1) * Nat.lcmUpto n ≤ (n + 1) ^ b := by
    calc (n + 1) * Nat.lcmUpto n ≤ (n + 1) * (n + 1) ^ (Nat.primesLE n).card :=
          Nat.mul_le_mul_left _ (hlcm.trans (Nat.pow_le_pow_left (by lia) _))
      _ = (n + 1) ^ ((Nat.primesLE n).card + 1) := by ring
      _ ≤ (n + 1) ^ b := Nat.pow_le_pow_right (by lia) hcb
  exact absurd (h2.trans h3) (not_le.mpr (pow_lt_two_pow b))

end Turnpike.IntRoots
