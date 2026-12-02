module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.LinearCombination

/-!
# Base-`p` digits of a root, one at a time

Let `F` be a nonzero integer polynomial and `r` an integer. Write the Taylor expansion of `F` at
`r` as `F(r + y) = y^e G(y)` with `e` the order of vanishing (`ord F r`, the trailing degree of
`taylor r F`) and `G(0) = N ≠ 0` (`lead F r`, the first nonzero Taylor coefficient). If `p` is a
prime not dividing `N`, `p ∣ M` and `e ≥ 1`, then for every integer `w`
`M^e p ∣ F(r + M w) ↔ p ∣ w` (`Turnpike.IntRoots.dvd_eval_iff`): indeed
`F(r + M w) = M^e w^e G(M w)` and `G(M w) ≡ N (mod p)`.

For natural numbers with `a = r mod M` this says that `M^e p ∣ F(a + t M)` holds for a digit
`t < p` exactly when `t` is the next base-`p` digit `(r / M) mod p` of `r`
(`Turnpike.IntRoots.dvd_eval_digit_iff`). The Taylor coefficients of `F = ∑ c_i X^i` at
`0 ≤ r < Λ` are at most `(∑ |c_i|) (2Λ)^L` in absolute value (`natAbs_taylor_coeff_le`).
-/

public section

namespace Turnpike.IntRoots

open Polynomial Finset

/-- The order of vanishing of `F` at `r`: the trailing degree of its Taylor expansion. -/
noncomputable def ord (F : ℤ[X]) (r : ℤ) : ℕ := (taylor r F).natTrailingDegree

/-- The first nonzero Taylor coefficient of `F` at `r`. -/
noncomputable def lead (F : ℤ[X]) (r : ℤ) : ℤ := (taylor r F).coeff (ord F r)

variable {F : ℤ[X]} {r : ℤ}

theorem lead_eq : lead F r = (taylor r F).coeff (ord F r) := by rw [lead]

theorem lead_ne_zero (hF : F ≠ 0) : lead F r ≠ 0 := by
  have h : (taylor r F).trailingCoeff ≠ 0 := by
    rw [Ne, trailingCoeff_eq_zero, taylor_eq_zero]; exact hF
  exact h

theorem one_le_ord (hF : F ≠ 0) (hr : F.eval r = 0) : 1 ≤ ord F r := by
  by_contra h
  have h0 : ord F r = 0 := by lia
  have := lead_ne_zero (r := r) hF
  rw [lead, h0, taylor_coeff_zero, hr] at this
  exact this rfl

theorem ord_le_natDegree : ord F r ≤ F.natDegree := by
  rw [ord, ← natDegree_taylor F r]
  exact natTrailingDegree_le_natDegree (p := taylor r F)

/-- The Taylor expansion at `r` is `X^e G` with `G(0)` the first nonzero coefficient. -/
theorem exists_taylor_eq : ∃ G : ℤ[X], taylor r F = X ^ ord F r * G ∧ G.eval 0 = lead F r := by
  obtain ⟨G, hG⟩ : X ^ ord F r ∣ taylor r F :=
    X_pow_dvd_iff.mpr fun d hd ↦ coeff_eq_zero_of_lt_natTrailingDegree hd
  refine ⟨G, hG, ?_⟩
  rw [← coeff_zero_eq_eval_zero, lead, hG, ← coeff_X_pow_mul G (ord F r) 0, zero_add]

/-- The divisibility test that determines the next digit. -/
theorem dvd_eval_iff {p : ℕ} (hp : p.Prime) (hN : ¬ (p : ℤ) ∣ lead F r) {M : ℤ} (hM : M ≠ 0)
    (hpM : (p : ℤ) ∣ M) (he : ord F r ≠ 0) (w : ℤ) :
    M ^ ord F r * p ∣ F.eval (r + M * w) ↔ (p : ℤ) ∣ w := by
  obtain ⟨G, hG, hG0⟩ := exists_taylor_eq (F := F) (r := r)
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have heval : F.eval (r + M * w) = M ^ ord F r * (w ^ ord F r * G.eval (M * w)) := by
    rw [add_comm, ← taylor_eval, hG, eval_mul, eval_pow, eval_X, mul_pow, mul_assoc]
  have hGp : ¬ (p : ℤ) ∣ G.eval (M * w) := by
    intro h
    have h₁ : (p : ℤ) ∣ G.eval (M * w) - G.eval 0 :=
      (hpM.mul_right w).trans (by simpa using sub_dvd_eval_sub (M * w) 0 G)
    exact hN (hG0 ▸ (dvd_sub_right h).mp h₁)
  rw [heval, mul_dvd_mul_iff_left (pow_ne_zero _ hM)]
  constructor
  · intro h
    rcases hp'.dvd_or_dvd h with h | h
    · exact hp'.dvd_of_dvd_pow h
    · exact absurd h hGp
  · intro h
    exact (dvd_pow h he).mul_right _

/-- For a digit `t < p`, `p ∣ t - q` exactly when `t = q mod p`. -/
theorem dvd_sub_iff_eq_mod {p t q : ℕ} (ht : t < p) : (p : ℤ) ∣ (t : ℤ) - q ↔ t = q % p := by
  rw [← Nat.modEq_iff_dvd, Nat.ModEq, Nat.mod_eq_of_lt ht, eq_comm]

/-- The digit test in natural numbers: with `a = r mod M`, `M^e p ∣ F(a + t M)` holds for a digit
`t < p` exactly when `t` is the next base-`p` digit of `r`. -/
theorem dvd_eval_digit_iff {r : ℕ} {p : ℕ} (hp : p.Prime) (hN : ¬ (p : ℤ) ∣ lead F r)
    {M : ℕ} (hM : M ≠ 0) (hpM : p ∣ M) (he : ord F r ≠ 0) {t : ℕ} (ht : t < p) :
    (M : ℤ) ^ ord F r * p ∣ F.eval (((r % M + t * M : ℕ) : ℤ)) ↔ t = r / M % p := by
  have hx : (((r % M + t * M : ℕ) : ℤ)) = r + M * ((t : ℤ) - (r / M : ℕ)) := by
    have h := congrArg (fun n : ℕ ↦ (n : ℤ)) (Nat.mod_add_div r M)
    push_cast at h ⊢
    linear_combination h
  rw [hx, dvd_eval_iff hp hN (by exact_mod_cast hM) (by exact_mod_cast hpM) he,
    dvd_sub_iff_eq_mod ht]

/-- A bound on the Taylor coefficients of `∑ c_i X^i` at `0 ≤ r < Λ`. -/
theorem natAbs_taylor_coeff_le (L : ℕ) (c : ℕ → ℤ) {r Λ : ℕ} (hr : r < Λ) (n : ℕ) :
    ((taylor (r : ℤ) (∑ i ∈ range L, C (c i) * X ^ i)).coeff n).natAbs ≤
      (∑ i ∈ range L, (c i).natAbs) * (2 * Λ) ^ L := by
  have hexp : (taylor (r : ℤ) (∑ i ∈ range L, C (c i) * X ^ i)).coeff n =
      ∑ i ∈ range L, c i * ((r : ℤ) ^ (i - n) * (i.choose n : ℤ)) := by
    rw [map_sum, finsetSum_coeff]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [taylor_mul, taylor_C, taylor_X_pow, coeff_C_mul, coeff_X_add_C_pow]
  rw [hexp]
  refine (Int.natAbs_sum_le _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun i hi ↦ ?_
  have hi' : i < L := mem_range.mp hi
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast]
  refine Nat.mul_le_mul_left _ ?_
  have hΛ : 1 ≤ Λ := by lia
  calc r ^ (i - n) * i.choose n ≤ Λ ^ i * 2 ^ i :=
        Nat.mul_le_mul ((Nat.pow_le_pow_left hr.le _).trans (Nat.pow_le_pow_right hΛ (by lia)))
          (Nat.choose_le_two_pow i n)
    _ = (2 * Λ) ^ i := by ring
    _ ≤ (2 * Λ) ^ L := Nat.pow_le_pow_right (by lia) hi'.le

end Turnpike.IntRoots
