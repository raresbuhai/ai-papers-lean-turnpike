module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Local analysis of a sum of Hermitian squares at a point

Fix finitely many complex bivariate polynomials `F_ℓ(s, t) = ∑ c_ℓ(a, b) s^a t^b`, given by their
coefficients `c ℓ a b`, and put `F̃_ℓ(s, t) = conj(F_ℓ)(t, s)` (conjugate the coefficients and swap
the variables). This file studies the coefficients of `∑_ℓ F_ℓ F̃_ℓ` and of
`∑_ℓ ((α + s) ∂_s F_ℓ · F̃_ℓ - F_ℓ · (α + s) ∂_s F̃_ℓ)`, written through the Gram coefficients
`gram c a b a' b' = ∑_ℓ c_ℓ(a, b) conj(c_ℓ(a', b'))`:

* `normCoeff c A B` is the coefficient of `s^A t^B` in `∑_ℓ F_ℓ F̃_ℓ`: a product of the terms
  `(a, b)` of `F_ℓ` and `(a', b')` of `F_ℓ` (the latter contributing `s^{b'} t^{a'}` to `F̃_ℓ`)
  lands at `(a + b', b + a')`.
* `derivCoeff c α A B` is the coefficient of `s^A t^B` in the second sum, using
  `[s^a] (α + s) ∂_s F = α (a + 1) c(a + 1, b) + a c(a, b)`.

The main results are the local analysis in the proof of Lemma 4.2 of the paper, in the
shifted variables `s = z - α`, `t = w - ᾱ`:

* `eq_zero_of_normCoeff`: if the coefficients of `s^d t^d` in `∑_ℓ F_ℓ F̃_ℓ` vanish for `d < e`,
  every `F_ℓ` vanishes to total order at least `e`. By induction on `d`, the coefficient of
  `s^d t^d` is `∑_ℓ ∑_{a + b = d} |c_ℓ(a, b)|²` once all lower-order coefficients vanish.
* `derivCoeff_eq_zero`: then the coefficient of `s^k t^e` in the second sum vanishes for
  `k + 1 < e` (every product has total degree below `2e`).
* `derivCoeff_pred`: and the coefficient of `s^{e - 1} t^e` is `α` times a real number, namely
  `∑_{a + b = e} (a - b) ∑_ℓ |c_ℓ(a, b)|²` (only products of two terms of degree exactly `e`
  survive, and they pair each term with itself).
-/

@[expose] public section

namespace Turnpike.Lift

open Finset ComplexConjugate

variable {κ : Type*} [Fintype κ] (c : κ → ℕ → ℕ → ℂ)

/-- The Gram coefficient `∑_ℓ c_ℓ(a, b) conj(c_ℓ(a', b'))`. -/
def gram (a b a' b' : ℕ) : ℂ := ∑ l, c l a b * conj (c l a' b')

/-- The coefficient of `s^A t^B` in `∑_ℓ F_ℓ(s, t) conj(F_ℓ)(t, s)`. -/
def normCoeff (A B : ℕ) : ℂ :=
  ∑ x ∈ antidiagonal A, ∑ y ∈ antidiagonal B, gram c x.1 y.1 y.2 x.2

/-- The coefficient of `s^A t^B` in
`∑_ℓ ((α + s) ∂_s F_ℓ(s, t) · conj(F_ℓ)(t, s) - F_ℓ(s, t) · (α + s) ∂_s (conj(F_ℓ)(t, s)))`. -/
def derivCoeff (α : ℂ) (A B : ℕ) : ℂ :=
  ∑ x ∈ antidiagonal A, ∑ y ∈ antidiagonal B,
    (α * (x.1 + 1) * gram c (x.1 + 1) y.1 y.2 x.2 + ((x.1 : ℂ) - x.2) * gram c x.1 y.1 y.2 x.2
      - α * (x.2 + 1) * gram c x.1 y.1 y.2 (x.2 + 1))

variable {c}

/-- A diagonal Gram coefficient is the real number `∑_ℓ |c_ℓ(a, b)|²`. -/
theorem gram_self (a b : ℕ) : gram c a b a b = ((∑ l, Complex.normSq (c l a b) : ℝ) : ℂ) := by
  simp [gram, Complex.mul_conj]

/-- If all `c_ℓ` vanish below total degree `e`, a Gram coefficient of total degree at most `2e`
vanishes unless its first index has total degree exactly `e`. -/
theorem gram_eq_zero {e a b a' b' : ℕ} (hc : ∀ l a b, a + b < e → c l a b = 0)
    (hle : a + b + (a' + b') ≤ 2 * e) (hne : a + b ≠ e) : gram c a b a' b' = 0 := by
  refine sum_eq_zero fun l _ ↦ ?_
  rcases lt_or_gt_of_ne hne with h | h
  · rw [hc l a b h, zero_mul]
  · rw [hc l a' b' (by omega), map_zero, mul_zero]

/-- If all `c_ℓ` vanish below total degree `e`, a Gram coefficient of total degree below `2e`
vanishes. -/
theorem gram_eq_zero_of_lt {e a b a' b' : ℕ} (hc : ∀ l a b, a + b < e → c l a b = 0)
    (hlt : a + b + (a' + b') < 2 * e) : gram c a b a' b' = 0 := by
  refine sum_eq_zero fun l _ ↦ ?_
  by_cases h : a + b < e
  · rw [hc l a b h, zero_mul]
  · rw [hc l a' b' (by omega), map_zero, mul_zero]

/-- Once all coefficients below total degree `d` vanish, the coefficient of `s^d t^d` is
`∑_{a + b = d} ∑_ℓ |c_ℓ(a, b)|²`. -/
theorem normCoeff_diag {d : ℕ} (hc : ∀ l a b, a + b < d → c l a b = 0) :
    normCoeff c d d =
      ((∑ x ∈ antidiagonal d, ∑ l, Complex.normSq (c l x.1 x.2) : ℝ) : ℂ) := by
  rw [normCoeff, Complex.ofReal_sum]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [mem_antidiagonal] at hx
  rw [sum_eq_single (x.2, x.1), gram_self]
  · intro y hy hne
    rw [mem_antidiagonal] at hy
    refine gram_eq_zero hc (by omega) fun h ↦ hne ?_
    ext <;> simp <;> omega
  · intro h
    exact absurd (mem_antidiagonal.2 (by simp; omega)) h

/-- **Order of vanishing.** If the coefficients of `s^d t^d` in `∑_ℓ F_ℓ F̃_ℓ` vanish for all
`d < e`, then every `F_ℓ` vanishes to total order at least `e`. -/
theorem eq_zero_of_normCoeff {e : ℕ} (hN : ∀ d < e, normCoeff c d d = 0) :
    ∀ l a b, a + b < e → c l a b = 0 := by
  suffices H : ∀ d, d < e → ∀ l a b, a + b = d → c l a b = 0 from
    fun l a b h ↦ H (a + b) h l a b rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd l a b hab
    have hc : ∀ l a b, a + b < d → c l a b = 0 := fun l a b h ↦ ih _ h (by omega) l a b rfl
    have h0 := hN d hd
    rw [normCoeff_diag hc, Complex.ofReal_eq_zero] at h0
    have hnn : ∀ x ∈ antidiagonal d, 0 ≤ ∑ l, Complex.normSq (c l x.1 x.2) :=
      fun x _ ↦ sum_nonneg fun l _ ↦ Complex.normSq_nonneg _
    have h1 := (sum_eq_zero_iff_of_nonneg hnn).1 h0 (a, b) (mem_antidiagonal.2 hab)
    have h2 := (sum_eq_zero_iff_of_nonneg fun l _ ↦ Complex.normSq_nonneg _).1 h1 l (mem_univ _)
    exact Complex.normSq_eq_zero.1 h2

/-- **Low coefficients of the derivative identity.** If every `F_ℓ` vanishes to total order at
least `e`, the coefficient of `s^k t^e` in the derivative expression vanishes for `k + 1 < e`. -/
theorem derivCoeff_eq_zero {e k : ℕ} (hc : ∀ l a b, a + b < e → c l a b = 0) (α : ℂ)
    (hk : k + 1 < e) : derivCoeff c α k e = 0 := by
  refine sum_eq_zero fun x hx ↦ sum_eq_zero fun y hy ↦ ?_
  rw [mem_antidiagonal] at hx hy
  rw [gram_eq_zero_of_lt hc (by omega), gram_eq_zero_of_lt hc (by omega),
    gram_eq_zero_of_lt (e := e) hc (by omega)]
  ring

/-- **The residue coefficient.** If every `F_ℓ` vanishes to total order at least `e ≥ 1`, the
coefficient of `s^{e - 1} t^e` in the derivative expression is `α` times the real number
`∑_{a + b = e - 1} ((a + 1) ∑_ℓ |c_ℓ(a + 1, b)|² - (b + 1) ∑_ℓ |c_ℓ(a, b + 1)|²)`. -/
theorem derivCoeff_pred {e : ℕ} (hc : ∀ l a b, a + b < e → c l a b = 0) (α : ℂ) (he : 0 < e) :
    derivCoeff c α (e - 1) e = α * ((∑ x ∈ antidiagonal (e - 1),
      (((x.1 : ℝ) + 1) * ∑ l, Complex.normSq (c l (x.1 + 1) x.2) -
        ((x.2 : ℝ) + 1) * ∑ l, Complex.normSq (c l x.1 (x.2 + 1))) : ℝ) : ℂ) := by
  rw [derivCoeff, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [mem_antidiagonal] at hx
  rw [sum_sub_distrib, sum_add_distrib]
  have h1 : ∑ y ∈ antidiagonal e, α * (x.1 + 1) * gram c (x.1 + 1) y.1 y.2 x.2 =
      α * (x.1 + 1) * gram c (x.1 + 1) x.2 (x.1 + 1) x.2 := by
    rw [sum_eq_single (x.2, x.1 + 1)]
    · intro y hy hne
      rw [mem_antidiagonal] at hy
      rw [gram_eq_zero hc (by omega) fun h ↦ hne ?_, mul_zero]
      ext <;> simp <;> omega
    · intro h
      exact absurd (mem_antidiagonal.2 (by simp; omega)) h
  have h2 : ∑ y ∈ antidiagonal e, ((x.1 : ℂ) - x.2) * gram c x.1 y.1 y.2 x.2 = 0 :=
    sum_eq_zero fun y hy ↦ by
      rw [mem_antidiagonal] at hy
      rw [gram_eq_zero_of_lt hc (by omega), mul_zero]
  have h3 : ∑ y ∈ antidiagonal e, α * (x.2 + 1) * gram c x.1 y.1 y.2 (x.2 + 1) =
      α * (x.2 + 1) * gram c x.1 (x.2 + 1) x.1 (x.2 + 1) := by
    rw [sum_eq_single (x.2 + 1, x.1)]
    · intro y hy hne
      rw [mem_antidiagonal] at hy
      rw [gram_eq_zero hc (by omega) fun h ↦ hne ?_, mul_zero]
      ext <;> simp <;> omega
    · intro h
      exact absurd (mem_antidiagonal.2 (by simp; omega)) h
  rw [h1, h2, h3, gram_self, gram_self]
  push_cast
  ring

/-- The coefficient of `s^{e - 1} t^e` in the derivative expression is `α` times a real
number. -/
theorem exists_derivCoeff_pred {e : ℕ} (hc : ∀ l a b, a + b < e → c l a b = 0) (α : ℂ)
    (he : 0 < e) : ∃ r : ℝ, derivCoeff c α (e - 1) e = α * r :=
  ⟨_, derivCoeff_pred hc α he⟩

end Turnpike.Lift
