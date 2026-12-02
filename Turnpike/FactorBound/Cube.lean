module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Choosing one of two factors at each index: the parallelogram law and multilinearity

Let `s` be a finite index set, and for each `i ∈ s` let `f i` and `g i` be two elements of a
commutative ring `R`. For `B ⊆ s` write `X_B = ∏_{i ∈ s} (g i if i ∈ B, else f i)`, the product
that takes `g i` at the indices of `B` and `f i` elsewhere. This file proves two facts about these
`2^|s|` products, both by induction on `s` (splitting off one index `a`, so that the product over
`insert a s` is `f a X_B` or `g a X_B`).

* **The parallelogram law on the cube** (`two_pow_mul_sum_powerset`). Let `Φ : R → ℝ` satisfy the
  parallelogram law `Φ(x + y) + Φ(x - y) = 2 (Φ x + Φ y)` (for instance a sum of squares of
  coordinates). Then for every `T ∈ R`
  `2^|s| ∑_{B ⊆ s} Φ(T X_B) = ∑_{A ⊆ s} Φ(T ∏_{i ∈ s} (f i - g i if i ∈ A, else f i + g i))`.
  At one index this is the parallelogram law for `x = T f a X_B` and `y = T g a X_B`; induction
  applies the law at every index (a Hadamard transform).
* **Multilinearity** (`mul_prod_mem`). If an additive subgroup `S` of `R` contains `T X_B` for
  every `B ⊆ s`, then it contains `T ∏_{i ∈ s} c i` whenever each `c i` is `f i`, `g i` or
  `f i - g i`: expand the product.
* `sum_powerset_four_pow`: `∑_{A ⊆ s} 4^{|s| - |A|} = 5^|s|`.
-/

public section

namespace Turnpike.FactorBound

open Finset

variable {ι : Type*} [DecidableEq ι]

section CommMonoid

variable {M : Type*} [CommMonoid M]

/-- Splitting off an index `a ∉ s` from a product that takes `g i` on `B ⊆ s` and `f i` elsewhere:
the factor at `a` is `f a`. -/
theorem prod_insert_ite_of_subset {s B : Finset ι} {a : ι} (ha : a ∉ s) (hB : B ⊆ s)
    (f g : ι → M) :
    ∏ i ∈ insert a s, (if i ∈ B then g i else f i) =
      f a * ∏ i ∈ s, (if i ∈ B then g i else f i) := by
  rw [prod_insert ha, ite_eq_right fun h ↦ ha (hB h)]

/-- Splitting off an index `a ∉ s` from a product that takes `g i` on `insert a B` and `f i`
elsewhere: the factor at `a` is `g a`. -/
theorem prod_insert_ite_insert {s : Finset ι} {a : ι} (ha : a ∉ s) (B : Finset ι)
    (f g : ι → M) :
    ∏ i ∈ insert a s, (if i ∈ insert a B then g i else f i) =
      g a * ∏ i ∈ s, (if i ∈ B then g i else f i) := by
  rw [prod_insert ha, ite_eq_left (mem_insert_self a B)]
  congr 1
  refine prod_congr rfl fun i hi ↦ ?_
  have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
  simp only [mem_insert, hia, false_or]

end CommMonoid

variable {R : Type*} [CommRing R]

/-- **The parallelogram law on the cube.** If `Φ` satisfies the parallelogram law, then
`2^|s| ∑_{B ⊆ s} Φ(T X_B) = ∑_{A ⊆ s} Φ(T ∏_{i ∈ s} (f i - g i if i ∈ A, else f i + g i))`, where
`X_B` takes `g i` on `B` and `f i` elsewhere. -/
theorem two_pow_mul_sum_powerset (Φ : R → ℝ)
    (hΦ : ∀ x y, Φ (x + y) + Φ (x - y) = 2 * (Φ x + Φ y)) (s : Finset ι) (f g : ι → R) (T : R) :
    2 ^ #s * ∑ B ∈ s.powerset, Φ (T * ∏ i ∈ s, if i ∈ B then g i else f i) =
      ∑ A ∈ s.powerset, Φ (T * ∏ i ∈ s, if i ∈ A then f i - g i else f i + g i) := by
  induction s using Finset.induction_on generalizing T with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_powerset_insert ha, sum_powerset_insert ha, card_insert_of_notMem ha]
    have hB : ∀ B ∈ s.powerset, (T * ∏ i ∈ insert a s, if i ∈ B then g i else f i) =
        T * f a * ∏ i ∈ s, if i ∈ B then g i else f i := fun B hB ↦ by
      rw [prod_insert_ite_of_subset ha (mem_powerset.mp hB), mul_assoc]
    have hB' : ∀ B ∈ s.powerset, (T * ∏ i ∈ insert a s, if i ∈ insert a B then g i else f i) =
        T * g a * ∏ i ∈ s, if i ∈ B then g i else f i := fun B _ ↦ by
      rw [prod_insert_ite_insert ha, mul_assoc]
    have hA : ∀ A ∈ s.powerset,
        (T * ∏ i ∈ insert a s, if i ∈ A then f i - g i else f i + g i) =
          T * (f a + g a) * ∏ i ∈ s, if i ∈ A then f i - g i else f i + g i := fun A hA ↦ by
      rw [prod_insert_ite_of_subset (g := fun i ↦ f i - g i) ha (mem_powerset.mp hA), mul_assoc]
    have hA' : ∀ A ∈ s.powerset,
        (T * ∏ i ∈ insert a s, if i ∈ insert a A then f i - g i else f i + g i) =
          T * (f a - g a) * ∏ i ∈ s, if i ∈ A then f i - g i else f i + g i := fun A _ ↦ by
      rw [prod_insert_ite_insert (g := fun i ↦ f i - g i) ha, mul_assoc]
    rw [sum_congr rfl fun B hB_1 ↦ congrArg Φ (hB B hB_1),
      sum_congr rfl fun B hB_1 ↦ congrArg Φ (hB' B hB_1),
      sum_congr rfl fun A hA_1 ↦ congrArg Φ (hA A hA_1),
      sum_congr rfl fun A hA_1 ↦ congrArg Φ (hA' A hA_1), ← ih, ← ih, ← mul_add,
      ← sum_add_distrib, ← sum_add_distrib, pow_succ, mul_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun B _ ↦ ?_
    rw [← hΦ]
    congr 2 <;> ring

/-- **Multilinearity.** If an additive subgroup `S` contains `T X_B` for every `B ⊆ s`, where `X_B`
takes `g i` on `B` and `f i` elsewhere, then it contains `T ∏_{i ∈ s} c i` whenever each `c i` is
`f i`, `g i` or `f i - g i`. -/
theorem mul_prod_mem (S : AddSubgroup R) (s : Finset ι) (f g c : ι → R) (T : R)
    (hc : ∀ i ∈ s, c i = f i ∨ c i = g i ∨ c i = f i - g i)
    (hT : ∀ B ∈ s.powerset, T * ∏ i ∈ s, (if i ∈ B then g i else f i) ∈ S) :
    T * ∏ i ∈ s, c i ∈ S := by
  induction s using Finset.induction_on generalizing T with
  | empty => simpa using hT ∅ (empty_mem_powerset _)
  | insert a s ha ih =>
    have hc' : ∀ i ∈ s, c i = f i ∨ c i = g i ∨ c i = f i - g i :=
      fun i hi ↦ hc i (mem_insert_of_mem hi)
    have hF : ∀ B ∈ s.powerset, T * f a * ∏ i ∈ s, (if i ∈ B then g i else f i) ∈ S := by
      intro B hB
      have h := hT B (mem_powerset.mpr ((mem_powerset.mp hB).trans (subset_insert a s)))
      rwa [prod_insert_ite_of_subset ha (mem_powerset.mp hB), ← mul_assoc] at h
    have hG : ∀ B ∈ s.powerset, T * g a * ∏ i ∈ s, (if i ∈ B then g i else f i) ∈ S := by
      intro B hB
      have h := hT (insert a B) (mem_powerset.mpr (insert_subset_insert a (mem_powerset.mp hB)))
      rwa [prod_insert_ite_insert ha, ← mul_assoc] at h
    rw [prod_insert ha, ← mul_assoc]
    rcases hc a (mem_insert_self a s) with h | h | h <;> rw [h]
    · exact ih _ hc' hF
    · exact ih _ hc' hG
    · rw [mul_sub, sub_mul]
      exact S.sub_mem (ih _ hc' hF) (ih _ hc' hG)

omit [DecidableEq ι] in
/-- `∑_{A ⊆ s} 4^{|s| - |A|} = 5^|s|`. -/
theorem sum_powerset_four_pow (s : Finset ι) :
    ∑ A ∈ s.powerset, (4 : ℝ) ^ (#s - #A) = 5 ^ #s := by
  have h := sum_pow_mul_eq_add_pow (1 : ℝ) 4 s
  norm_num at h
  exact h

end Turnpike.FactorBound
