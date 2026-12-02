module

public import Turnpike.FactorBound.Bound
public import Turnpike.FactorBound.Factor
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# A bound on nonreciprocal factors over totally real fields

Theorem 6.3 of the paper (`five_fourths_pow_card_nonrec_le`). Let `K` be a totally real number field
and `f ∈ ℤ[x]` positive on `[0, ∞)`. If `r` is the number of monic irreducible factors of `f` in
`K[x]` that are not proportional to their reversals, counted with multiplicity, then
`(5/4)^r ≤ ‖f‖`, the sum of the squares of the coefficients of `f`.

Write `p^*` for the reversal of `p`, `d` for the number of embeddings `σ : K → ℝ` (all embeddings
into `ℂ` are real), and `Φ(p) = ∑_σ ‖σ p‖` for `p ∈ K[x]`. The proof:

1. **Factorization** (`map_eq_C_mul_prod_normalizedFactors`). In `K[x]`, `f = a ∏ g` over the
   normalized factors `g`, `a = lead(f)`. Index the nonreciprocal ones as `F_1, …, F_r` and let
   `H = a ∏ (the others)`, so `f = H ∏ F_i`. The `F_i` are monic and `F_i^* ≠ F_i`.
2. **Positivity** (`realEmb_coeff_zero_pos`). For every `σ`, `σ F_i` is a monic real polynomial of
   positive degree dividing `f`, which is positive on `[0, ∞)`; by the intermediate value theorem
   `σ(F_i(0)) > 0`. In particular `f(0) ≠ 0` and `F_i(0) ≠ 0`.
3. **Orientations** (`mul_prod_ite_mul_reverse`, `embNormSq_eq_of_mul_reverse_eq`). For `B ⊆ [r]`
   let `Q_B = H ∏_i (F_i^* if i ∈ B, else F_i)`. Since reversal is multiplicative over a domain and
   `F^** = F`, `Q_B Q_B^* = f f^*`; comparing the middle coefficients of `σ(Q_B Q_B^*)` and
   `σ(f f^*)` gives `‖σ Q_B‖ = ‖σ f‖ = ‖f‖` for every `σ`.
4. **Integrality** (`isIntegral_coeff_of_mul_reverse`). `Q_B` has algebraic integer coefficients:
   by Kronecker's theorem (proved from Gauss's lemma for content ideals over the Dedekind domain
   `𝓞 K`), every product `q_i q_j` of coefficients of `Q_B` is an algebraic integer since
   `Q_B Q_B^* = f f^* ∈ ℤ[x]`; take `q_i²`.
5. **Parallelogram law** (`two_pow_mul_sum_powerset`). With `M_i = F_i - F_i^*`,
   `P_i = F_i + F_i^*` and `R_A = H ∏_i (M_i if i ∈ A, else P_i)`,
   `∑_A Φ(R_A) = 2^r ∑_B Φ(Q_B) = 4^r d ‖f‖`.
6. **One coefficient per `A`** (`card_mul_four_pow_le`). Let `t = tc(H ∏_{i ∈ A} M_i) ≠ 0` (`tc`
   is the trailing coefficient). Then `tc(R_A) = ρ_A = t ∏_{i ∉ A} (F_i(0) + 1)`. The polynomials
   `B_± = H ∏_i (M_i if i ∈ A, else F_i, resp. F_i^*)` are `ℤ`-combinations of the `Q_B`
   (`mul_prod_mem`), so `c_+ = tc(B_+) = t ∏_{i ∉ A} F_i(0)` and `c_- = tc(B_-) = t` are algebraic
   integers, and `x = c_+ c_-` is a nonzero totally positive algebraic integer (step 2). Since
   `(v + 1)² ≥ 4 v` for `v = σ(F_i(0))`, `(σ ρ_A)² ≥ 4^{r - |A|} σ x`, and `∑_σ σ x ≥ d` because
   `∏_σ σ x = |N(x)| ≥ 1` (`card_le_sum_realEmb`). Hence
   `Φ(R_A) ≥ ∑_σ (σ ρ_A)² ≥ d 4^{r - |A|}`.
7. **Conclusion** (`card_mul_five_pow_le`). `d 5^r = d ∑_A 4^{r - |A|} ≤ ∑_A Φ(R_A) = 4^r d ‖f‖`,
   so `(5/4)^r ≤ ‖f‖`.

Files:

* `Cube.lean`: the parallelogram law on the cube and multilinearity (steps 5 and 6), and
  `∑_A 4^{r - |A|} = 5^r`.
* `NormSq.lean`: reversals, trailing coefficients, and the norm `‖p‖` (step 3).
* `Gauss.lean`: Gauss's lemma for content ideals, Kronecker's theorem, integrality (step 4).
* `Embeddings.lean`: the real embeddings, and the trace of a totally positive integer (step 6).
* `Factor.lean`: the factorization and positivity (steps 1 and 2).
* `Bound.lean`: the bound `d 5^r ≤ 4^r Φ(f)` for `f = H ∏ F_i` (steps 3 to 7).
* `Main.lean` (this file): the theorem.
-/

@[expose] public section

namespace Turnpike.FactorBound

open Polynomial UniqueFactorizationMonoid NumberField

/-- For an integer polynomial `f`, `Φ(f) = d ‖f‖`: every embedding fixes `f`. -/
theorem embNormSq_map_int {K : Type*} [Field K] [NumberField K] [IsTotallyReal K] (f : ℤ[X]) :
    embNormSq (f.map (algebraMap ℤ K)) =
      Fintype.card (K →+* ℂ) * ∑ j ∈ Finset.range (f.natDegree + 1), (f.coeff j : ℝ) ^ 2 := by
  have h : ∀ σ : K →+* ℂ, normSq ((f.map (algebraMap ℤ K)).map (realEmb σ)) =
      ∑ j ∈ Finset.range (f.natDegree + 1), (f.coeff j : ℝ) ^ 2 := by
    intro σ
    rw [Polynomial.map_map,
      RingHom.ext_int ((realEmb σ).comp (algebraMap ℤ K)) (Int.castRingHom ℝ)]
    have hsupp : (f.map (Int.castRingHom ℝ)).support ⊆ Finset.range (f.natDegree + 1) := by
      have := supp_subset_range_natDegree_succ (p := f.map (Int.castRingHom ℝ))
      rwa [natDegree_map_eq_of_injective (RingHom.injective_int _)] at this
    rw [normSq_eq_sum_of_support_subset hsupp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_map, eq_intCast]
  rw [embNormSq, Finset.sum_congr rfl fun σ _ ↦ h σ, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]

open Classical in
/-- **Theorem 6.3**: the number `r` of nonreciprocal monic irreducible factors of `f` over a
totally real field, with multiplicity, satisfies `(5/4)^r ≤ ‖f‖`. -/
theorem five_fourths_pow_card_nonrec_le {K : Type} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {f : ℤ[X]}
    (hpos : ∀ x : ℝ, 0 ≤ x → 0 < (f.map (Int.castRingHom ℝ)).eval x) :
    (5 / 4 : ℝ) ^ ((normalizedFactors (f.map (algebraMap ℤ K))).filter
        fun g ↦ ∀ c : K, g.reverse ≠ C c * g).card ≤
      ∑ j ∈ Finset.range (f.natDegree + 1), (f.coeff j : ℝ) ^ 2 := by
  have hf0 : f.coeff 0 ≠ 0 := by
    have h := hpos 0 le_rfl
    rw [← coeff_zero_eq_eval_zero, coeff_map, eq_intCast] at h
    exact_mod_cast h.ne'
  have hf : f ≠ 0 := fun h ↦ hf0 (by rw [h, coeff_zero])
  have hinj : Function.Injective (algebraMap ℤ K) := (algebraMap ℤ K).injective_int
  generalize hN : (normalizedFactors (f.map (algebraMap ℤ K))).filter
    (fun g ↦ ∀ c : K, g.reverse ≠ C c * g) = N
  -- Step 1: `f = H ∏ F_i` with `F_i` the nonreciprocal factors, listed.
  set H : K[X] := C (f.leadingCoeff : K) * ((normalizedFactors (f.map (algebraMap ℤ K))).filter
    fun g ↦ ¬ ∀ c : K, g.reverse ≠ C c * g).prod
  generalize hl : N.toList = l
  have hfac : f.map (algebraMap ℤ K) = H * ∏ i : Fin l.length, l[i.val] := by
    rw [Fin.prod_univ_getElem, ← hl, Multiset.prod_toList, ← hN, mul_assoc,
      mul_comm (Multiset.prod _), Multiset.prod_filter_mul_prod_filter_not,
      ← map_eq_C_mul_prod_normalizedFactors hf]
  have hmem : ∀ i : Fin l.length, l[i.val] ∈ normalizedFactors (f.map (algebraMap ℤ K)) ∧
      ∀ c : K, l[i.val].reverse ≠ C c * l[i.val] := fun i ↦ by
    have h : l[i.val] ∈ N := by
      rw [← Multiset.mem_toList, hl]
      exact List.getElem_mem _
    rw [← hN] at h
    exact Multiset.mem_filter.mp h
  -- Steps 2 to 7.
  have hcore := card_mul_five_pow_le (K := K) (H := H) (F := fun i : Fin l.length ↦ l[i.val])
    (by
      rw [← hfac, coeff_map, eq_intCast]
      exact Int.cast_ne_zero.mpr hf0)
    (by
      intro n
      rw [← hfac, reverse_map hinj, ← Polynomial.map_mul, coeff_map]
      exact isIntegral_algebraMap)
    (fun i ↦ monic_of_mem_normalizedFactors (hmem i).1)
    (fun i h ↦ (hmem i).2 1 (by rw [C_1, one_mul]; exact h))
    (fun σ i ↦ realEmb_coeff_zero_pos hpos (hmem i).1 σ)
  rw [← hfac, embNormSq_map_int, Fintype.card_fin, ← hl, Multiset.length_toList] at hcore
  have hd : (0 : ℝ) < Fintype.card (K →+* ℂ) := Nat.cast_pos.mpr Fintype.card_pos
  have h54 : (5 : ℝ) ^ N.card ≤ 4 ^ N.card * ∑ j ∈ Finset.range (f.natDegree + 1),
      (f.coeff j : ℝ) ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hd
    linarith
  rw [div_pow, div_le_iff₀ (by positivity), mul_comm]
  exact h54

end Turnpike.FactorBound
