module

public import Turnpike.FactorBound.Embeddings
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# The monic irreducible factors of a polynomial positive on `[0, ∞)`

Let `K` be a number field and `f ∈ ℤ[X]`.

* `map_eq_C_mul_prod_normalizedFactors`: in `K[X]`, `f = lead(f) ∏ g` over the monic irreducible
  factors `g` of `f` (the normalized factors, with multiplicity).
* `coeff_zero_pos_of_dvd`: a monic real polynomial `g` of positive degree dividing a polynomial
  that is positive on `[0, ∞)` has `g(0) > 0`. Otherwise `g(0) ≤ 0 < g(x₁)` for large `x₁`, since
  `g` is monic, and the intermediate value theorem gives a root of `g`, hence of `p`, in
  `[0, x₁]`.
* `realEmb_coeff_zero_pos`: if `K` is totally real and `f` is positive on `[0, ∞)`, then every
  monic irreducible factor `g` of `f` in `K[X]` has `σ(g(0)) > 0` for every embedding
  `σ : K → ℝ`, by the previous item applied to `σ g`, which divides `σ f = f`.
-/

@[expose] public section

namespace Turnpike.FactorBound

open Polynomial UniqueFactorizationMonoid

variable {K : Type*} [Field K]

/-- Over a field of characteristic zero, an integer polynomial is its leading coefficient times the
product of its normalized (monic irreducible) factors. -/
theorem map_eq_C_mul_prod_normalizedFactors [CharZero K] [DecidableEq K] {f : ℤ[X]} (hf : f ≠ 0) :
    f.map (algebraMap ℤ K) =
      C (f.leadingCoeff : K) * (normalizedFactors (f.map (algebraMap ℤ K))).prod := by
  have hinj : Function.Injective (algebraMap ℤ K) := (algebraMap ℤ K).injective_int
  have hfK : f.map (algebraMap ℤ K) ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hf
  obtain ⟨u, hu⟩ := prod_normalizedFactors hfK
  obtain ⟨c, hc0, hcu⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hmon : (normalizedFactors (f.map (algebraMap ℤ K))).prod.Monic := by
    have := monic_multiset_prod_of_monic (normalizedFactors (f.map (algebraMap ℤ K))) id
      fun g hg ↦ by
        rw [id, ← normalize_normalized_factor g hg]
        exact monic_normalize (ne_zero_of_mem_normalizedFactors hg)
    simpa using this
  have hlead := congrArg leadingCoeff hu
  rw [← hcu, leadingCoeff_mul, hmon.leadingCoeff, leadingCoeff_C, one_mul,
    leadingCoeff_map_of_injective hinj, eq_intCast] at hlead
  conv_lhs => rw [← hu, ← hcu, hlead, mul_comm]

/-- The normalized factors of a polynomial over a field are monic. -/
theorem monic_of_mem_normalizedFactors [DecidableEq K] {p g : K[X]}
    (hg : g ∈ normalizedFactors p) : g.Monic := by
  rw [← normalize_normalized_factor g hg]
  exact monic_normalize (ne_zero_of_mem_normalizedFactors hg)

/-- A monic real polynomial of positive degree that divides a polynomial positive on `[0, ∞)` is
positive at `0`. -/
theorem coeff_zero_pos_of_dvd {g p : ℝ[X]} (hg : g.Monic) (hdeg : 0 < g.natDegree)
    (hdvd : g ∣ p) (hpos : ∀ x : ℝ, 0 ≤ x → 0 < p.eval x) : 0 < g.coeff 0 := by
  by_contra! h
  have hlim := tendsto_atTop_of_leadingCoeff_nonneg (P := g)
    (natDegree_pos_iff_degree_pos.mp hdeg) (by rw [hg.leadingCoeff]; exact zero_le_one)
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp (hlim.eventually_ge_atTop 1)
  have h1 : 1 ≤ g.eval (max x₁ 0) := hx₁ _ (le_max_left _ _)
  have h0 : (0 : ℝ) ∈ Set.Icc (g.eval 0) (g.eval (max x₁ 0)) :=
    ⟨by rw [← coeff_zero_eq_eval_zero]; exact h, by linarith⟩
  obtain ⟨x₀, ⟨hx₀, -⟩, hroot⟩ := intermediate_value_Icc (le_max_right x₁ 0)
    (g.continuousOn (s := Set.Icc 0 (max x₁ 0))) h0
  exact (hpos x₀ hx₀).ne' (eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hroot)

/-- **Positivity.** If `K` is totally real and `f ∈ ℤ[X]` is positive on `[0, ∞)`, then every monic
irreducible factor `g` of `f` in `K[X]` has `σ(g(0)) > 0` for every embedding `σ`. -/
theorem realEmb_coeff_zero_pos [NumberField.IsTotallyReal K] [DecidableEq K] {f : ℤ[X]}
    (hpos : ∀ x : ℝ, 0 ≤ x → 0 < (f.map (Int.castRingHom ℝ)).eval x) {g : K[X]}
    (hg : g ∈ normalizedFactors (f.map (algebraMap ℤ K))) (σ : K →+* ℂ) :
    0 < realEmb σ (g.coeff 0) := by
  have hmon := monic_of_mem_normalizedFactors hg
  have hdeg : 0 < g.natDegree := natDegree_pos_iff_degree_pos.mpr
    (degree_pos_of_irreducible (irreducible_of_normalized_factor g hg))
  have hdvd : g.map (realEmb σ) ∣ f.map (Int.castRingHom ℝ) := by
    have h := Polynomial.map_dvd (realEmb σ) (dvd_of_mem_normalizedFactors hg)
    rwa [Polynomial.map_map, RingHom.ext_int ((realEmb σ).comp (algebraMap ℤ K))
      (Int.castRingHom ℝ)] at h
  have h := coeff_zero_pos_of_dvd (hmon.map _)
    (by rwa [natDegree_map_eq_of_injective (realEmb_injective σ)]) hdvd hpos
  rwa [coeff_map] at h

end Turnpike.FactorBound
