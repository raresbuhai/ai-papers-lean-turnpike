module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Real embeddings of a totally real field, and the trace of a totally positive integer

Let `K` be a totally real number field. Every embedding `σ : K → ℂ` takes real values, so it is a
ring homomorphism `realEmb σ : K → ℝ`. There are `d = [K : ℚ]` of them.

* `prod_norm_embedding`: for `x ∈ 𝓞 K`, the product of `|σ x|` over the embeddings is the absolute
  norm of the principal ideal `(x)` (the norm of `x` is the product of its conjugates).
* `card_le_sum_realEmb`: if `x ≠ 0` is an algebraic integer with `σ x > 0` for every `σ` (a totally
  positive integer), then `∑_σ σ x ≥ d`. Indeed `∏_σ σ x = |N(x)| ≥ 1`, and
  `σ x - 1 ≥ log σ x` gives `∑_σ σ x - d ≥ log ∏_σ σ x ≥ 0` (the arithmetic-geometric mean
  inequality).
-/

@[expose] public section

namespace Turnpike.FactorBound

open NumberField Ideal

variable {K : Type*} [Field K]

section IsTotallyReal

variable [IsTotallyReal K]

/-- An embedding `σ : K → ℂ` of a totally real field, as a ring homomorphism `K → ℝ`. -/
noncomputable def realEmb (σ : K →+* ℂ) : K →+* ℝ :=
  (IsTotallyReal.complexEmbedding_isReal σ).embedding

@[simp]
theorem coe_realEmb_apply (σ : K →+* ℂ) (x : K) : (realEmb σ x : ℂ) = σ x :=
  ComplexEmbedding.IsReal.coe_embedding_apply _ x

/-- The real embeddings are injective. -/
theorem realEmb_injective (σ : K →+* ℂ) : Function.Injective (realEmb σ) :=
  (realEmb σ).injective

end IsTotallyReal

variable [NumberField K]

/-- The product of the absolute values of the conjugates of an algebraic integer is the absolute
norm of the principal ideal it generates. -/
theorem prod_norm_embedding (x : 𝓞 K) :
    ∏ σ : K →+* ℂ, ‖σ (x : K)‖ = (absNorm (span {x}) : ℝ) := by
  classical
  have h := congr(‖$(Algebra.norm_eq_prod_embeddings ℚ ℂ (x : K))‖)
  rw [norm_prod, ← Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun σ ↦ ‖σ (x : K)‖)
    (fun σ ↦ ‖σ (x : K)‖) fun _ ↦ by simp [RingHom.equivRatAlgHom_apply]] at h
  rw [← h, absNorm_span_singleton, ← Algebra.coe_norm_int, eq_ratCast, Rat.cast_intCast,
    Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]

/-- **The trace of a totally positive algebraic integer** is at least the degree: if `x` is an
algebraic integer and `σ x > 0` for every embedding `σ`, then `∑_σ σ x ≥ [K : ℚ]`. -/
theorem card_le_sum_realEmb [IsTotallyReal K] {x : K} (hx : IsIntegral ℤ x)
    (hpos : ∀ σ : K →+* ℂ, 0 < realEmb σ x) :
    (Fintype.card (K →+* ℂ) : ℝ) ≤ ∑ σ : K →+* ℂ, realEmb σ x := by
  obtain ⟨y, rfl⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).mp hx
  have hy : y ≠ 0 := by
    rintro rfl
    have := hpos (Classical.arbitrary _)
    rw [map_zero, map_zero] at this
    exact lt_irrefl 0 this
  -- The product of the conjugates is the norm, at least `1`.
  have hprod : 1 ≤ ∏ σ : K →+* ℂ, realEmb σ (algebraMap (𝓞 K) K y) := by
    have h := prod_norm_embedding y
    rw [Finset.prod_congr rfl fun σ _ ↦ by
      rw [← coe_realEmb_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos σ)]] at h
    rw [h]
    exact Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (by
      rw [Ne, absNorm_eq_zero_iff, span_singleton_eq_bot]
      exact hy))
  have hlog : 0 ≤ ∑ σ : K →+* ℂ, Real.log (realEmb σ (algebraMap (𝓞 K) K y)) := by
    rw [← Real.log_prod fun σ _ ↦ (hpos σ).ne']
    exact Real.log_nonneg hprod
  have hle : ∑ σ : K →+* ℂ, Real.log (realEmb σ (algebraMap (𝓞 K) K y)) ≤
      ∑ σ : K →+* ℂ, (realEmb σ (algebraMap (𝓞 K) K y) - 1) :=
    Finset.sum_le_sum fun σ _ ↦ Real.log_le_sub_one_of_pos (hpos σ)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_one] at hle
  linarith

end Turnpike.FactorBound
