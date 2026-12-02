module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Reducing the monomials of top degree (Lemma 7.3)

Let `u_1, …, u_d` be affine forms in `t = (t_1, …, t_d)` whose linear parts are independent
(an invertible matrix `r`), let `e_i` be natural numbers with `∑ e_i < D`, and let `𝓡` be a space of
polynomials containing every `q · ∏_{k ≤ e_i} (u_i - k)` with `deg q + e_i + 1 ≤ D`. Then every
polynomial `f` of degree at most `D` is congruent modulo `𝓡` to a polynomial of degree below `D`
(`exists_reduction`).

The proof follows the paper. A monomial `∏ u_i^{μ_i}` in the `u_i` of degree `D` has some
`μ_i > e_i`, since `D > ∑ e_i`; replacing `u_i^{e_i + 1}` by `∏_{k ≤ e_i} (u_i - k)` changes it by a
polynomial of degree below `D` and leaves an element of `𝓡` (`prod_pow_mem`). Every polynomial of
degree at most `D` is a combination of such monomials, by the affine change of variables
`t = r⁻¹ (u - c)`, which does not increase degrees (`totalDegree_aeval_le`).
-/

@[expose] public section

namespace Turnpike.Decode

open MvPolynomial Finset

variable {d : ℕ}

/-- Substituting polynomials of degree at most one does not increase the degree. -/
theorem totalDegree_aeval_le (g : Fin d → MvPolynomial (Fin d) ℂ)
    (hg : ∀ m, (g m).totalDegree ≤ 1) (f : MvPolynomial (Fin d) ℂ) :
    (aeval g f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun μ hμ ↦ ?_
  rw [aeval_monomial, algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hμ)
  rw [Finsupp.sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine (totalDegree_pow _ _).trans ?_
  simpa using Nat.mul_le_mul_left (μ i) (hg i)

/-- A product of powers of polynomials of degree at most one. -/
theorem totalDegree_prod_pow_le (u : Fin d → MvPolynomial (Fin d) ℂ)
    (hu : ∀ i, (u i).totalDegree ≤ 1) (s : Finset (Fin d)) (μ : Fin d → ℕ) :
    (∏ i ∈ s, u i ^ μ i).totalDegree ≤ ∑ i ∈ s, μ i := by
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (totalDegree_pow _ _).trans ?_
  simpa using Nat.mul_le_mul_left (μ i) (hu i)

/-- `u^m - ∏_{k < m} (u - k)` has degree below `m` (for `m ≥ 1`). -/
theorem totalDegree_pow_sub_prod_le {u : MvPolynomial (Fin d) ℂ} (hu : u.totalDegree ≤ 1)
    (m : ℕ) : (u ^ (m + 1) - ∏ k ∈ range (m + 1), (u - (k : MvPolynomial (Fin d) ℂ))).totalDegree
      ≤ m := by
  induction m with
  | zero =>
    simp only [zero_add, pow_one, range_one, prod_singleton, Nat.cast_zero, sub_zero, sub_self,
      totalDegree_zero, le_refl]
  | succ m ih =>
    have hrw : u ^ (m + 1 + 1) - ∏ k ∈ range (m + 1 + 1), (u - (k : MvPolynomial (Fin d) ℂ)) =
        ((m + 1 : ℕ) : MvPolynomial (Fin d) ℂ) * u ^ (m + 1) +
          (u ^ (m + 1) - ∏ k ∈ range (m + 1), (u - (k : MvPolynomial (Fin d) ℂ))) *
            (u - ((m + 1 : ℕ) : MvPolynomial (Fin d) ℂ)) := by
      rw [prod_range_succ _ (m + 1)]
      ring
    rw [hrw]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      rw [← map_natCast C, totalDegree_C, zero_add]
      refine (totalDegree_pow _ _).trans ?_
      simpa using Nat.mul_le_mul_left (m + 1) hu
    · refine (totalDegree_mul _ _).trans ?_
      have h2 : (u - ((m + 1 : ℕ) : MvPolynomial (Fin d) ℂ)).totalDegree ≤ 1 := by
        refine (totalDegree_sub _ _).trans (max_le hu ?_)
        rw [← map_natCast C, totalDegree_C]
        exact Nat.zero_le _
      omega

section Reduction

variable {D : ℕ} (𝓡 : Submodule ℂ (MvPolynomial (Fin d) ℂ)) (u : Fin d → MvPolynomial (Fin d) ℂ)
  (e : Fin d → ℕ)

/-- Every monomial `∏ u_i^{μ_i}` of degree at most `D` is in `𝓡` plus the polynomials of degree
below `D`. -/
theorem prod_pow_mem (hu : ∀ i, (u i).totalDegree ≤ 1) (he : ∑ i, e i < D)
    (hV : ∀ i (q : MvPolynomial (Fin d) ℂ), q.totalDegree + e i + 1 ≤ D →
      q * ∏ k ∈ range (e i + 1), (u i - (k : MvPolynomial (Fin d) ℂ)) ∈ 𝓡)
    (μ : Fin d → ℕ) (hμ : ∑ i, μ i ≤ D) :
    ∏ i, u i ^ μ i ∈ 𝓡 ⊔ restrictTotalDegree (Fin d) ℂ (D - 1) := by
  by_cases hlow : ∑ i, μ i ≤ D - 1
  · refine Submodule.mem_sup_right ((mem_restrictTotalDegree _ _ _).2 ?_)
    exact (totalDegree_prod_pow_le u hu _ μ).trans hlow
  obtain ⟨i, hi⟩ : ∃ i, e i + 1 ≤ μ i := by
    by_contra hcon
    simp only [not_exists, not_le] at hcon
    have : ∑ i, μ i ≤ ∑ i, e i := Finset.sum_le_sum fun i _ ↦ Nat.lt_succ_iff.1 (hcon i)
    omega
  set q := u i ^ (μ i - (e i + 1)) * ∏ j ∈ univ.erase i, u j ^ μ j
  have hsplit : ∏ i, u i ^ μ i = q * u i ^ (e i + 1) := by
    rw [← Finset.mul_prod_erase univ _ (mem_univ i), show μ i = μ i - (e i + 1) + (e i + 1) by
      omega, pow_add]
    simp only [q]
    ring
  have hsum : ∑ j, μ j = μ i + ∑ j ∈ univ.erase i, μ j :=
    (Finset.add_sum_erase _ _ (mem_univ i)).symm
  have hq : q.totalDegree ≤ D - (e i + 1) := by
    refine (totalDegree_mul _ _).trans ?_
    have h1 : (u i ^ (μ i - (e i + 1))).totalDegree ≤ μ i - (e i + 1) := by
      refine (totalDegree_pow _ _).trans ?_
      simpa using Nat.mul_le_mul_left (μ i - (e i + 1)) (hu i)
    have h2 := totalDegree_prod_pow_le u hu (univ.erase i) μ
    omega
  rw [hsplit]
  have hrw : q * u i ^ (e i + 1) = q * ∏ k ∈ range (e i + 1), (u i - (k : MvPolynomial (Fin d) ℂ)) +
      q * (u i ^ (e i + 1) - ∏ k ∈ range (e i + 1), (u i - (k : MvPolynomial (Fin d) ℂ))) := by
    ring
  rw [hrw]
  refine Submodule.add_mem_sup (hV i q (by omega)) ((mem_restrictTotalDegree _ _ _).2 ?_)
  refine (totalDegree_mul _ _).trans ?_
  have := totalDegree_pow_sub_prod_le (hu i) (e i)
  omega

/-- **Lemma 7.3, the top-degree part.** If the linear parts of the affine forms
`u_i = c_i + ∑_l r_il t_l` are independent, `∑ e_i < D`, and `𝓡` contains
`q ∏_{k ≤ e_i} (u_i - k)` whenever `deg q + e_i + 1 ≤ D`, then every `f` of degree at most `D` is
congruent modulo `𝓡` to a polynomial of degree below `D`. -/
theorem exists_reduction (c : Fin d → ℂ) (r : Matrix (Fin d) (Fin d) ℂ) (hr : r.det ≠ 0)
    (he : ∑ i, e i < D)
    (hV : ∀ i (q : MvPolynomial (Fin d) ℂ), q.totalDegree + e i + 1 ≤ D →
      q * ∏ k ∈ range (e i + 1),
        (C (c i) + ∑ l, C (r i l) * X l - (k : MvPolynomial (Fin d) ℂ)) ∈ 𝓡)
    {f : MvPolynomial (Fin d) ℂ} (hf : f.totalDegree ≤ D) :
    ∃ R : MvPolynomial (Fin d) ℂ, R.totalDegree < D ∧ f - R ∈ 𝓡 := by
  set u : Fin d → MvPolynomial (Fin d) ℂ := fun i ↦ C (c i) + ∑ l, C (r i l) * X l
  have hu : ∀ i, (u i).totalDegree ≤ 1 := by
    intro i
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_C]
      exact Nat.zero_le _
    · refine totalDegree_finsetSum_le fun l _ ↦ ?_
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_X _).le
  -- the inverse change of variables
  set ψ : Fin d → MvPolynomial (Fin d) ℂ := fun m ↦ ∑ l, C (r⁻¹ m l) * (X l - C (c l))
  have hψ : ∀ m, (ψ m).totalDegree ≤ 1 := by
    intro m
    refine totalDegree_finsetSum_le fun l _ ↦ ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le ?_)
    rw [totalDegree_C]
    exact Nat.zero_le _
  have hinv : (aeval u).comp (aeval ψ) = AlgHom.id ℂ (MvPolynomial (Fin d) ℂ) := by
    refine algHom_ext fun m ↦ ?_
    rw [AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
    simp only [ψ, map_sum, map_mul, map_sub, aeval_C, aeval_X, algebraMap_eq, u,
      add_sub_cancel_left, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hk : ∀ k, ∑ l, C (r⁻¹ m l) * (C (r l k) * X k) =
        C ((r⁻¹ * r) m k) * (X k : MvPolynomial (Fin d) ℂ) := by
      intro k
      rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_mul]
      ring
    simp only [hk, Matrix.nonsing_inv_mul r (isUnit_iff_ne_zero.2 hr), Matrix.one_apply]
    simp
  have hf' : f = aeval u (aeval ψ f) := by
    rw [← AlgHom.comp_apply, hinv, AlgHom.id_apply]
  set g := aeval ψ f
  have hg : g.totalDegree ≤ D := (totalDegree_aeval_le ψ hψ f).trans hf
  have hmem : f ∈ 𝓡 ⊔ restrictTotalDegree (Fin d) ℂ (D - 1) := by
    rw [hf', g.as_sum, map_sum]
    refine Submodule.sum_mem _ fun μ hμ ↦ ?_
    have : aeval u (monomial μ (g.coeff μ)) = g.coeff μ • ∏ i, u i ^ μ i := by
      rw [aeval_monomial, algebraMap_eq, ← smul_eq_C_mul,
        Finsupp.prod_fintype _ _ (fun i ↦ pow_zero _)]
    rw [this]
    refine Submodule.smul_mem _ _ (prod_pow_mem 𝓡 u e hu he hV μ ?_)
    have := (le_totalDegree hμ).trans hg
    rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at this
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 hmem
  refine ⟨y, ?_, ?_⟩
  · have := (mem_restrictTotalDegree _ _ _).1 hy
    omega
  · rw [← hxy, add_sub_cancel_right]
    exact hx

end Reduction

end Turnpike.Decode
