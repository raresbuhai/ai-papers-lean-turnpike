module

public import Turnpike.SpanM.Defs

/-!
# Sparse polynomials as dense vectors

A sparse polynomial (a list of pairs `(exponent, coefficient)`) has coefficient `sparseCoeff l e`
at `x^e` (`coeff_sparsePoly`). On a list of exponents `E`, its coefficients form the dense vector
`denseOf E l`. The coefficients at `E` are a linear map `ℚ[X] → ℚ^E` (`coeffsAt`), so linear
independence of the dense vectors gives linear independence of the polynomials
(`linearIndependent_of_dense`); conversely, when `E` contains every exponent listed, a linear
relation between dense vectors is a relation between the polynomials
(`sparsePoly_mem_span_of_dense`).
-/

@[expose] public section

open Background

namespace Turnpike.SpanM.Impl

open Polynomial

/-- The sparse coefficient of a cons. -/
theorem sparseCoeff_cons {R : Type*} [AddCommMonoid R] (p : ℕ × R) (l : List (ℕ × R)) (e : ℕ) :
    sparseCoeff (p :: l) e = (if p.1 = e then p.2 else 0) + sparseCoeff l e := by
  unfold sparseCoeff
  by_cases h : p.1 = e <;> simp [h]

@[simp]
theorem sparseCoeff_nil {R : Type*} [AddCommMonoid R] (e : ℕ) :
    sparseCoeff ([] : List (ℕ × R)) e = 0 := rfl

/-- The coefficients of a sparse polynomial. -/
theorem coeff_sparsePoly {R : Type*} [Semiring R] (l : List (ℕ × R)) (e : ℕ) :
    (sparsePoly l).coeff e = sparseCoeff l e := by
  induction l with
  | nil => simp [sparsePoly]
  | cons p l ih =>
    have h : sparsePoly (p :: l) = C p.2 * X ^ p.1 + sparsePoly l := by
      simp [sparsePoly]
    rw [h, coeff_add, coeff_C_mul_X_pow, ih, sparseCoeff_cons]
    by_cases hp : p.1 = e
    · simp [hp]
    · simp [hp, Ne.symm hp]

/-- A sparse coefficient at an exponent that is not listed is zero. -/
theorem sparseCoeff_eq_zero {R : Type*} [AddCommMonoid R] {l : List (ℕ × R)} {e : ℕ}
    (h : ∀ p ∈ l, p.1 ≠ e) : sparseCoeff l e = 0 := by
  unfold sparseCoeff
  rw [List.filter_eq_nil_iff.2 (fun p hp ↦ by simpa using h p hp)]
  rfl

@[simp]
theorem sparsePoly_nil {R : Type*} [Semiring R] : sparsePoly ([] : List (ℕ × R)) = 0 := rfl

/-- The coefficients at the exponents `E`, as a linear map. -/
noncomputable def coeffsAt (E : List ℕ) : ℚ[X] →ₗ[ℚ] (Fin E.length → ℚ) where
  toFun p := fun i ↦ p.coeff E[i]
  map_add' p q := by ext i; simp
  map_smul' c p := by ext i; simp

theorem vecOf_denseOf (E : List ℕ) (l : List (ℕ × ℚ)) (i : Fin E.length) :
    vecOf E.length (denseOf E l) i = sparseCoeff l E[i] := by
  simp [vecOf, denseOf, List.getD_eq_getElem?_getD]

theorem coeffsAt_sparsePoly (E : List ℕ) (l : List (ℕ × ℚ)) :
    coeffsAt E (sparsePoly l) = vecOf E.length (denseOf E l) := by
  ext i
  rw [vecOf_denseOf]
  exact coeff_sparsePoly l _

/-- Independent dense vectors come from independent polynomials. -/
theorem linearIndependent_of_dense {ι : Type*} (E : List ℕ) (f : ι → List (ℕ × ℚ))
    (h : LinearIndependent ℚ fun i ↦ vecOf E.length (denseOf E (f i))) :
    LinearIndependent ℚ fun i ↦ sparsePoly (f i) := by
  refine LinearIndependent.of_comp (coeffsAt E) ?_
  convert h using 1
  ext i : 1
  simp [coeffsAt_sparsePoly]

/-- A relation between dense vectors on a list of exponents containing all listed exponents is a
relation between the polynomials. -/
theorem sparsePoly_mem_span_of_dense {ι : Type*} [Finite ι] {E : List ℕ}
    {l : List (ℕ × ℚ)} {f : ι → List (ℕ × ℚ)} (hl : ∀ p ∈ l, p.1 ∈ E)
    (hf : ∀ i, ∀ p ∈ f i, p.1 ∈ E)
    (h : vecOf E.length (denseOf E l) ∈
      Submodule.span ℚ (Set.range fun i ↦ vecOf E.length (denseOf E (f i)))) :
    sparsePoly l ∈ Submodule.span ℚ (Set.range fun i ↦ sparsePoly (f i)) := by
  have := Fintype.ofFinite ι
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 h
  refine (Submodule.mem_span_range_iff_exists_fun ℚ).2 ⟨c, ?_⟩
  ext e
  rw [finsetSum_coeff, coeff_sparsePoly]
  simp only [AddMonoidAlgebra.coeff_smul_apply, coeff_sparsePoly, smul_eq_mul]
  by_cases he : e ∈ E
  · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem he
    have := congrFun hc ⟨n, hn⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecOf_denseOf] at this
    exact this
  · rw [sparseCoeff_eq_zero (e := e) fun p hp hpe ↦ he (hpe ▸ hl p hp)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [sparseCoeff_eq_zero (e := e) fun p hp hpe ↦ he (hpe ▸ hf i p hp), mul_zero]

/-- The range of a function on the entries of a list. -/
theorem range_getElem {α β : Type*} (l : List α) (f : α → β) :
    Set.range (fun k : Fin l.length ↦ f l[k]) = f '' {a | a ∈ l} := by
  ext y
  simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨l[k], List.getElem_mem _, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem ha
    exact ⟨⟨n, hn⟩, rfl⟩

end Turnpike.SpanM.Impl
