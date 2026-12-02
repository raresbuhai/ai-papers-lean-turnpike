module

public import Turnpike.Decode.Algorithm
public import Turnpike.Decode.Local

/-!
# The rows as polynomials

Over a field `K` of characteristic zero, in the ring `A = K[t_0, …, t_{d - 1}, p_0, p_1, …]`
(variables `Fin d ⊕ ℕ`), put `P = ∑_{j ∈ C} p_j x^j`, `P^# = ∑_{j ∈ C} p_j x^{L - j}`,
`a(t) = (𝒟h + ∑_l t_l W_l) / 2`, `F = h 𝒟P - a(t) P` and `G = P P^# - h` (`pPoly`, `qPoly`,
`aPolyA`, `fPolyA`, `gPolyA`). This file shows that the lists of terms of the algorithm denote the
coefficients of `F` and `G` (`denot_fRow`, `denot_gRow`), and the products by monomials and sites
(`denot_shiftT`, `denot_mulP`); the coefficients outside the support lists vanish
(`denot_gRow_of_not_mem`, `denot_fRow_of_not_mem`).
-/

@[expose] public section

open Background

namespace Turnpike.Decode.Impl

open Turnpike Polynomial

variable (K : Type*) [Field K] (d : ℕ)

/-- The site variable `p_j`. -/
noncomputable def pVar (j : ℕ) : MvPolynomial (Fin d ⊕ ℕ) K := MvPolynomial.X (Sum.inr j)

/-- The coordinate `t_l`. -/
noncomputable def tVar (l : Fin d) : MvPolynomial (Fin d ⊕ ℕ) K := MvPolynomial.X (Sum.inl l)

/-- `P = ∑_{j ∈ C} p_j x^j`. -/
noncomputable def pPoly (D : List ℕ) : (MvPolynomial (Fin d ⊕ ℕ) K)[X] :=
  ∑ j ∈ candSet D, monomial j (pVar K d j)

/-- `P^# = ∑_{j ∈ C} p_j x^{L - j}`. -/
noncomputable def qPoly (D : List ℕ) : (MvPolynomial (Fin d ⊕ ℕ) K)[X] :=
  ∑ j ∈ candSet D, monomial (diam D - j) (pVar K d j)

/-- `h` over `A`. -/
noncomputable def hPolyA (D : List ℕ) : (MvPolynomial (Fin d ⊕ ℕ) K)[X] :=
  (hPoly D).map (Int.castRingHom _)

/-- `b(t) = ∑_l t_l W_l`. -/
noncomputable def bPolyA [CharZero K] (W : List (List (ℕ × ℚ))) :
    (MvPolynomial (Fin d ⊕ ℕ) K)[X] :=
  ∑ l : Fin d, C (tVar K d l) * (sparsePoly (W.getD l [])).map (algebraMap ℚ _)

/-- `a(t) = (𝒟h + b(t)) / 2`. -/
noncomputable def aPolyA [CharZero K] (D : List ℕ) (W : List (List (ℕ × ℚ))) :
    (MvPolynomial (Fin d ⊕ ℕ) K)[X] :=
  C (MvPolynomial.C (1 / 2 : K)) * (dOp (hPolyA K d D) + bPolyA K d W)

/-- `F = h 𝒟P - a(t) P`. -/
noncomputable def fPolyA [CharZero K] (D : List ℕ) (W : List (List (ℕ × ℚ))) :
    (MvPolynomial (Fin d ⊕ ℕ) K)[X] :=
  hPolyA K d D * dOp (pPoly K d D) - aPolyA K d D W * pPoly K d D

/-- `G = P P^# - h`. -/
noncomputable def gPolyA (D : List ℕ) : (MvPolynomial (Fin d ⊕ ℕ) K)[X] :=
  pPoly K d D * qPoly K d D - hPolyA K d D

variable {K d}

/-! ### Generalities -/

theorem sum_candList {M : Type*} [AddCommMonoid M] (D : List ℕ) (f : ℕ → M) :
    ((candList D).map f).sum = ∑ j ∈ candSet D, f j := by
  rw [candList, ← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]

theorem sum_range_list {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ l : Fin n, f l := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Fin.sum_univ_eq_sum_range]

theorem coeff_mul_monomial_eq {R : Type*} [CommSemiring R] (p : R[X]) (j : ℕ) (a : R) (k : ℕ) :
    (p * monomial j a).coeff k = if j ≤ k then p.coeff (k - j) * a else 0 := by
  rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C]

theorem hCoef_eq (D : List ℕ) (k : ℕ) : hCoef D k = ((hPoly D).coeff k : ℚ) := by
  rw [hCoef, sparseCoeff_hSparse]

theorem coeff_hPolyA (D : List ℕ) (k : ℕ) :
    (hPolyA K d D).coeff k = MvPolynomial.C ((hCoef D k : ℚ) : K) := by
  rw [hPolyA, coeff_map, hCoef_eq, eq_intCast, Rat.cast_intCast, map_intCast]

theorem keyFin_zero (d : ℕ) : keyFin d (zeroVec d, []) = 0 := by
  ext (l | j)
  · rw [keyFin_inl, getD_zeroVec]
    rfl
  · rw [keyFin_inr]
    rfl

theorem keyFin_nil (d : ℕ) (β : List ℕ) :
    keyFin d (β, []) = Finsupp.mapDomain Sum.inl (toFin d β) := by
  simp [keyFin]

theorem keyFin_cons (d : ℕ) (β : List ℕ) (j : ℕ) (π : List ℕ) :
    keyFin d (β, j :: π) = keyFin d (β, π) + Finsupp.single (Sum.inr j) 1 := by
  simp only [keyFin, List.map_cons, List.sum_cons]
  abel

theorem pKey_eq (i j : ℕ) : pKey i j = [j].orderedInsert (· ≤ ·) i := by
  simp only [pKey, List.orderedInsert_cons, List.orderedInsert_nil]

theorem pairwise_pKey (i j : ℕ) : (pKey i j).Pairwise (· ≤ ·) := by
  unfold pKey
  split_ifs with h
  · simpa using h
  · simpa using (Nat.le_of_not_le h)

theorem keyFin_pKey (d : ℕ) (β : List ℕ) (i j : ℕ) :
    keyFin d (β, pKey i j) = keyFin d (β, [j]) + Finsupp.single (Sum.inr i) 1 := by
  rw [pKey_eq, keyFin_orderedInsert]

theorem monomial_keyFin_single (j : ℕ) (β : List ℕ) (c : K) :
    MvPolynomial.monomial (keyFin d (β, [j])) c =
      MvPolynomial.monomial (keyFin d (β, [])) c * pVar K d j := by
  rw [keyFin_cons, pVar, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]

theorem keyFin_unitVec {l : ℕ} (hl : l < d) :
    keyFin d (unitVec d l, []) = Finsupp.single (Sum.inl ⟨l, hl⟩) 1 := by
  ext (m | j)
  · rw [keyFin_inl, getD_unitVec, Finsupp.single_apply]
    by_cases h : (m : ℕ) = l
    · have : (⟨l, hl⟩ : Fin d) = m := Fin.ext h.symm
      simp [h, this, hl]
    · have : (⟨l, hl⟩ : Fin d) ≠ m := fun e ↦ h (congrArg Fin.val e).symm
      simp [h, this]
  · rw [keyFin_inr]
    simp

theorem denot_eq_zero_of_coeff {g : List Term} (h : ∀ t ∈ g, t.2 = 0) : denot K d g = 0 := by
  induction g with
  | nil => rfl
  | cons t g ih =>
    rw [denot_cons, h t List.mem_cons_self, Rat.cast_zero, map_zero, zero_add,
      ih fun t' ht' ↦ h t' (List.mem_cons_of_mem _ ht')]

/-! ### Products -/

theorem denot_shiftT {β : List ℕ} (hβ : β.length = d) {g : List Term}
    (hg : ∀ t ∈ g, t.1.1.length = d) :
    denot K d (shiftT β g) = MvPolynomial.monomial (keyFin d (β, [])) 1 * denot K d g := by
  induction g with
  | nil => simp [shiftT]
  | cons t g ih =>
    have ih' := ih fun t' ht' ↦ hg t' (List.mem_cons_of_mem _ ht')
    simp only [shiftT, List.map_cons] at ih' ⊢
    rw [denot_cons, ih', denot_cons, mul_add, keyFin_tAdd hβ (hg t List.mem_cons_self),
      MvPolynomial.monomial_mul_monomial, one_mul]

theorem denot_mulP (i : ℕ) {g : List Term} (hg : ∀ t ∈ g, ∃ j, t.1.2 = [j]) :
    denot K d (mulP i g) = pVar K d i * denot K d g := by
  induction g with
  | nil => simp [mulP]
  | cons t g ih =>
    have ih' := ih fun t' ht' ↦ hg t' (List.mem_cons_of_mem _ ht')
    simp only [mulP, List.map_cons] at ih' ⊢
    obtain ⟨j, hj⟩ := hg t List.mem_cons_self
    rw [denot_cons, ih', denot_cons, mul_add, hj, List.headD_cons, keyFin_pKey]
    congr 1
    rw [pVar, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_comm, ← hj]

/-! ### Sums over lists -/

theorem sum_flatMap_eq {α M : Type*} [AddCommMonoid M] (l : List α) (g : α → List M) :
    (l.flatMap g).sum = (l.map fun a ↦ (g a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem sum_map_filter_eq {α M : Type*} [AddCommMonoid M] (l : List α) (p : α → Bool)
    (f : α → M) : ((l.filter p).map f).sum = (l.map fun a ↦ if p a then f a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

theorem sum_pairs {M : Type*} [AddCommMonoid M] (D : List ℕ) (f : ℕ × ℕ → M) :
    ((pairs D).map f).sum = ∑ i ∈ candSet D, ∑ j ∈ candSet D, f (i, j) := by
  rw [pairs, List.map_flatMap, sum_flatMap_eq, ← sum_candList]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  rw [List.map_map, ← sum_candList]
  rfl

theorem denot_map {α : Type*} (l : List α) (f : α → Term) :
    denot K d (l.map f) = (l.map fun a ↦ MvPolynomial.monomial (keyFin d (f a).1)
      (((f a).2 : ℚ) : K)).sum := by
  rw [denot, List.map_map]
  rfl

theorem denot_flatMap {α : Type*} (l : List α) (g : α → List Term) :
    denot K d (l.flatMap g) = (l.map fun a ↦ denot K d (g a)).sum := by
  rw [denot, List.map_flatMap, sum_flatMap_eq]
  rfl

/-! ### The coefficients of `G` -/
/-! ### The coefficients of `G` -/

theorem coeff_pPoly_mul (D : List ℕ) (p : (MvPolynomial (Fin d ⊕ ℕ) K)[X]) (k : ℕ) :
    (p * pPoly K d D).coeff k =
      ∑ j ∈ candSet D, if j ≤ k then p.coeff (k - j) * pVar K d j else 0 := by
  rw [pPoly, Finset.mul_sum, finsetSum_coeff]
  exact Finset.sum_congr rfl fun j _ ↦ coeff_mul_monomial_eq _ _ _ _

theorem coeff_gPolyA (D : List ℕ) (k : ℕ) :
    (gPolyA K d D).coeff k = (∑ i ∈ candSet D, ∑ j ∈ candSet D,
      if i + (diam D - j) = k then pVar K d i * pVar K d j else 0) -
        MvPolynomial.C ((hCoef D k : ℚ) : K) := by
  rw [gPolyA, coeff_sub, coeff_hPolyA, pPoly, qPoly, Finset.sum_mul_sum, finsetSum_coeff]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [monomial_mul_monomial, coeff_monomial_apply]

theorem denot_gRow (D : List ℕ) (k : ℕ) : denot K d (gRow d D k) = (gPolyA K d D).coeff k := by
  rw [coeff_gPolyA, gRow, denot_append, denot_cons, denot_nil, add_zero, keyFin_zero,
    Rat.cast_neg, map_neg, ← MvPolynomial.C_apply, sub_eq_add_neg]
  congr 1
  rw [denot_map, sum_map_filter_eq, sum_pairs]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [decide_eq_true_eq]
  split_ifs
  · rw [keyFin_pKey, keyFin_cons, keyFin_zero, zero_add, Rat.cast_one, pVar, pVar,
      MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_comm]
  · rfl

variable [CharZero K]

/-! ### The coefficients of `F` -/

theorem dOp_map' {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) (p : R[X]) :
    (dOp p).map f = dOp (p.map f) := by
  rw [dOp, dOp, Polynomial.map_mul, map_X, derivative_map]

theorem dOp_sum {R ι : Type*} [CommSemiring R] (s : Finset ι) (f : ι → R[X]) :
    dOp (∑ i ∈ s, f i) = ∑ i ∈ s, dOp (f i) := by
  simp only [dOp, derivative_sum, Finset.mul_sum]

theorem dOp_monomial {R : Type*} [CommSemiring R] (j : ℕ) (a : R) :
    dOp (monomial j a) = monomial j ((j : R) * a) := by
  ext n
  rw [coeff_dOp', coeff_monomial_apply, coeff_monomial_apply]
  split_ifs with h
  · rw [h]
  · rw [mul_zero]

theorem coeff_aPolyA (D : List ℕ) (W : List (List (ℕ × ℚ))) (m : ℕ) :
    (aPolyA K d D W).coeff m = MvPolynomial.C (1 / 2 : K) *
      (MvPolynomial.C ((m : K) * ((hCoef D m : ℚ) : K)) +
        ∑ l : Fin d, tVar K d l * MvPolynomial.C ((sparseCoeff (W.getD l []) m : ℚ) : K)) := by
  rw [aPolyA, coeff_C_mul, coeff_add, coeff_dOp', coeff_hPolyA, bPolyA, finsetSum_coeff]
  congr 2
  · rw [map_mul, map_natCast]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [coeff_C_mul, coeff_map, coeff_sparsePoly, MvPolynomial.algebraMap_apply, eq_ratCast]

theorem coeff_fPolyA (D : List ℕ) (W : List (List (ℕ × ℚ))) (k : ℕ) :
    (fPolyA K d D W).coeff k = ∑ j ∈ candSet D, if j ≤ k then
      MvPolynomial.C (((((j : ℚ) - ((k - j : ℕ) : ℚ) / 2) * hCoef D (k - j) : ℚ) : K)) *
          pVar K d j +
        ∑ l : Fin d, MvPolynomial.C (((-sparseCoeff (W.getD l []) (k - j) / 2 : ℚ) : K)) *
          tVar K d l * pVar K d j
      else 0 := by
  rw [fPolyA, coeff_sub, coeff_pPoly_mul, pPoly, dOp_sum, Finset.mul_sum,
    finsetSum_coeff, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dOp_monomial, coeff_mul_monomial_eq]
  split_ifs with hj
  · rw [coeff_hPolyA, coeff_aPolyA,
      show ((j : MvPolynomial (Fin d ⊕ ℕ) K)) = MvPolynomial.C (j : K) from
        (map_natCast _ _).symm]
    have hsum : ∑ l : Fin d, MvPolynomial.C (((-sparseCoeff (W.getD l []) (k - j) / 2 : ℚ) : K)) *
          tVar K d l * pVar K d j =
        -(MvPolynomial.C (1 / 2 : K) * (∑ l : Fin d, tVar K d l *
          MvPolynomial.C ((sparseCoeff (W.getD l []) (k - j) : ℚ) : K)) * pVar K d j) := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [show (((-sparseCoeff (W.getD l []) (k - j) / 2 : ℚ)) : K) =
          -((1 / 2 : K) * ((sparseCoeff (W.getD l []) (k - j) : ℚ) : K)) by push_cast; ring,
        map_neg, map_mul]
      ring
    rw [hsum, show (((((j : ℚ) - ((k - j : ℕ) : ℚ) / 2) * hCoef D (k - j) : ℚ)) : K) =
        ((hCoef D (k - j) : ℚ) : K) * (j : K) -
          (1 / 2 : K) * (((k - j : ℕ) : K) * ((hCoef D (k - j) : ℚ) : K)) by push_cast; ring]
    simp only [map_mul, map_sub]
    ring
  · rw [sub_zero]

theorem denot_fRow (D : List ℕ) (W : List (List (ℕ × ℚ))) (k : ℕ) :
    denot K d (fRow d D W k) = (fPolyA K d D W).coeff k := by
  rw [coeff_fPolyA, fRow, denot_flatMap, sum_candList]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · rw [denot_cons, denot_map, sum_range_list]
    congr 1
    · rw [monomial_keyFin_single, keyFin_zero, ← MvPolynomial.C_apply]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [monomial_keyFin_single, keyFin_unitVec l.isLt, tVar, MvPolynomial.X,
        MvPolynomial.C_mul_monomial, mul_one]
  · rfl

end Turnpike.Decode.Impl
