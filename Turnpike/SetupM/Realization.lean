module

public import Turnpike.SetupM.Distances
public import Turnpike.SetupM.Realizing

/-!
# Normalized realizations are realizing polynomials

A normalized realization `X` of `D` consists of natural numbers, since each point is its distance
to an occurrence of `0`; write `X` as the points of a list `l` of naturals. Its site polynomial
`P = ∑_{u ∈ l} x^u = ∑_u m_u x^u` (`listPoly l`) is realizing (`isRealizingM_listPoly`): the
coefficients are the multiplicities, the constant term is the multiplicity of `0`, the degree is
the largest point, which is the diameter, `P(1) = |X| = n`, and
`P P^# = ∑_{u, v ∈ l} x^{u + L - v}` is `h` by counting ordered pairs of occurrences
(`listPoly_mul_revPoly`): the diagonal gives `n x^L`, and each unordered pair of distinct
occurrences at distance `d` gives `x^{L + d} + x^{L - d}`.

The list of its sites `sitesOf D P` has the same entries as `l` (`perm_sitesOf`), so `X` is the
multiset of sites of `P` (`exists_isRealizingM_listPoly`). Also: `sitesOf` is
nondecreasing (`sitesOf_pairwise`), and it is `n` copies of `0` when `L = 0`
(`sitesOf_eq_replicate`).
-/

@[expose] public section

namespace Turnpike.SetupM

open Polynomial Finset Setup

/-! ### The site polynomial of a list of naturals -/

/-- The site polynomial `∑_{u ∈ l} x^u` of a list of naturals, with multiplicity. -/
noncomputable def listPoly (l : List ℕ) : ℤ[X] := (l.map fun u ↦ (X : ℤ[X]) ^ u).sum

/-- `∑_{u ∈ l} x^{L - u}`, the reversal of `listPoly l` when `L` is its largest entry. -/
noncomputable def revPoly (L : ℕ) (l : List ℕ) : ℤ[X] := (l.map fun u ↦ (X : ℤ[X]) ^ (L - u)).sum

theorem listPoly_cons (a : ℕ) (l : List ℕ) : listPoly (a :: l) = X ^ a + listPoly l := by
  simp [listPoly]

theorem revPoly_cons (L a : ℕ) (l : List ℕ) : revPoly L (a :: l) = X ^ (L - a) + revPoly L l := by
  simp [revPoly]

theorem coeff_listPoly (l : List ℕ) (k : ℕ) : (listPoly l).coeff k = l.count k := by
  induction l with
  | nil => simp [listPoly]
  | cons a l ih =>
    rw [listPoly_cons, coeff_add, ih, coeff_X_pow, List.count_cons]
    by_cases h : k = a
    · subst h; simp [add_comm]
    · simp [h, Ne.symm h]

theorem coeff_revPoly {L : ℕ} {l : List ℕ} (hl : ∀ u ∈ l, u ≤ L) (k : ℕ) :
    (revPoly L l).coeff k = if k ≤ L then (l.count (L - k) : ℤ) else 0 := by
  induction l with
  | nil => simp [revPoly]
  | cons a l ih =>
    have ha := hl a (List.mem_cons_self ..)
    rw [revPoly_cons, coeff_add, ih fun u hu ↦ hl u (List.mem_cons_of_mem _ hu), coeff_X_pow,
      List.count_cons]
    by_cases hk : k ≤ L
    · by_cases h : k = L - a
      · rw [ite_eq_left h, ite_eq_left hk, ite_eq_left hk, ite_eq_left (by simp; omega)]
        push_cast; ring
      · rw [ite_eq_right h, ite_eq_left hk, ite_eq_left hk, ite_eq_right (by simp; omega)]
        simp
    · rw [ite_eq_right (by omega), ite_eq_right hk, ite_eq_right hk, add_zero]

theorem eval_one_listPoly (l : List ℕ) : (listPoly l).eval 1 = l.length := by
  induction l with
  | nil => simp [listPoly]
  | cons a l ih =>
    rw [listPoly_cons, eval_add, ih, eval_pow, eval_X, one_pow, List.length_cons]
    push_cast; ring

/-- Counting ordered pairs of occurrences: `P P^# = n x^L + ∑_d (x^{L + d} + x^{L - d})`, over
the distances `d` of pairs of distinct occurrences. -/
theorem listPoly_mul_revPoly {L : ℕ} {l : List ℕ} (hl : ∀ u ∈ l, u ≤ L) :
    listPoly l * revPoly L l = C (l.length : ℤ) * X ^ L +
      ((natDists l).map fun d ↦ (X : ℤ[X]) ^ (L + d) + X ^ (L - d)).sum := by
  induction l with
  | nil => simp [listPoly, revPoly, natDists_nil]
  | cons a l ih =>
    have ha := hl a (List.mem_cons_self ..)
    have hl' : ∀ u ∈ l, u ≤ L := fun u hu ↦ hl u (List.mem_cons_of_mem _ hu)
    have key : X ^ a * revPoly L l + listPoly l * X ^ (L - a) =
        ((l.map (natDist a)).map fun d ↦ (X : ℤ[X]) ^ (L + d) + X ^ (L - d)).sum := by
      rw [revPoly, listPoly, ← List.sum_map_mul_left, ← List.sum_map_mul_right,
        ← List.sum_map_add, List.map_map]
      congr 1
      refine List.map_congr_left fun b hb ↦ ?_
      have hb := hl' b hb
      simp only [Function.comp_apply, ← pow_add]
      unfold natDist
      rcases le_total a b with h | h
      · rw [show a + (L - b) = L - (a - b + (b - a)) by omega,
          show b + (L - a) = L + (a - b + (b - a)) by omega, add_comm]
      · rw [show a + (L - b) = L + (a - b + (b - a)) by omega,
          show b + (L - a) = L - (a - b + (b - a)) by omega]
    have hL : (X : ℤ[X]) ^ a * X ^ (L - a) = X ^ L := by rw [← pow_add, Nat.add_sub_cancel' ha]
    rw [listPoly_cons, revPoly_cons, natDists_cons, List.map_append, List.sum_append,
      ← key, List.length_cons, Nat.cast_succ, C_add, C_1]
    linear_combination ih hl' + hL

/-- The reversal of the site polynomial of a list with largest entry `L`. -/
theorem reverse_listPoly {L : ℕ} {l : List ℕ} (hl : ∀ u ∈ l, u ≤ L)
    (hdeg : (listPoly l).natDegree = L) : (listPoly l).reverse = revPoly L l := by
  ext k
  rw [Polynomial.coeff_reverse, hdeg, coeff_revPoly hl]
  by_cases hk : k ≤ L
  · rw [revAt_le hk, coeff_listPoly, ite_eq_left hk]
  · rw [← revAtFun_eq, revAtFun, ite_eq_right hk, ite_eq_right hk, coeff_listPoly, Nat.cast_eq_zero]
    exact List.count_eq_zero.2 fun h ↦ hk (hl k h)

theorem diam_mem_of_ne_nil {D : List ℕ} (hD : D ≠ []) : diam D ∈ D := by
  induction D with
  | nil => exact absurd rfl hD
  | cons e D ih =>
    simp only [diam, List.foldr_cons] at ih ⊢
    rcases max_choice e (D.foldr max 0) with h | h
    · rw [h]; exact List.mem_cons_self ..
    · rw [h]
      by_cases hD' : D = []
      · subst hD'
        simp only [List.foldr_nil, Nat.max_zero, List.mem_singleton] at h ⊢
        omega
      · exact List.mem_cons_of_mem _ (ih hD')

/-- The site polynomial of a list of naturals containing `0` with distances `D` (and with
`numPoints D` entries) is realizing. -/
theorem isRealizingM_listPoly {D : List ℕ} {l : List ℕ} (h0 : 0 ∈ l)
    (hD : (natDists l : Multiset ℕ) = D) (hlen : l.length = numPoints D) :
    IsRealizingM D (listPoly l) := by
  have hmemD : ∀ d, d ∈ natDists l ↔ d ∈ D := fun d ↦ by
    rw [← Multiset.mem_coe, hD, Multiset.mem_coe]
  have hle : ∀ u ∈ l, u ≤ diam D := by
    intro u hu
    rcases Nat.eq_zero_or_pos u with rfl | hu0
    · exact Nat.zero_le _
    have := (hmemD _).1 (natDist_mem_natDists h0 hu hu0.ne)
    rw [show natDist 0 u = u by unfold natDist; omega] at this
    exact le_diam this
  have hL : diam D ∈ l := by
    by_cases hD0 : diam D = 0
    · rwa [hD0]
    have hne : D ≠ [] := fun h ↦ hD0 (by rw [h]; rfl)
    obtain ⟨a, ha, b, hb, hab⟩ := exists_of_mem_natDists ((hmemD _).2 (diam_mem_of_ne_nil hne))
    have h1 := hle a ha
    have h2 := hle b hb
    unfold natDist at hab
    rcases (show a = diam D ∨ b = diam D by omega) with h | h
    · rwa [← h]
    · rwa [← h]
  have hdeg : (listPoly l).natDegree = diam D := by
    refine natDegree_eq_of_le_of_coeff_ne_zero
      (natDegree_le_iff_coeff_eq_zero.2 fun N hN ↦ ?_) ?_
    · rw [coeff_listPoly, Nat.cast_eq_zero]
      exact List.count_eq_zero.2 fun h ↦ absurd (hle N h) (not_le.2 hN)
    · rw [coeff_listPoly, Nat.cast_ne_zero]
      exact (List.count_pos_iff.2 hL).ne'
  refine ⟨fun k ↦ ?_, ?_, hdeg, ?_, ?_⟩
  · rw [coeff_listPoly]; exact Nat.cast_nonneg _
  · rw [coeff_listPoly, Nat.cast_pos]; exact List.count_pos_iff.2 h0
  · rw [eval_one_listPoly, hlen]
  · rw [reverse_listPoly hle hdeg, listPoly_mul_revPoly hle, hlen, hPoly]
    congr 1
    exact ((Multiset.coe_eq_coe.1 hD).map _).sum_eq

/-! ### The sites of a realizing polynomial -/

theorem sum_candList {M : Type*} [AddCommMonoid M] (D : List ℕ) (F : ℕ → M) :
    ((candList D).map F).sum = ∑ k ∈ candSet D, F k := by
  rw [Finset.sum_eq_multiset_sum, ← Finset.sort_eq (candSet D) (· ≤ ·), Multiset.map_coe,
    Multiset.sum_coe]
  rfl

/-- The number of occurrences of `x` in the sites of `P`. -/
theorem count_sitesOf (D : List ℕ) (P : ℤ[X]) (x : ℕ) :
    (sitesOf D P).count x = if x ∈ candSet D then (P.coeff x).toNat else 0 := by
  rw [sitesOf, List.count_flatMap, sum_candList]
  simp only [Function.comp_apply, List.count_replicate, beq_iff_eq]
  rw [Finset.sum_ite_eq']

/-- The sites of `P` are listed in nondecreasing order. -/
theorem sitesOf_pairwise (D : List ℕ) (P : ℤ[X]) : (sitesOf D P).Pairwise (· ≤ ·) := by
  rw [sitesOf, List.pairwise_flatMap]
  refine ⟨fun a _ ↦ List.pairwise_replicate.2 (Or.inr le_rfl), ?_⟩
  refine (Finset.pairwise_sort (candSet D) (· ≤ ·)).imp fun h x hx y hy ↦ ?_
  rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]
  exact h

/-- When all distances vanish, the realizing polynomial is the constant `n`. -/
theorem sitesOf_eq_replicate {D : List ℕ} {P : ℤ[X]} (hP : IsRealizingM D P)
    (hL : diam D = 0) : sitesOf D P = List.replicate (numPoints D) 0 := by
  have hC : candSet D = {0} := by
    rw [candSet, hL, Finset.range_zero, Finset.filter_empty, Finset.union_empty,
      Finset.pair_eq_singleton]
  have h0 : P.coeff 0 = numPoints D := by
    have h := hP.2.2.2.1
    rw [eq_C_of_natDegree_eq_zero (hP.2.2.1.trans hL), eval_C] at h
    exact h
  rw [sitesOf, candList, hC, Finset.sort_singleton, List.flatMap_singleton, h0, Int.toNat_natCast]

/-- The sites of a realizing polynomial whose coefficients count the entries of `l` are the
entries of `l`, in some order. -/
theorem perm_sitesOf {D : List ℕ} {P : ℤ[X]} (hP : IsRealizingM D P) {l : List ℕ}
    (hl : ∀ k, P.coeff k = l.count k) : (sitesOf D P).Perm l := by
  refine List.perm_iff_count.2 fun x ↦ ?_
  rw [count_sitesOf]
  split_ifs with hx
  · rw [hl, Int.toNat_natCast]
  · have : P.coeff x = 0 := by
      by_contra h
      exact hx (IsRealizingM.mem_candSet_of_coeff_ne_zero hP h)
    rw [hl, Nat.cast_eq_zero] at this
    exact this.symm

/-! ### The bridge -/

/-- A normalized realization consists of natural numbers, given by a list. -/
theorem exists_list_of_isNormalized {D : List ℕ} {X : Multiset ℝ} (hX : IsRealization D X)
    (hN : IsNormalized X) :
    ∃ l : List ℕ, X = ((l.map ((↑) : ℕ → ℝ) : List ℝ) : Multiset ℝ) := by
  have hnat : ∀ x ∈ X, ∃ k : ℕ, (k : ℝ) = x := by
    intro x hx
    rcases eq_or_lt_of_le (hN.2 x hx) with h | h
    · exact ⟨0, by simp [← h]⟩
    · have hmem : x ∈ distances X := by
        rw [distances_eq, ← Multiset.count_pos, Multiset.count_sub, Multiset.count_replicate,
          ite_eq_right h.ne, Nat.sub_zero, Multiset.count_pos, Multiset.mem_map]
        refine ⟨s(0, x), Multiset.mk_mem_sym2_iff.2 ⟨hN.1, hx⟩, ?_⟩
        rw [absDist_mk, zero_sub, abs_neg, abs_of_pos h]
      rw [hX.2, Multiset.mem_coe] at hmem
      obtain ⟨d, -, hd⟩ := List.mem_map.1 hmem
      exact ⟨d, hd⟩
  refine ⟨(X.map fun x ↦ ⌊x⌋₊).toList, ?_⟩
  rw [← Multiset.map_coe, Multiset.coe_toList, Multiset.map_map]
  conv_lhs => rw [← Multiset.map_id X]
  refine Multiset.map_congr rfl fun x hx ↦ ?_
  obtain ⟨k, rfl⟩ := hnat x hx
  simp

/-- Every normalized realization is the multiset of sites of a realizing polynomial. -/
theorem exists_isRealizingM_listPoly {D : List ℕ} {X : Multiset ℝ}
    (hX : IsRealization D X) (hN : IsNormalized X) :
    ∃ P, IsRealizingM D P ∧ X = sites (sitesOf D P) := by
  obtain ⟨l, rfl⟩ := exists_list_of_isNormalized hX hN
  have hD : (natDists l : Multiset ℕ) = D := by
    have h := hX.2
    rw [distances_coe, ← Multiset.map_coe, ← Multiset.map_coe] at h
    exact Multiset.map_injective Nat.cast_injective h
  have h0 : 0 ∈ l := by
    have h := hN.1
    rw [Multiset.mem_coe, List.mem_map] at h
    obtain ⟨k, hk, hk0⟩ := h
    rwa [Nat.cast_eq_zero.1 hk0] at hk
  have hlen : l.length = numPoints D := by
    rw [← card_of_isRealization hX, Multiset.coe_card, List.length_map]
  have hP := isRealizingM_listPoly h0 hD hlen
  refine ⟨listPoly l, hP, ?_⟩
  rw [sites, Multiset.coe_eq_coe]
  exact ((perm_sitesOf hP (coeff_listPoly l)).map _).symm

end Turnpike.SetupM
