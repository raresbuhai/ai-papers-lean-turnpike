module

public import Turnpike.Defs

/-!
# Realizing polynomials: basic facts

Facts about the polynomials of §3 of *Polynomial-time reconstruction from pairwise distances on a
line* that only use the definitions.

* `coeff_dOp`, `dOp_mul`: `𝒟 = x d/dx` multiplies the coefficient of `x^k` by `k`, and is a
  derivation.
* `coeff_hPoly`: the coefficients of `h`; `eval_one_hPoly`: `h(1) = n + 2 |D|`.
* For a realizing polynomial `P` (`IsRealizing`): its coefficients and those of `P^#`
  (`IsRealizing.coeff_reverse`), the sites lie in the candidate set `C`
  (`IsRealizing.mem_candSet_of_coeff_ne_zero`, also for `P^#`), and `P` has exactly
  `numPoints D` sites (`IsRealizing.eval_one`, `IsRealizing.sum_candSet_coeff`). For the latter,
  the middle coefficient of `P P^# = h` gives `P(1) ≥ n` and evaluation at `1` gives
  `P(1)² = n + 2 |D| < n + n²`.
* `bPoly_add_dOp_hPoly`: `b_P + 𝒟h = 2 (𝒟P) P^#`, since `𝒟` is a derivation.
* `isCentered_bPoly`: `b_P` is centered. Its coefficient at `a` is `∑ (u + v - L) P_u P_v` over
  the exponents `u, v ≤ L` of `P` with `u + L - v = a`; swapping `u` and `v` reflects `a` to
  `2L - a`.
-/

public section

namespace Turnpike.Setup

open Polynomial Finset

/-! ### The operator `𝒟` -/

theorem coeff_dOp {R : Type*} [CommSemiring R] (p : R[X]) (n : ℕ) :
    (dOp p).coeff n = n * p.coeff n := by
  rcases n with _ | n
  · simp [dOp]
  · rw [dOp, coeff_X_mul, coeff_derivative]
    push_cast
    ring

theorem dOp_mul {R : Type*} [CommSemiring R] (p q : R[X]) :
    dOp (p * q) = dOp p * q + p * dOp q := by
  simp only [dOp, derivative_mul]
  ring

/-! ### Sums over antidiagonals -/

/-- A sum over the antidiagonal of `a` of terms supported on `S × T`, as a double sum. -/
theorem sum_antidiagonal_eq_sum_sum {M : Type*} [AddCommMonoid M] (S T : Finset ℕ)
    (f : ℕ → ℕ → M) (hf : ∀ i j, f i j ≠ 0 → i ∈ S ∧ j ∈ T) (a : ℕ) :
    ∑ x ∈ antidiagonal a, f x.1 x.2 = ∑ i ∈ S, ∑ j ∈ T, if i + j = a then f i j else 0 := by
  rw [← Finset.sum_product' (f := fun i j ↦ if i + j = a then f i j else 0), ← sum_filter]
  symm
  apply Finset.sum_subset
  · intro x hx
    rw [mem_filter] at hx
    exact mem_antidiagonal.2 hx.2
  · intro x hx hx'
    by_contra h
    exact hx' (mem_filter.2 ⟨mem_product.2 (hf _ _ h), mem_antidiagonal.1 hx⟩)

/-! ### The polynomial `h` -/

theorem le_diam {D : List ℕ} {d : ℕ} (hd : d ∈ D) : d ≤ diam D := by
  induction D with
  | nil => simp at hd
  | cons e D ih =>
    simp only [diam, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 hd with rfl | hd
    · exact le_max_left _ _
    · exact (ih hd).trans (le_max_right _ _)

theorem diam_le {D : List ℕ} {M : ℕ} (h : ∀ d ∈ D, d ≤ M) : diam D ≤ M := by
  induction D with
  | nil => exact Nat.zero_le _
  | cons e D ih =>
    simp only [diam, List.foldr_cons] at ih ⊢
    exact max_le (h e (List.mem_cons_self ..)) (ih fun d hd ↦ h d (List.mem_cons_of_mem _ hd))

theorem coeff_hPoly (D : List ℕ) (e : ℕ) :
    (hPoly D).coeff e = (if e = diam D then (numPoints D : ℤ) else 0) +
      (D.map fun d ↦ (if e = diam D + d then 1 else 0) +
        (if e = diam D - d then 1 else 0)).sum := by
  rw [hPoly, coeff_add, coeff_C_mul_X_pow, coeff_list_sum, List.map_map]
  congr 2
  refine List.map_congr_left fun d _ ↦ ?_
  simp [coeff_X_pow]

theorem eval_one_hPoly (D : List ℕ) : (hPoly D).eval 1 = numPoints D + 2 * D.length := by
  rw [hPoly, eval_add, eval_listSum, List.map_map]
  simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, Function.comp_def, eval_add]
  have : ∀ l : List ℕ, (l.map fun _ ↦ (1 + 1 : ℤ)).sum = 2 * l.length := fun l ↦ by
    induction l with
    | nil => simp
    | cons d l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; push_cast; ring
  rw [this]

/-- A positive `d` with a nonzero coefficient of `h` at `L + d` is a distance. -/
theorem mem_of_coeff_hPoly_ne_zero {D : List ℕ} {d : ℕ} (hd : 0 < d)
    (h : (hPoly D).coeff (diam D + d) ≠ 0) : d ∈ D := by
  by_contra hmem
  apply h
  rw [coeff_hPoly, ite_eq_right (by omega), zero_add]
  refine List.sum_eq_zero fun x hx ↦ ?_
  obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hx
  have : d' ≠ d := fun h ↦ hmem (h ▸ hd')
  rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

theorem numPoints_le_coeff_hPoly (D : List ℕ) : (numPoints D : ℤ) ≤ (hPoly D).coeff (diam D) := by
  rw [coeff_hPoly, ite_eq_left rfl]
  refine le_add_of_nonneg_right (List.sum_nonneg fun x hx ↦ ?_)
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hx
  split_ifs <;> simp

/-! ### The candidate set -/

theorem diam_sub_mem_candSet {D : List ℕ} {c : ℕ} (hc : c ∈ candSet D) :
    diam D - c ∈ candSet D := by
  unfold candSet at hc ⊢
  rcases mem_union.1 hc with hc | hc
  · rcases mem_insert.1 hc with rfl | hc
    · simp
    · rw [mem_singleton.1 hc, Nat.sub_self]; simp
  · rw [mem_filter, mem_range] at hc
    obtain ⟨hcL, hc0, hcD, hLc⟩ := hc
    refine mem_union_right _ (mem_filter.2 ⟨mem_range.2 (by omega), by omega, hLc, ?_⟩)
    rwa [Nat.sub_sub_self hcL.le]

theorem le_diam_of_mem_candSet {D : List ℕ} {c : ℕ} (hc : c ∈ candSet D) : c ≤ diam D := by
  unfold candSet at hc
  rcases mem_union.1 hc with hc | hc
  · rcases mem_insert.1 hc with rfl | hc
    · exact Nat.zero_le _
    · exact (mem_singleton.1 hc).le
  · exact (mem_range.1 (mem_filter.1 hc).1).le

theorem zero_mem_candSet (D : List ℕ) : 0 ∈ candSet D := by simp [candSet]

theorem diam_mem_candSet (D : List ℕ) : diam D ∈ candSet D := by simp [candSet]

/-! ### Realizing polynomials -/

/-- A coefficientwise lower bound for products of polynomials with nonnegative coefficients. -/
theorem le_coeff_mul {p q : ℤ[X]} (hp : ∀ k, 0 ≤ p.coeff k) (hq : ∀ k, 0 ≤ q.coeff k)
    (i j : ℕ) : p.coeff i * q.coeff j ≤ (p * q).coeff (i + j) := by
  rw [coeff_mul]
  exact Finset.single_le_sum (f := fun x : ℕ × ℕ ↦ p.coeff x.1 * q.coeff x.2) (a := (i, j))
    (fun x _ ↦ mul_nonneg (hp _) (hq _)) (mem_antidiagonal.2 rfl)

namespace IsRealizing

variable {D : List ℕ} {P : ℤ[X]}

theorem ne_zero (hP : IsRealizing D P) : P ≠ 0 := fun h ↦ by
  simpa [h] using hP.2.1

theorem coeff_eq_zero_of_lt (hP : IsRealizing D P) {k : ℕ} (hk : diam D < k) : P.coeff k = 0 :=
  coeff_eq_zero_of_natDegree_lt (hP.2.2.1 ▸ hk)

theorem le_diam_of_coeff_ne_zero (hP : IsRealizing D P) {k : ℕ} (hk : P.coeff k ≠ 0) :
    k ≤ diam D := by
  by_contra h
  exact hk (coeff_eq_zero_of_lt hP (by omega))

theorem coeff_diam (hP : IsRealizing D P) : P.coeff (diam D) = 1 := by
  rcases hP.1 (diam D) with h | h
  · rw [← hP.2.2.1] at h
    exact absurd (leadingCoeff_eq_zero.1 h) (ne_zero hP)
  · exact h

theorem coeff_nonneg (hP : IsRealizing D P) (k : ℕ) : 0 ≤ P.coeff k := by
  rcases hP.1 k with h | h <;> simp [h]

theorem coeff_mul_self (hP : IsRealizing D P) (k : ℕ) : P.coeff k * P.coeff k = P.coeff k := by
  rcases hP.1 k with h | h <;> simp [h]

theorem coeff_reverse (hP : IsRealizing D P) (k : ℕ) :
    P.reverse.coeff k = if k ≤ diam D then P.coeff (diam D - k) else 0 := by
  rw [Polynomial.coeff_reverse, hP.2.2.1]
  split_ifs with h
  · rw [revAt_le h]
  · rw [← revAtFun_eq, revAtFun, ite_eq_right h]
    exact coeff_eq_zero_of_lt hP (by omega)

theorem coeff_reverse_of_le (hP : IsRealizing D P) {k : ℕ} (hk : k ≤ diam D) :
    P.reverse.coeff k = P.coeff (diam D - k) := by
  rw [coeff_reverse hP, ite_eq_left hk]

theorem coeff_reverse_nonneg (hP : IsRealizing D P) (k : ℕ) : 0 ≤ P.reverse.coeff k := by
  rw [coeff_reverse hP]
  split_ifs
  · exact coeff_nonneg hP _
  · exact le_rfl

theorem coeff_reverse_eq_zero_or_one (hP : IsRealizing D P) (k : ℕ) :
    P.reverse.coeff k = 0 ∨ P.reverse.coeff k = 1 := by
  rw [coeff_reverse hP]
  split_ifs
  · exact hP.1 _
  · exact Or.inl rfl

/-- The sites of a realizing polynomial are candidate sites: a site `0 < k < L` has the
distances `k` and `L - k` to the two endpoints. -/
theorem mem_candSet_of_coeff_ne_zero (hP : IsRealizing D P) {k : ℕ} (hk : P.coeff k ≠ 0) :
    k ∈ candSet D := by
  have hkL := le_diam_of_coeff_ne_zero hP hk
  have hk1 : P.coeff k = 1 := (hP.1 k).resolve_left hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact zero_mem_candSet D
  rcases eq_or_lt_of_le hkL with rfl | hkL'
  · exact diam_mem_candSet D
  refine mem_union_right _ (mem_filter.2 ⟨mem_range.2 hkL', hk0, ?_, ?_⟩)
  · apply mem_of_coeff_hPoly_ne_zero hk0
    rw [← hP.2.2.2]
    have := le_coeff_mul (coeff_nonneg hP) (coeff_reverse_nonneg hP) k (diam D)
    rw [hk1, coeff_reverse_of_le hP le_rfl, Nat.sub_self, hP.2.1, add_comm] at this
    omega
  · apply mem_of_coeff_hPoly_ne_zero (by omega)
    rw [← hP.2.2.2]
    have := le_coeff_mul (coeff_nonneg hP) (coeff_reverse_nonneg hP) (diam D) (diam D - k)
    rw [coeff_diam hP, coeff_reverse_of_le hP (Nat.sub_le _ _), Nat.sub_sub_self hkL, hk1]
      at this
    omega

/-- The sites of the reversal of a realizing polynomial are candidate sites (`L - C = C`). -/
theorem mem_candSet_of_coeff_reverse_ne_zero (hP : IsRealizing D P) {k : ℕ}
    (hk : P.reverse.coeff k ≠ 0) : k ∈ candSet D := by
  rw [coeff_reverse hP] at hk
  split_ifs at hk with h
  · have := diam_sub_mem_candSet (mem_candSet_of_coeff_ne_zero hP hk)
    rwa [Nat.sub_sub_self h] at this
  · exact absurd rfl hk

/-- The middle coefficient of `P P^#` is `P(1)`, the number of sites. -/
theorem coeff_mul_reverse_diam (hP : IsRealizing D P) :
    (P * P.reverse).coeff (diam D) = P.eval 1 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, eval_eq_sum_range,
    hP.2.2.1]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk : k ≤ diam D := Nat.lt_succ_iff.1 (mem_range.1 hk)
  rw [coeff_reverse_of_le hP (Nat.sub_le _ _), Nat.sub_sub_self hk, coeff_mul_self hP, one_pow,
    mul_one]

theorem eval_one_reverse (P : ℤ[X]) : P.reverse.eval 1 = P.eval 1 := by
  rw [eval_eq_sum_range' (n := P.natDegree + 1) (Nat.lt_succ_of_le (reverse_natDegree_le P)),
    eval_eq_sum_range, ← sum_range_reflect]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk := mem_range.1 hk
  rw [Polynomial.coeff_reverse, revAt_le (by omega), one_pow, one_pow]
  congr 2
  omega

/-- A realizing polynomial has `numPoints D` sites: `P(1) = n`. -/
theorem eval_one (hP : IsRealizing D P) : P.eval 1 = numPoints D := by
  have h1 : (numPoints D : ℤ) ≤ P.eval 1 := by
    rw [← coeff_mul_reverse_diam hP, hP.2.2.2]
    exact numPoints_le_coeff_hPoly D
  have h2 : P.eval 1 * P.eval 1 = numPoints D + 2 * D.length := by
    rw [← eval_one_hPoly, ← hP.2.2.2, eval_mul, eval_one_reverse]
  have h3 : 2 * D.length < numPoints D ^ 2 := Nat.lt_succ_sqrt' _
  have h3' : (2 * D.length : ℤ) < (numPoints D : ℤ) ^ 2 := by exact_mod_cast h3
  nlinarith

/-- The sites of `P` lie in `C`, and there are `n` of them. -/
theorem sum_candSet_coeff (hP : IsRealizing D P) :
    ∑ u ∈ candSet D, P.coeff u = numPoints D := by
  rw [← eval_one hP, eval_eq_sum_range, hP.2.2.1]
  simp only [one_pow, mul_one]
  refine sum_subset (fun u hu ↦ mem_range.2 (Nat.lt_succ_of_le (le_diam_of_mem_candSet hu)))
    fun u _ hu ↦ ?_
  by_contra h
  exact hu (mem_candSet_of_coeff_ne_zero hP h)

/-- The sites of `P^#` lie in `C`, and there are `n` of them. -/
theorem sum_candSet_coeff_reverse (hP : IsRealizing D P) :
    ∑ u ∈ candSet D, P.reverse.coeff u = numPoints D := by
  have : ∑ u ∈ candSet D, P.reverse.coeff u = ∑ u ∈ range (diam D + 1), P.reverse.coeff u := by
    refine sum_subset (fun u hu ↦ mem_range.2 (Nat.lt_succ_of_le (le_diam_of_mem_candSet hu)))
      fun u _ hu ↦ ?_
    by_contra h
    exact hu (mem_candSet_of_coeff_reverse_ne_zero hP h)
  rw [this, ← eval_one hP, eval_eq_sum_range, hP.2.2.1, ← sum_range_reflect]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk : k < diam D + 1 := mem_range.1 hk
  rw [coeff_reverse_of_le hP (by omega), one_pow, mul_one]
  congr 1
  omega

/-- `b_P + 𝒟h = 2 (𝒟P) P^#`. -/
theorem bPoly_add_dOp_hPoly (hP : IsRealizing D P) :
    bPoly P + dOp (hPoly D) = 2 * (dOp P * P.reverse) := by
  rw [← hP.2.2.2, dOp_mul, bPoly]
  ring

end IsRealizing

/-! ### The polynomial `b_P` -/

/-- The coefficients of `b_P`: the pair of exponents `(u, v)` of `P` and `P^#` has weight
`u - v`. -/
theorem coeff_bPoly {R : Type*} [CommRing R] (P : R[X]) (a : ℕ) :
    (bPoly P).coeff a =
      ∑ x ∈ antidiagonal a, ((x.1 : R) - x.2) * (P.coeff x.1 * P.reverse.coeff x.2) := by
  rw [bPoly, coeff_sub, coeff_mul, coeff_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [coeff_dOp, coeff_dOp]
  ring

/-- `IsCentered` is preserved and reflected by injective ring homomorphisms. -/
theorem isCentered_map_iff {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (D : List ℕ) (b : R[X]) :
    IsCentered D (b.map f) ↔ IsCentered D b := by
  simp only [IsCentered, coeff_map, ne_eq, map_eq_zero_iff f hf, hf.eq_iff]

namespace IsRealizing

variable {D : List ℕ} {P : ℤ[X]}

/-- The coefficient of `b_P` at `a` as a sum over pairs of exponents `u, v ≤ L` of `P`, with
`u + (L - v) = a` and weight `u - (L - v)`. -/
theorem coeff_bPoly_eq (hP : IsRealizing D P) (a : ℕ) :
    (bPoly P).coeff a = ∑ i ∈ range (diam D + 1), ∑ j ∈ range (diam D + 1),
      if i + (diam D - j) = a then ((i : ℤ) - ((diam D - j : ℕ) : ℤ)) * (P.coeff i * P.coeff j)
      else 0 := by
  rw [coeff_bPoly, sum_antidiagonal_eq_sum_sum (range (diam D + 1)) (range (diam D + 1))
    (fun i j ↦ ((i : ℤ) - j) * (P.coeff i * P.reverse.coeff j))]
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj : j < diam D + 1 := mem_range.1 hj
    rw [show diam D + 1 - 1 - j = diam D - j by omega,
      coeff_reverse_of_le hP (Nat.sub_le _ _), Nat.sub_sub_self (by omega)]
  · intro i j h
    have hi : P.coeff i ≠ 0 := fun h' ↦ h (by simp [h'])
    have hj : P.reverse.coeff j ≠ 0 := fun h' ↦ h (by simp [h'])
    exact ⟨mem_range.2 (Nat.lt_succ_of_le (le_diam_of_coeff_ne_zero hP hi)),
      mem_range.2 (Nat.lt_succ_of_le (le_diam_of_mem_candSet
        (mem_candSet_of_coeff_reverse_ne_zero hP hj)))⟩

theorem isCentered_bPoly_int (hP : IsRealizing D P) : IsCentered D (bPoly P) := by
  have hsymm : ∀ a ≤ 2 * diam D, (bPoly P).coeff a = (bPoly P).coeff (2 * diam D - a) := by
    intro a ha
    rw [coeff_bPoly_eq hP, coeff_bPoly_eq hP, sum_comm]
    refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
    have hi : i ≤ diam D := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have hj : j ≤ diam D := Nat.lt_succ_iff.1 (mem_range.1 hj)
    by_cases h : j + (diam D - i) = a
    · rw [ite_eq_left h, ite_eq_left (by omega)]
      push_cast [Nat.cast_sub hi, Nat.cast_sub hj]
      ring
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  have h0 : (bPoly P).coeff 0 = 0 := by simp [coeff_bPoly]
  refine ⟨fun a ha ↦ ?_, hsymm, h0, by rw [hsymm _ le_rfl, Nat.sub_self, h0]⟩
  rw [coeff_bPoly] at ha
  obtain ⟨x, hx, hne⟩ := exists_ne_zero_of_sum_ne_zero ha
  have h1 : P.coeff x.1 ≠ 0 := fun h' ↦ hne (by simp [h'])
  have h2 : P.reverse.coeff x.2 ≠ 0 := fun h' ↦ hne (by simp [h'])
  have := le_coeff_mul (coeff_nonneg hP) (coeff_reverse_nonneg hP) x.1 x.2
  rw [(hP.1 _).resolve_left h1, (coeff_reverse_eq_zero_or_one hP _).resolve_left h2,
    mem_antidiagonal.1 hx, hP.2.2.2] at this
  omega

/-- `b_P` is centered. -/
theorem isCentered_bPoly (hP : IsRealizing D P) :
    IsCentered D ((bPoly P).map (Int.castRingHom ℚ)) :=
  (isCentered_map_iff _ (RingHom.injective_int _) D _).2 (isCentered_bPoly_int hP)

end IsRealizing

end Turnpike.Setup
