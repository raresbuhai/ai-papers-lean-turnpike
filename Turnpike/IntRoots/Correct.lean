module

public import Turnpike.IntRoots.Defs
public import Turnpike.IntRoots.Digits
public import Turnpike.IntRoots.Primes

/-!
# Integer roots of a rational polynomial: correctness

Every root `r < Λ` of a nonzero polynomial with coefficient list `fs` is listed by
`Turnpike.IntRoots.Impl.intRoots fs Λ` (`Turnpike.IntRoots.Impl.mem_intRoots_of_root`), and
everything listed is such a root (`Turnpike.IntRoots.Impl.root_of_mem_intRoots`).

The integer polynomial `F = intPoly fs` has the coefficients `denProd fs * fs_i`, and
`divTest fs x Q` decides `Q ∣ F(x)` (`divTest_iff`). Let `e ≥ 1` be the order of vanishing of `F`
at `r` and `N ≠ 0` its first nonzero Taylor coefficient there. Then `|N| < 2^b` with
`b = bitBound fs Λ` (`natAbs_lead_lt`), so some prime `p ≤ 4 (b + 1)²` does not divide `N`
(`Turnpike.IntRoots.exists_prime_not_dvd`). For this prime each lifting step adds the next base-`p`
digit of `r` (`step_eq`, from `Turnpike.IntRoots.dvd_eval_digit_iff`), so after `size Λ` steps the
state is `r mod p^{size Λ + 1} = r` (`lift_eq`).
-/

public section

namespace Turnpike.IntRoots.Impl

open Polynomial Finset

/-! ### The integer polynomial -/

/-- The integer coefficients of `denProd fs * f`. -/
def intCoeff (fs : List ℚ) (i : ℕ) : ℤ := (denProd fs * fs.getD i 0).num

/-- The integer polynomial `denProd fs * f`. -/
noncomputable def intPoly (fs : List ℚ) : ℤ[X] :=
  ∑ i ∈ range fs.length, C (intCoeff fs i) * X ^ i

theorem getD_of_lt {fs : List ℚ} {i : ℕ} (h : i < fs.length) : fs.getD i 0 = fs[i] := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_of_ge {fs : List ℚ} {i : ℕ} (h : fs.length ≤ i) : fs.getD i 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, h]

theorem denProd_eq (fs : List ℚ) : denProd fs = (((fs.map Rat.den).prod : ℕ) : ℚ) := by
  rw [denProd, Nat.cast_list_prod, List.map_map]
  rfl

theorem denProd_pos (fs : List ℚ) : 0 < denProd fs := by
  rw [denProd_eq]
  exact_mod_cast List.prod_pos fun d hd ↦ by
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hd
    exact q.den_pos

theorem exists_intCast_eq (fs : List ℚ) (i : ℕ) : ∃ z : ℤ, denProd fs * fs.getD i 0 = z := by
  rcases lt_or_ge i fs.length with h | h
  · set q := fs.getD i 0 with hq
    have hmem : q ∈ fs := by rw [hq, getD_of_lt h]; exact List.getElem_mem h
    obtain ⟨k, hk⟩ : q.den ∣ (fs.map Rat.den).prod := List.dvd_prod (List.mem_map_of_mem hmem)
    refine ⟨k * q.num, ?_⟩
    rw [denProd_eq, hk]
    push_cast
    rw [mul_comm (q.den : ℚ), mul_assoc, Rat.den_mul_eq_num]
  · exact ⟨0, by rw [getD_of_ge h]; simp⟩

theorem intCoeff_cast (fs : List ℚ) (i : ℕ) :
    (intCoeff fs i : ℚ) = denProd fs * fs.getD i 0 := by
  obtain ⟨z, hz⟩ := exists_intCast_eq fs i
  rw [intCoeff, hz, Rat.num_intCast]

theorem eval_intPoly (fs : List ℚ) (x : ℤ) :
    (((intPoly fs).eval x : ℤ) : ℚ) = denProd fs * evalAt fs x := by
  simp only [intPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Int.cast_sum,
    Int.cast_mul, Int.cast_pow, intCoeff_cast, evalAt, mul_sum, mul_assoc]

theorem coeff_intPoly (fs : List ℚ) (n : ℕ) :
    (intPoly fs).coeff n = if n < fs.length then intCoeff fs n else 0 := by
  simp only [intPoly, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  simp only [mem_range]

theorem intPoly_ne_zero {fs : List ℚ} (hf : ∃ c ∈ fs, c ≠ 0) : intPoly fs ≠ 0 := by
  obtain ⟨c, hc, hc0⟩ := hf
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  intro h
  have h₁ := coeff_intPoly fs i
  rw [h, coeff_zero, ite_eq_left hi] at h₁
  have h₂ := intCoeff_cast fs i
  rw [← h₁, getD_of_lt hi, Int.cast_zero] at h₂
  exact hc0 ((mul_eq_zero.mp h₂.symm).resolve_left (denProd_pos fs).ne')

theorem natDegree_intPoly_lt {fs : List ℚ} (hF : intPoly fs ≠ 0) :
    (intPoly fs).natDegree < fs.length := by
  by_contra h
  have h₁ := coeff_intPoly fs (intPoly fs).natDegree
  rw [ite_eq_right h] at h₁
  exact hF (leadingCoeff_eq_zero.mp h₁)

theorem hornerEval_eq (fs : List ℚ) (x : ℚ) : hornerEval fs x = evalAt fs x := by
  induction fs with
  | nil => simp [hornerEval, evalAt]
  | cons c cs ih =>
    rw [hornerEval, List.foldr_cons, ← hornerEval, ih, evalAt, evalAt, List.length_cons,
      sum_range_succ', mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    exact congrArg (· + c) (sum_congr rfl fun i _ ↦ by ring)

/-! ### The divisibility test -/

theorem divTest_iff (fs : List ℚ) (x M e p : ℕ) (hQ : (M : ℤ) ^ e * p ≠ 0) :
    divTest fs (x : ℚ) ((M : ℚ) ^ e * p) = true ↔ (M : ℤ) ^ e * p ∣ (intPoly fs).eval (x : ℤ) := by
  have h₁ : denProd fs * evalAt fs x = (((intPoly fs).eval (x : ℤ) : ℤ) : ℚ) := by
    rw [eval_intPoly]; push_cast; rfl
  have h₂ : (M : ℚ) ^ e * p = (((M : ℤ) ^ e * p : ℤ) : ℚ) := by push_cast; rfl
  rw [divTest, decide_eq_true_iff, h₁, h₂, Rat.den_div_intCast_eq_one_iff _ _ hQ]

/-! ### Lifting one digit at a time -/

section Lift

variable {fs : List ℚ} {r p : ℕ}

/-- For a good prime, the digit search finds the next base-`p` digit of `r`. -/
theorem digit_eq (hp : p.Prime) (hN : ¬ (p : ℤ) ∣ lead (intPoly fs) r)
    (he : ord (intPoly fs) r ≠ 0) {M : ℕ} (hM : M ≠ 0) (hpM : p ∣ M) :
    digit fs (ord (intPoly fs) r) p M (r % M) = r / M % p := by
  have hQ : (M : ℤ) ^ ord (intPoly fs) r * p ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hM)) (by exact_mod_cast hp.ne_zero)
  have hP (t : ℕ) (ht : t < p) : divTest fs ((r % M : ℕ) + (t : ℚ) * M)
      ((M : ℚ) ^ ord (intPoly fs) r * p) = true ↔ t = r / M % p := by
    have hcast : ((r % M : ℕ) : ℚ) + (t : ℚ) * M = ((r % M + t * M : ℕ) : ℚ) := by push_cast; rfl
    rw [hcast, divTest_iff fs _ _ _ _ hQ]
    exact dvd_eval_digit_iff hp hN hM hpM he ht
  have hlt : r / M % p < p := Nat.mod_lt _ hp.pos
  rw [digit, Nat.findGreatest_eq_iff]
  refine ⟨by lia, fun _ ↦ (hP _ hlt).mpr rfl, fun k hk hkp hPk ↦ ?_⟩
  have hk' : k < p := by have := hp.two_le; lia
  exact absurd ((hP k hk').mp hPk) (by lia)

/-- For a good prime, one lifting step goes from `r mod M` to `r mod M p`. -/
theorem step_eq (hp : p.Prime) (hN : ¬ (p : ℤ) ∣ lead (intPoly fs) r)
    (he : ord (intPoly fs) r ≠ 0) {M : ℕ} (hM : M ≠ 0) (hpM : p ∣ M) :
    step fs (ord (intPoly fs) r) p (M, r % M) = (M * p, r % (M * p)) := by
  rw [step, digit_eq hp hN he hM hpM, Nat.mod_mul, mul_comm (r / M % p)]

/-- For a good prime, `i` steps from `r mod p` give `r mod p^{i+1}`. -/
theorem iterate_step_eq (hp : p.Prime) (hN : ¬ (p : ℤ) ∣ lead (intPoly fs) r)
    (he : ord (intPoly fs) r ≠ 0) (i : ℕ) :
    (step fs (ord (intPoly fs) r) p)^[i] (p, r % p) = (p ^ (i + 1), r % p ^ (i + 1)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih,
      step_eq hp hN he (pow_ne_zero _ hp.ne_zero) (dvd_pow_self p (by lia)), ← pow_succ]

/-- For a good prime `p = m + 2` and `r < Λ`, the lift of `r mod p` is `r`. -/
theorem lift_eq {Λ m : ℕ} (hp : (m + 2).Prime) (hN : ¬ ((m + 2 : ℕ) : ℤ) ∣ lead (intPoly fs) r)
    (he : ord (intPoly fs) r ≠ 0) (hr : r < Λ) :
    lift fs Λ (ord (intPoly fs) r) m (r % (m + 2)) = r := by
  rw [lift, Nat.mod_mod, iterate_step_eq hp hN he]
  refine Nat.mod_eq_of_lt (hr.trans ((Nat.lt_size_self Λ).trans_le ?_))
  calc 2 ^ Nat.size Λ ≤ (m + 2) ^ Nat.size Λ := Nat.pow_le_pow_left (by lia) _
    _ ≤ (m + 2) ^ (Nat.size Λ + 1) := Nat.pow_le_pow_right (by lia) (by lia)

end Lift

/-! ### The size of the first nonzero Taylor coefficient -/

theorem coeffBound_eq (fs : List ℚ) :
    coeffBound fs = ∑ i ∈ range fs.length, (intCoeff fs i).natAbs := by
  have h : denProd fs * ∑ i ∈ range fs.length, |fs.getD i 0| =
      ((∑ i ∈ range fs.length, (intCoeff fs i).natAbs : ℕ) : ℚ) := by
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_natAbs, Int.cast_abs, intCoeff_cast, abs_mul, abs_of_pos (denProd_pos fs)]
  rw [coeffBound, h, Rat.num_natCast, Int.natAbs_natCast]

theorem natAbs_lead_lt {fs : List ℚ} {r Λ : ℕ} (hr : r < Λ) :
    (lead (intPoly fs) r).natAbs < 2 ^ bitBound fs Λ := by
  have h := natAbs_taylor_coeff_le fs.length (intCoeff fs) hr (ord (intPoly fs) r)
  rw [← coeffBound_eq, ← intPoly, ← lead_eq] at h
  have h₁ : 2 * Λ ≤ 2 ^ (Nat.size Λ + 1) := by
    rw [pow_succ]; have := Nat.lt_size_self Λ; lia
  have h₂ : (2 * Λ) ^ fs.length ≤ 2 ^ ((Nat.size Λ + 1) * fs.length) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left h₁ _
  have h₃ : 0 < (2 * Λ) ^ fs.length := pow_pos (by lia) _
  calc (lead (intPoly fs) r).natAbs ≤ coeffBound fs * (2 * Λ) ^ fs.length := h
    _ < 2 ^ Nat.size (coeffBound fs) * (2 * Λ) ^ fs.length :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) h₃
    _ ≤ 2 ^ Nat.size (coeffBound fs) * 2 ^ ((Nat.size Λ + 1) * fs.length) :=
        Nat.mul_le_mul_left _ h₂
    _ = 2 ^ bitBound fs Λ := by rw [bitBound, pow_add]

/-! ### Completeness and soundness -/

/-- Every root `r < Λ` of a nonzero polynomial is among the candidates. -/
theorem mem_candidates {fs : List ℚ} {Λ r : ℕ} (hf : ∃ c ∈ fs, c ≠ 0) (hr : r < Λ)
    (hroot : evalAt fs r = 0) : r ∈ candidates fs Λ := by
  have hF := intPoly_ne_zero hf
  have hFr : (intPoly fs).eval (r : ℤ) = 0 := by
    have := eval_intPoly fs r
    rw [show ((r : ℤ) : ℚ) = (r : ℚ) by push_cast; rfl, hroot, mul_zero] at this
    exact_mod_cast this
  obtain ⟨p, hp, hpb, hN⟩ := IntRoots.exists_prime_not_dvd (lead_ne_zero (r := r) hF)
    (natAbs_lead_lt (fs := fs) hr)
  have he : ord (intPoly fs) r ≠ 0 := by have := one_le_ord hF hFr; lia
  have he' : ord (intPoly fs) r < fs.length :=
    ord_le_natDegree.trans_lt (natDegree_intPoly_lt hF)
  have hp2 := hp.two_le
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 2 := ⟨p - 2, by lia⟩
  simp only [candidates, List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨ord (intPoly fs) r, he', m, ?_, r % (m + 2), ?_, lift_eq hp hN he hr⟩
  · rw [searchBound]; lia
  · have := Nat.mod_lt r (show 0 < m + 2 by lia)
    rw [searchBound]; lia

/-- Every root `r < Λ` of a nonzero polynomial is listed. -/
theorem mem_intRoots_of_root {fs : List ℚ} {Λ r : ℕ} (hf : ∃ c ∈ fs, c ≠ 0) (hr : r < Λ)
    (hroot : hornerEval fs r = 0) : r ∈ intRoots fs Λ := by
  rw [hornerEval_eq] at hroot
  rw [intRoots, List.mem_filter, isRootBelow]
  exact ⟨mem_candidates hf hr hroot, by simp [hr, hroot]⟩

/-- Everything listed is a root in `[0, Λ)`. -/
theorem root_of_mem_intRoots {fs : List ℚ} {Λ r : ℕ} (h : r ∈ intRoots fs Λ) :
    r < Λ ∧ hornerEval fs r = 0 := by
  rw [intRoots, List.mem_filter, isRootBelow] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.2.1, by rw [hornerEval_eq]; exact h.2.2⟩

end Turnpike.IntRoots.Impl
