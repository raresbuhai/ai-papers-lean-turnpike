module

public import Turnpike.LLL.PolyBasic
public import Turnpike.LLL.Values
import Mathlib.Data.List.GetD

/-!
# Polynomial time of one pass

The size-reduction coefficients of a column are computed by a fold of `i` rounding steps. On every
input (not only for positive definite Gram matrices) the coefficients stay polynomially bounded:
with `N` a bound on the entries of the table `Λ` of minors and `S` the sum of the absolute values
of the coefficients found so far, a step adds a coefficient of absolute value at most
`N + N S + 1`, so `S + 1` grows at most by the factor `N + 2` per step (`absSum_coeffStep_le`). With
`N = 2 ^ L`, `L` the encoded length of `Λ`, every coefficient after `i` steps has at most
`(L + 2) i + 1` binary digits (`coeffs_polytime`). The rest of a pass is straight-line
(`reduced_polytime`, `afterReduce_polytime`, `step_polytime`).
-/

@[expose] public section

open Background

namespace Turnpike.LLL.Impl

open Finset Cslib Cslib.Circuits Turing.MultiTapeTM

variable {α : Type} {input : α ↪ List Bool}

/-! ### The rounding fold -/

/-- The sum of the absolute values of the first `i` entries. -/
def absSum (i : ℕ) (cs : List ℤ) : ℤ := ∑ t ∈ range i, |cs.getD t 0|

theorem abs_rnd_le (r q : ℤ) : |rnd r q| ≤ |r| + 1 := by
  have hx : |(r : ℚ) / q| ≤ |(r : ℚ)| := by
    rcases eq_or_ne q 0 with h | h
    · simp [h]
    · rw [abs_div]
      exact div_le_self (abs_nonneg _) (by exact_mod_cast Int.one_le_abs h)
  have h1 := Int.floor_le ((r : ℚ) / q + 1 / 2)
  have h2 := Int.lt_floor_add_one ((r : ℚ) / q + 1 / 2)
  have h3 := le_abs_self ((r : ℚ) / q)
  have h4 := neg_abs_le ((r : ℚ) / q)
  have h5 : ((rnd r q : ℤ) : ℚ) < |(r : ℚ)| + 1 := by unfold rnd; linarith
  have h6 : -|(r : ℚ)| - 1 < ((rnd r q : ℤ) : ℚ) := by unfold rnd; linarith
  have h5' : rnd r q < |r| + 1 := by exact_mod_cast h5
  have h6' : -|r| - 1 < rnd r q := by exact_mod_cast h6
  rw [abs_le]
  constructor <;> omega

theorem abs_coeffAt_le (Δ : List ℤ) (Λ : ZMat) (i : ℕ) (cs : List ℤ) (j : ℕ) {N : ℤ}
    (hN : ∀ t u, |ent Λ t u| ≤ N) : |coeffAt Δ Λ i cs j| ≤ N + N * absSum i cs + 1 := by
  unfold coeffAt
  refine (abs_rnd_le _ _).trans ?_
  have hsum : |((List.range i).map fun t ↦ cs.getD t 0 * ent Λ t j).sum| ≤ N * absSum i cs := by
    rw [sum_map_range, absSum, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ ↦ ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hN t j) (abs_nonneg _)
  have := abs_sub (ent Λ i j) ((List.range i).map fun t ↦ cs.getD t 0 * ent Λ t j).sum
  linarith [hN i j]

theorem absSum_setAt_le (i : ℕ) (cs : List ℤ) {j : ℕ} (hj : j < i) (c : ℤ) :
    absSum i (setAt i cs j c) ≤ absSum i cs + |c| := by
  unfold absSum
  have : ∀ t ∈ range i, |(setAt i cs j c).getD t 0| ≤ |cs.getD t 0| + if t = j then |c| else 0 := by
    intro t ht
    rw [getD_setAt]
    simp only [mem_range.1 ht, ↓reduceIte]
    split_ifs with h
    · linarith [abs_nonneg (cs.getD t 0)]
    · simp
  refine (sum_le_sum this).trans ?_
  rw [sum_add_distrib, sum_ite_eq' (range i) j]
  simp [mem_range.2 hj]

theorem absSum_coeffStep_le (p : List ℤ × ZMat × ℕ) (cs : List ℤ) {m : ℕ} (hm : m < p.2.2)
    {N : ℤ} (hN : ∀ t u, |ent p.2.1 t u| ≤ N) :
    absSum p.2.2 (coeffStep p cs m) + 1 ≤ (absSum p.2.2 cs + 1) * (N + 2) := by
  unfold coeffStep
  have h1 := absSum_setAt_le p.2.2 cs (j := p.2.2 - 1 - m) (by omega)
    (coeffAt p.1 p.2.1 p.2.2 cs (p.2.2 - 1 - m))
  have h2 := abs_coeffAt_le p.1 p.2.1 p.2.2 cs (p.2.2 - 1 - m) hN
  have h3 : 0 ≤ absSum p.2.2 cs := sum_nonneg fun _ _ ↦ abs_nonneg _
  nlinarith

theorem abs_le_absSum {i : ℕ} {cs : List ℤ} (hlen : cs.length = i) {z : ℤ} (hz : z ∈ cs) :
    |z| ≤ absSum i cs := by
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hz
  have : |cs.getD t 0| ≤ absSum i cs :=
    single_le_sum (f := fun t ↦ |cs.getD t 0|) (fun _ _ ↦ abs_nonneg _) (mem_range.2 (hlen ▸ ht))
  rwa [List.getD_eq_getElem _ _ ht] at this

theorem length_coeffStep (p : List ℤ × ZMat × ℕ) (cs : List ℤ) (m : ℕ) :
    (coeffStep p cs m).length = p.2.2 :=
  length_setAt _ _ _ _

theorem abs_ent_le_pow (Λ : ZMat) (t u : ℕ) : |ent Λ t u| ≤ 2 ^ (encZMat Λ).length := by
  refine rowEntry_rel_of_mem (P := fun z : ℤ ↦ |z| ≤ 2 ^ (encZMat Λ).length) (by positivity) ?_ t u
  intro row hrow z hz
  have h1 := length_le_encList_of_mem encIntBin hz
  have h2 := length_le_encList_of_mem (encList encIntBin) hrow
  rw [length_encIntBin] at h1
  have h3 : z.natAbs < 2 ^ (z.natAbs.size + 1) :=
    (Nat.lt_size_self _).trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have h4 : z.natAbs ≤ 2 ^ (encZMat Λ).length :=
    h3.le.trans (Nat.pow_le_pow_right (by norm_num) (h1.trans h2))
  have h5 : ((z.natAbs : ℕ) : ℤ) ≤ 2 ^ (encZMat Λ).length := by exact_mod_cast h4
  rwa [Int.natCast_natAbs] at h5

/-- The encoded length of a list of `i` integers of absolute value at most `2 ^ E`. -/
theorem length_encList_le_of_abs {cs : List ℤ} {i E : ℕ} (hlen : cs.length ≤ i)
    (h : ∀ z ∈ cs, |z| ≤ 2 ^ E) : (encList encIntBin cs).length ≤ i * (2 * (E + 2) + 1) := by
  refine (length_encList_le encIntBin cs (b := E + 2) fun z hz ↦ ?_).trans
    (Nat.mul_le_mul_right _ hlen)
  rw [length_encIntBin]
  have h1 : (z.natAbs : ℤ) ≤ 2 ^ E := by rw [Int.natCast_natAbs]; exact h z hz
  have h2 : z.natAbs ≤ 2 ^ E := by exact_mod_cast h1
  have h3 : z.natAbs.size ≤ E + 1 :=
    Nat.size_le.2 (lt_of_le_of_lt h2 (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  omega

/-- **The rounding fold runs in polynomial time on every input.** -/
theorem coeffs_polytime : ComputableInPolyTime (fun p : List ℤ × ZMat × ℕ ↦ coeffs p.1 p.2.1 p.2.2)
    (encPair (encList encIntBin) (encPair encZMat encUnary)) (encList encIntBin) := by
  set enc := encPair (encList encIntBin) (encPair encZMat encUnary)
  have hlen : ∀ p : List ℤ × ZMat × ℕ, p.2.2 ≤ (enc p).length ∧
      (encZMat p.2.1).length ≤ (enc p).length := by
    intro p
    simp only [enc, length_encPair]
    have : (encUnary p.2.2).length = p.2.2 := by simp [encUnary_apply]
    omega
  have h := ComputableInPolyTime.foldlWith_spec (encA := encUnary) (encL := encList encUnary)
    (encB := encList encIntBin) (encP := enc) (encIn := enc)
    (par := fun p : List ℤ × ZMat × ℕ ↦ p) (list := fun p ↦ List.range p.2.2)
    (init := fun p ↦ List.replicate p.2.2 0) (step := coeffStep)
    ComputableInPolyTime.id' (by fun_prop) (by fun_prop) coeffStep_polytime
    (fun p consumed cs ↦ cs.length = p.2.2 ∧
      absSum p.2.2 cs + 1 ≤ (2 ^ (encZMat p.2.1).length + 2) ^ consumed.length)
    (fun p ↦ ⟨by simp, by simp [absSum]⟩)
    (fun p consumed cs m hpre hinv ↦ ?_)
    (size := fun p ↦ p.2.2 * (2 * (((encZMat p.2.1).length + 2) * p.2.2 + 2) + 1)) ?_ ?_
  · exact h.1
  · have hm : m < p.2.2 := by
      have := hpre.subset (List.mem_append_right _ (List.mem_singleton_self m))
      simpa using this
    refine ⟨length_coeffStep _ _ _, ?_⟩
    have := absSum_coeffStep_le p cs hm (N := 2 ^ (encZMat p.2.1).length)
      (abs_ent_le_pow p.2.1)
    rw [List.length_append, List.length_singleton, pow_succ]
    calc absSum p.2.2 (coeffStep p cs m) + 1
        ≤ (absSum p.2.2 cs + 1) * (2 ^ (encZMat p.2.1).length + 2) := this
      _ ≤ _ := mul_le_mul_of_nonneg_right hinv.2 (by positivity)
  · refine (PolyBounded.of_forall_le 3 3 fun p ↦ ?_)
    obtain ⟨h1, h2⟩ := hlen p
    set n := (enc p).length
    calc p.2.2 * (2 * (((encZMat p.2.1).length + 2) * p.2.2 + 2) + 1)
        ≤ n * (2 * ((n + 2) * n + 2) + 1) := by gcongr
      _ ≤ 3 * (n + 1) ^ 3 := by
          have : 3 * (n + 1) ^ 3 =
              n * (2 * ((n + 2) * n + 2) + 1) + (n ^ 3 + 5 * n ^ 2 + 4 * n + 3) := by ring
          rw [this]
          exact Nat.le_add_right _ _
  · intro p consumed cs hpre hinv
    have hk : consumed.length ≤ p.2.2 := by simpa using hpre.length_le
    refine length_encList_le_of_abs (E := ((encZMat p.2.1).length + 2) * p.2.2)
      hinv.1.le fun z hz ↦ ?_
    have h1 := abs_le_absSum hinv.1 hz
    have h2 : (2 : ℤ) ^ (encZMat p.2.1).length + 2 ≤ 2 ^ ((encZMat p.2.1).length + 2) := by
      rw [pow_add]
      have : (1 : ℤ) ≤ 2 ^ (encZMat p.2.1).length := one_le_pow₀ (by norm_num)
      nlinarith
    calc |z| ≤ absSum p.2.2 cs := h1
      _ ≤ (2 ^ (encZMat p.2.1).length + 2) ^ consumed.length := by linarith [hinv.2]
      _ ≤ (2 ^ ((encZMat p.2.1).length + 2)) ^ consumed.length :=
          pow_le_pow_left₀ (by positivity) h2 _
      _ ≤ (2 ^ ((encZMat p.2.1).length + 2)) ^ p.2.2 :=
          pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hk
      _ = 2 ^ (((encZMat p.2.1).length + 2) * p.2.2) := by rw [← pow_mul]

@[fun_prop] theorem coeffs' {Δ : α → List ℤ} {Λ : α → ZMat} {i : α → ℕ}
    (hΔ : ComputableInPolyTime Δ input (encList encIntBin))
    (hΛ : ComputableInPolyTime Λ input encZMat) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a ↦ coeffs (Δ a) (Λ a) (i a)) input (encList encIntBin) :=
  coeffs_polytime.comp (g := fun a ↦ (Δ a, Λ a, i a)) (hΔ.prod (hΛ.prod hi))

/-! ### One pass -/

theorem coeffTable_polytime : ComputableInPolyTime
    (fun p : ℕ × List ℤ × ZMat ↦ coeffTable p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair (encList encIntBin) encZMat)) encZMat := by
  unfold coeffTable
  fun_prop

@[fun_prop] theorem coeffTable' {d : α → ℕ} {Δ : α → List ℤ} {Λ : α → ZMat}
    (hd : ComputableInPolyTime d input encUnary)
    (hΔ : ComputableInPolyTime Δ input (encList encIntBin))
    (hΛ : ComputableInPolyTime Λ input encZMat) :
    ComputableInPolyTime (fun a ↦ coeffTable (d a) (Δ a) (Λ a)) input encZMat :=
  coeffTable_polytime.comp (g := fun a ↦ (d a, Δ a, Λ a)) (hd.prod (hΔ.prod hΛ))

theorem reduced_polytime : ComputableInPolyTime (fun p : ℕ × ZMat × ZMat ↦ reduced p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair encZMat encZMat)) encZMat := by
  unfold reduced
  fun_prop

@[fun_prop] theorem reduced' {d : α → ℕ} {H B : α → ZMat}
    (hd : ComputableInPolyTime d input encUnary)
    (hH : ComputableInPolyTime H input encZMat) (hB : ComputableInPolyTime B input encZMat) :
    ComputableInPolyTime (fun a ↦ reduced (d a) (H a) (B a)) input encZMat :=
  reduced_polytime.comp (g := fun a ↦ (d a, H a, B a)) (hd.prod (hH.prod hB))

theorem afterReduce_polytime : ComputableInPolyTime
    (fun p : ℕ × ZMat × ℤ × ZMat × ZMat ↦ afterReduce p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (encPair encUnary (encPair encZMat (encPair encIntBin (encPair encZMat encZMat))))
    (encPair encZMat encBool) := by
  unfold afterReduce
  refine ComputableInPolyTime.ite' (encC := encBool) (by fun_prop) ?_ (by fun_prop)
  refine ComputableInPolyTime.optionElimWithInput (encB := encUnary) (by fun_prop) (by fun_prop) ?_
  fun_prop

@[fun_prop] theorem afterReduce' {d : α → ℕ} {H : α → ZMat} {M : α → ℤ} {B B1 : α → ZMat}
    (hd : ComputableInPolyTime d input encUnary) (hH : ComputableInPolyTime H input encZMat)
    (hM : ComputableInPolyTime M input encIntBin) (hB : ComputableInPolyTime B input encZMat)
    (hB1 : ComputableInPolyTime B1 input encZMat) :
    ComputableInPolyTime (fun a ↦ afterReduce (d a) (H a) (M a) (B a) (B1 a)) input
      (encPair encZMat encBool) :=
  afterReduce_polytime.comp (g := fun a ↦ (d a, H a, M a, B a, B1 a))
    (hd.prod (hH.prod (hM.prod (hB.prod hB1))))

/-- **One pass is polynomial time**, jointly in the parameters and the state. -/
theorem step_polytime : ComputableInPolyTime
    (fun p : (ℕ × ZMat × ℤ) × (ZMat × Bool) ↦ step p.1 p.2)
    (encPair (encPair encUnary (encPair encZMat encIntBin)) (encPair encZMat encBool))
    (encPair encZMat encBool) := by
  unfold step
  refine ComputableInPolyTime.ite' (encC := encBool) (by fun_prop) (by fun_prop) ?_
  fun_prop

end Turnpike.LLL.Impl
