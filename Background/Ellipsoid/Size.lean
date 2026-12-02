module

public import Background.Ellipsoid.Correct
public import Background.Ellipsoid.Cert

/-!
# The stored state stays small, on every input

For any oracle (valid or not), the matrix of the state stays symmetric and positive semidefinite
with `uᵀ A u ≤ ν_t |u|²`, `ν_t = 2^t (4^a + 2)`, and the center stays in the box of half-width
`ω_t = t ν_t` (`sizeInv_step`): the cut matrix satisfies `0 ⪯ κ (A - β w wᵀ / γ) ⪯ κ A`
(Cauchy–Schwarz), the inflation and rounding add at most a factor `3/2` and `3 d 2^{-p} ≤ 1`, and
the center moves by `|w_i| / ((d + 2) r) ≤ √ν_t` since `w_i² ≤ A_ii γ` and `γ ≤ 4 r²`. The
entries of a positive semidefinite matrix are bounded by its form (`abs_le_of_qf_le`), so every
stored integer has at most `2 T + 2 a + p + 3` bits, and the encoded state has polynomial length
(`length_encState_le`).
-/

@[expose] public section

namespace Background.Ellipsoid.Impl

open Matrix Turing.MultiTapeTM

variable {d : ℕ}

/-! ### Entries of positive semidefinite matrices -/

theorem qf_single (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    qf A (Pi.single i 1) = A i i := by
  rw [qf, mulVec_single_one, single_one_dotProduct]
  rfl

theorem single_dotProduct_mulVec_single (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    Pi.single i 1 ⬝ᵥ (A *ᵥ Pi.single j 1) = A i j := by
  rw [mulVec_single_one, single_one_dotProduct]
  rfl

/-- The entries of a positive semidefinite symmetric matrix are bounded by its form. -/
theorem abs_le_of_qf_le {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (hpsd : ∀ u, 0 ≤ qf A u)
    {ν : ℝ} (hup : ∀ u, qf A u ≤ ν * (u ⬝ᵥ u)) (i j : Fin d) : |A i j| ≤ ν := by
  have h1 := hpsd (Pi.single i 1 + (1 : ℝ) • Pi.single j 1)
  have h2 := hpsd (Pi.single i 1 + (-1 : ℝ) • Pi.single j 1)
  rw [qf_add_smul hA, qf_single, qf_single, single_dotProduct_mulVec_single] at h1 h2
  have hi := hup (Pi.single i 1)
  have hj := hup (Pi.single j 1)
  rw [qf_single, single_one_dotProduct] at hi hj
  simp only [Pi.single_eq_same] at hi hj
  rw [abs_le]
  constructor <;> nlinarith

/-! ### One round -/

/-- The growth bound of the matrix. -/
noncomputable def nu (a t : ℕ) : ℝ := 2 ^ t * (4 ^ a + 2)

/-- The growth bound of the center. -/
noncomputable def omega (a t : ℕ) : ℝ := t * nu a t

theorem two_le_nu (a t : ℕ) : 2 ≤ nu a t := by
  rw [nu]
  have h1 : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
  have h2 : (0 : ℝ) ≤ 4 ^ a := by positivity
  nlinarith

theorem nu_succ (a t : ℕ) : nu a (t + 1) = 2 * nu a t := by
  rw [nu, nu, pow_succ]; ring

theorem omega_succ (a t : ℕ) : omega a t + nu a t ≤ omega a (t + 1) := by
  rw [omega, omega, nu_succ]
  have := two_le_nu a t
  push_cast
  nlinarith

theorem infl_mul_cutK_le : (infl d : ℝ) * cutK d ≤ 3 / 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [cutK]; norm_num
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hκ : (cutK d : ℝ) ≤ 4 / 3 := by
    rw [cutK]; push_cast
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hκ0 : (0 : ℝ) ≤ cutK d := by rw [cutK]; push_cast; positivity
  have hinfl : (infl d : ℝ) ≤ 9 / 8 := by
    rw [infl_eq]
    have h1 := eps_le (d := d)
    have h2 := eps_pos (d := d)
    calc (1 + (eps d : ℝ)) ^ 3 ≤ (1 + 1 / 32) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      _ ≤ 9 / 8 := by norm_num
  have hinfl0 : (0 : ℝ) ≤ infl d := by rw [infl_eq]; have := eps_pos (d := d); positivity
  nlinarith

/-- The invariant of the sizes after `t` rounds. -/
def SizeInv (d p a t : ℕ) (s : State) : Prop :=
  s.1.length = d ∧ s.2.1.length = d ∧ (∀ row ∈ s.2.1, row.length = d) ∧
    (AR d p s.2.1).IsSymm ∧ (∀ u, 0 ≤ qf (AR d p s.2.1) u) ∧
    (∀ u, qf (AR d p s.2.1) u ≤ nu a t * (u ⬝ᵥ u)) ∧ ∀ i, |cR d p s.1 i| ≤ omega a t

theorem dotProduct_self_nonneg' (u : Fin d → ℝ) : 0 ≤ u ⬝ᵥ u := by
  rw [dotProduct_self_eq_norm_sq]; positivity

/-- The sizes after a cut. -/
theorem update_size {p k a t : ℕ} (hp : 3 * d + 10 ≤ p) {z : List ℤ} {M : List (List ℤ)}
    {g : List ℚ} (hsym : (AR d p M).IsSymm) (hpsd : ∀ u, 0 ≤ qf (AR d p M) u)
    (hup : ∀ u, qf (AR d p M) u ≤ nu a t * (u ⬝ᵥ u)) (hc : ∀ i, |cR d p z i| ≤ omega a t)
    (hγ : 0 < dotQ d g (mulVecG d p M g)) :
    (∀ u, 0 ≤ qf (AR d p (update d p k z M g).2.1) u) ∧
      (∀ u, qf (AR d p (update d p k z M g).2.1) u ≤ nu a (t + 1) * (u ⬝ᵥ u)) ∧
      ∀ i, |cR d p (update d p k z M g).1 i| ≤ omega a (t + 1) := by
  have hν := two_le_nu a t
  set A := AR d p M with hAdef
  set G := gR d g with hGdef
  set wQ := mulVecG d p M g with hwQ
  set γQ := dotQ d g wQ with hγQ
  have hγR : ((γQ : ℚ) : ℝ) = qf A G := dotQ_mulVecG M g
  set γ := qf A G with hγdef
  have hγpos : 0 < γ := by rw [← hγR]; exact_mod_cast hγ
  set w := A *ᵥ G with hwdef
  have hw : ∀ i : Fin d, ((wQ.getD i 0 : ℚ) : ℝ) = w i := getD_mulVecG M g
  obtain ⟨hr0, -, hr2⟩ := sqrtApprox_spec k hγ
  set rQ := sqrtApprox k γQ with hrQ
  set r : ℝ := (rQ : ℝ) with hrdef
  have hr0' : 0 < r := by rw [hrdef]; exact_mod_cast hr0
  have hr2' : γ ≤ r ^ 2 * (1 + 1 / 2 ^ k) ^ 2 := by
    have := (Rat.cast_le (K := ℝ)).mpr hr2
    push_cast at this
    rw [← hγR, hrdef]
    exact this
  have hγ4 : γ ≤ 4 * r ^ 2 := by
    have : (1 : ℝ) + 1 / 2 ^ k ≤ 2 := by
      have : (1 : ℝ) / 2 ^ k ≤ 1 := by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
      linarith
    have h2 : ((1 : ℝ) + 1 / 2 ^ k) ^ 2 ≤ 4 := by nlinarith [show (0 : ℝ) < 1 / 2 ^ k by positivity]
    nlinarith [sq_nonneg r]
  have hupd : update d p k z M g = (newCenter d p z wQ rQ, newMat d p M wQ γQ, none) := by
    simp only [update, ← hwQ, ← hγQ, ← hrQ, not_le.mpr hγ, ite_false]
  rw [hupd]
  dsimp only
  set q : ℝ := 1 / 2 ^ p with hqdef
  have hq0 : 0 < q := by positivity
  have hdq : 3 * d * q ≤ 1 := by
    rw [hqdef, mul_one_div, div_le_one (by positivity)]
    calc (3 : ℝ) * d ≤ 2 ^ (3 * d + 10) := by
          have := two_pow_ge (3 * d + 10); push_cast at this; linarith
      _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hp
  -- the exact cut matrix
  set A' := cutR A G with hA'def
  have hq' : ∀ u, qf A' u = (cutK d : ℝ) * (qf A u - cutB d / γ * (u ⬝ᵥ w) ^ 2) := by
    intro u; rw [hA'def, cutR, qf_smul, qf_cutM]
  have hCS : ∀ u, (u ⬝ᵥ w) ^ 2 ≤ qf A u * γ := fun u ↦ sq_le_qf_mul_qf hsym hpsd u G
  have hκ0 : (0 : ℝ) ≤ cutK d := by rw [cutK]; push_cast; positivity
  have hβ0 : (0 : ℝ) ≤ cutB d := by rw [cutB]; push_cast; positivity
  have hβ1 : (cutB d : ℝ) ≤ 1 := by
    rw [cutB]; push_cast; rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ d := by positivity
    linarith
  have hA'0 : ∀ u, 0 ≤ qf A' u := by
    intro u
    rw [hq']
    have h1 : cutB d / γ * (u ⬝ᵥ w) ^ 2 ≤ cutB d * qf A u := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hγpos, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hCS u) hβ0
    have h2 := hpsd u
    have : 0 ≤ qf A u - cutB d / γ * (u ⬝ᵥ w) ^ 2 := by nlinarith
    exact mul_nonneg hκ0 this
  have hA'1 : ∀ u, qf A' u ≤ cutK d * (nu a t * (u ⬝ᵥ u)) := by
    intro u
    rw [hq']
    refine mul_le_mul_of_nonneg_left ?_ hκ0
    have : 0 ≤ cutB d / γ * (u ⬝ᵥ w) ^ 2 := by positivity
    linarith [hup u]
  -- the rounded matrix
  set Y := AR d p (newMat d p M wQ γQ) with hYdef
  set σ : ℝ := 2 * d / 2 ^ p with hσdef
  set E := Y - (infl d : ℝ) • A' - σ • (1 : Matrix (Fin d) (Fin d) ℝ) with hEdef
  have hE : ∀ i j, |E i j| ≤ q := by
    intro i j
    have hZ : ((infl d * cutK d * ((entry M i j : ℚ) / 2 ^ p - cutB d * (wQ.getD i 0 *
        wQ.getD j 0) / γQ) : ℚ) : ℝ) = (infl d : ℝ) * A' i j := by
      rw [hA'def, cutR, cutM]
      simp only [Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply, smul_eq_mul]
      push_cast
      rw [hw i, hw j, hγR]
      simp only [hAdef, AR_apply]
      ring
    have : E i j = ((⌊infl d * cutK d * ((entry M i j : ℚ) / 2 ^ p - cutB d * (wQ.getD i 0 *
        wQ.getD j 0) / γQ) * 2 ^ p⌋ : ℤ) : ℝ) / 2 ^ p - ((infl d * cutK d * ((entry M i j : ℚ) /
        2 ^ p - cutB d * (wQ.getD i 0 * wQ.getD j 0) / γQ) : ℚ) : ℝ) := by
      rw [hZ, hEdef]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hYdef,
        AR_newMat, hσdef]
      split_ifs <;> ring
    rw [this]
    exact abs_floor_div_pow_sub_le _ p
  have hYq : ∀ u, qf Y u = (infl d : ℝ) * qf A' u + qf E u + σ * (u ⬝ᵥ u) := by
    intro u
    have : Y = (infl d : ℝ) • A' + E + σ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [hEdef]; abel
    rw [this, qf_add, qf_add, qf_smul, qf_smul, qf_one]
  have hEq : ∀ u, |qf E u| ≤ d * q * (u ⬝ᵥ u) := abs_qf_le_of_abs_le hE
  have hσ : σ = 2 * (d * q) := by rw [hσdef, hqdef]; ring
  have hinfl0 : (0 : ℝ) ≤ infl d := by rw [infl_eq]; have := eps_pos (d := d); positivity
  refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun i ↦ ?_⟩
  · rw [hYq, hσ]
    have h1 := (abs_le.mp (hEq u)).1
    have h2 := mul_nonneg hinfl0 (hA'0 u)
    have h3 := dotProduct_self_nonneg' u
    have h4 : 0 ≤ d * q * (u ⬝ᵥ u) := by positivity
    nlinarith
  · rw [hYq, hσ, nu_succ]
    have h1 := (abs_le.mp (hEq u)).2
    have h2 := mul_le_mul_of_nonneg_left (hA'1 u) hinfl0
    have h3 := dotProduct_self_nonneg' u
    have h4 := infl_mul_cutK_le (d := d)
    have h5 : (infl d : ℝ) * (cutK d * (nu a t * (u ⬝ᵥ u))) ≤ 3 / 2 * (nu a t * (u ⬝ᵥ u)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h4 (mul_nonneg (by linarith) h3)
    have h6 : d * q * (u ⬝ᵥ u) ≤ 1 / 3 * (u ⬝ᵥ u) := by
      have := mul_le_mul_of_nonneg_right hdq h3
      linarith
    nlinarith
  · -- the moved center
    have hcoord : cR d p (newCenter d p z wQ rQ) i = ((⌊(((z.getD i 0 : ℚ) / 2 ^ p -
        shift d * wQ.getD i 0 / rQ : ℚ)) * 2 ^ p⌋ : ℤ) : ℝ) / 2 ^ p := cR_newCenter z wQ rQ i
    have hround := abs_floor_div_pow_sub_le (((z.getD i 0 : ℚ) / 2 ^ p -
        shift d * wQ.getD i 0 / rQ : ℚ)) p
    rw [← hcoord] at hround
    have hx : ((((z.getD i 0 : ℚ) / 2 ^ p - shift d * wQ.getD i 0 / rQ : ℚ)) : ℝ) =
        cR d p z i - (shift d : ℝ) * w i / r := by
      push_cast; rw [hw i]; rfl
    rw [hx] at hround
    -- `w_i² ≤ A_ii γ ≤ ν γ ≤ 4 ν r²`
    have hwi : (w i) ^ 2 ≤ 4 * nu a t * r ^ 2 := by
      have h1 := sq_le_qf_mul_qf hsym hpsd (Pi.single i 1) G
      rw [qf_single, single_one_dotProduct] at h1
      have h2 : A i i ≤ nu a t := by
        have := hup (Pi.single i 1)
        rw [qf_single, single_one_dotProduct, Pi.single_eq_same, mul_one] at this
        exact this
      have h3 : 0 ≤ A i i := by have := hpsd (Pi.single i 1); rwa [qf_single] at this
      calc (w i) ^ 2 ≤ A i i * γ := h1
        _ ≤ nu a t * (4 * r ^ 2) := mul_le_mul h2 hγ4 hγpos.le (by linarith)
        _ = 4 * nu a t * r ^ 2 := by ring
    have hshift : (shift d : ℝ) ≤ 1 / 2 := by
      rw [shift]; push_cast
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (0 : ℝ) ≤ d := by positivity
      linarith
    have hshift0 : (0 : ℝ) ≤ shift d := by rw [shift]; push_cast; positivity
    have hmove : |(shift d : ℝ) * w i / r| ≤ (nu a t + 1) / 2 := by
      have h1 : |w i| / r ≤ nu a t + 1 := by
        rw [div_le_iff₀ hr0']
        have : (|w i|) ^ 2 ≤ ((nu a t + 1) * r) ^ 2 := by
          rw [sq_abs]
          nlinarith [sq_nonneg (nu a t - 1), sq_nonneg r]
        exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).mp this
      rw [mul_div_assoc, abs_mul, abs_of_nonneg hshift0, abs_div, abs_of_pos hr0']
      calc (shift d : ℝ) * (|w i| / r) ≤ 1 / 2 * (nu a t + 1) :=
            mul_le_mul hshift h1 (by positivity) (by norm_num)
        _ = (nu a t + 1) / 2 := by ring
    have hq1 : q ≤ 1 / 2 := by
      have : (3 : ℝ) * d * q ≤ 1 := hdq
      rw [hqdef, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, one_mul]
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) (by omega)
    have := omega_succ a t
    have h1 := abs_sub_abs_le_abs_sub (cR d p (newCenter d p z wQ rQ) i)
      (cR d p z i - (shift d : ℝ) * w i / r)
    have h2 := abs_sub (cR d p z i) ((shift d : ℝ) * w i / r)
    have h3 := hc i
    linarith

theorem nu_mono (a t : ℕ) : nu a t ≤ nu a (t + 1) := by
  rw [nu_succ]; have := two_le_nu a t; linarith

theorem omega_mono (a t : ℕ) : omega a t ≤ omega a (t + 1) := by
  have := omega_succ a t; have := two_le_nu a t; linarith

theorem SizeInv.mono {p a t : ℕ} {s : State} (h : SizeInv d p a t s) :
    SizeInv d p a (t + 1) s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2, h3, h4, h5, fun u ↦ (h6 u).trans ?_, fun i ↦ (h7 i).trans (omega_mono a t)⟩
  exact mul_le_mul_of_nonneg_right (nu_mono a t) (dotProduct_self_nonneg' u)

theorem sizeInv_init (R ρ : ℚ) : SizeInv d (gridExp d ρ) (radExp R) 0 (init d R ρ) := by
  refine ⟨by simp [init], by simp [init], fun row hrow ↦ ?_, ?_, fun u ↦ ?_, fun u ↦ ?_,
    fun i ↦ ?_⟩
  · simp only [init, List.mem_map, List.mem_range] at hrow
    obtain ⟨i, -, rfl⟩ := hrow
    simp
  · rw [AR_init]; exact isSymm_one.smul _
  · rw [AR_init, qf_smul, qf_one]; exact mul_nonneg (by positivity) (dotProduct_self_nonneg' u)
  · rw [AR_init, qf_smul, qf_one, nu, pow_zero, one_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (dotProduct_self_nonneg' u)
  · rw [cR_init, omega]; simp

theorem length_newMat_row {p : ℕ} {M : List (List ℤ)} {w : List ℚ} {γ : ℚ} :
    ∀ row ∈ newMat d p M w γ, row.length = d := by
  intro row hrow
  simp only [newMat, List.mem_map, List.mem_range] at hrow
  obtain ⟨i, -, rfl⟩ := hrow
  simp

/-- The sizes are preserved by a round, for every oracle. -/
theorem sizeInv_step {p k a t : ℕ} (hp : 3 * d + 10 ≤ p) {O : QVec → Option (Option QVec)}
    {s : State} (h : SizeInv d p a t s) : SizeInv d p a (t + 1) (step d p k O s) := by
  obtain ⟨z, M, f⟩ := s
  cases f with
  | some b => rw [step_of_flag_some rfl]; exact h.mono
  | none =>
    rw [step_of_flag_none]
    cases hOc : O (center d p z) with
    | none => exact h.mono
    | some o =>
      cases o with
      | none => exact h.mono
      | some g =>
        simp only [Option.elim]
        by_cases hγ : dotQ d g (mulVecG d p M g) ≤ 0
        · have : update d p k z M g = (z, M, some false) := by simp [update, hγ]
          rw [this]; exact h.mono
        · obtain ⟨-, -, -, hsym, hpsd, hup, hc⟩ := h
          obtain ⟨h1, h2, h3⟩ := update_size (k := k) hp hsym hpsd hup hc (not_le.mp hγ)
          have hupd : update d p k z M g = (newCenter d p z (mulVecG d p M g)
              (sqrtApprox k (dotQ d g (mulVecG d p M g))), newMat d p M (mulVecG d p M g)
              (dotQ d g (mulVecG d p M g)), none) := by simp [update, hγ]
          rw [hupd] at h1 h2 h3 ⊢
          exact ⟨by simp [newCenter], by simp [newMat], length_newMat_row,
            isSymm_AR_newMat hsym _ _, h1, h2, h3⟩

/-! ### The encoded state -/

theorem four_pow_add_two_le (a : ℕ) : (4 : ℝ) ^ a + 2 ≤ 2 ^ (2 * a + 2) := by
  have h1 : (1 : ℝ) ≤ 4 ^ a := one_le_pow₀ (by norm_num)
  have e : (2 : ℝ) ^ (2 * a + 2) = 4 * 4 ^ a := by
    rw [pow_add, pow_mul]; norm_num; ring
  rw [e]; linarith

theorem length_encIntBin_le {x : ℤ} {E : ℕ} (h : (|x| : ℝ) ≤ 2 ^ E) :
    (encIntBin x).length ≤ E + 2 := by
  rw [length_encIntBin]
  have h1 : x.natAbs < 2 ^ (E + 1) := by
    have : ((x.natAbs : ℕ) : ℝ) = |(x : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    have h2 : ((x.natAbs : ℕ) : ℝ) < 2 ^ (E + 1) := by
      rw [this, pow_succ]; linarith [show (0 : ℝ) < 2 ^ E by positivity]
    exact_mod_cast h2
  have := Nat.size_le.mpr h1
  omega

/-- **The encoded state has polynomial length.** -/
theorem length_encState_le {p a t T : ℕ} {s : State} (h : SizeInv d p a t s) (ht : t ≤ T) :
    (encState s).length ≤ 16 * (d + 1) ^ 2 * (2 * T + 2 * a + p + 5) := by
  obtain ⟨z, M, f⟩ := s
  obtain ⟨hz, hM, hrow, hsym, hpsd, hup, hc⟩ := h
  set E := 2 * T + 2 * a + p + 2
  have hpow : (0 : ℝ) < 2 ^ p := by positivity
  have hT1 : (t : ℝ) ≤ 2 ^ T :=
    (two_pow_ge t).trans (pow_le_pow_right₀ (by norm_num) ht)
  have hT2 : (2 : ℝ) ^ t ≤ 2 ^ T := pow_le_pow_right₀ (by norm_num) ht
  have hnu : nu a t * 2 ^ p ≤ 2 ^ E := by
    rw [nu]
    calc (2 : ℝ) ^ t * (4 ^ a + 2) * 2 ^ p ≤ 1 * 2 ^ T * 2 ^ (2 * a + 2) * 2 ^ p := by
          have := four_pow_add_two_le a
          gcongr
          · rw [one_mul]; exact hT2
      _ ≤ 2 ^ T * 2 ^ T * 2 ^ (2 * a + 2) * 2 ^ p := by
          gcongr; exact one_le_pow₀ (by norm_num)
      _ = 2 ^ E := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  have homega : omega a t * 2 ^ p ≤ 2 ^ E := by
    rw [omega, nu]
    calc (t : ℝ) * (2 ^ t * (4 ^ a + 2)) * 2 ^ p ≤ 2 ^ T * 2 ^ T * 2 ^ (2 * a + 2) * 2 ^ p := by
          have := four_pow_add_two_le a
          rw [← mul_assoc]
          gcongr
      _ = 2 ^ E := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  -- the center
  have hzb : ∀ x ∈ z, (encIntBin x).length ≤ E + 2 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    apply length_encIntBin_le
    have := hc ⟨i, hz ▸ hi⟩
    simp only [cR, abs_div, abs_of_pos hpow] at this
    rw [div_le_iff₀ hpow] at this
    have e : z.getD i 0 = z[i] := by simp [List.getD_eq_getElem?_getD, hi]
    rw [e] at this
    linarith
  -- the matrix
  have hMb : ∀ row ∈ M, ∀ x ∈ row, (encIntBin x).length ≤ E + 2 := by
    intro row hr x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    apply length_encIntBin_le
    have hi' : i < d := hM ▸ hi
    have hj' : j < d := (hrow _ hr) ▸ hj
    have := abs_le_of_qf_le hsym hpsd hup ⟨i, hi'⟩ ⟨j, hj'⟩
    simp only [AR_apply, entry, abs_div, abs_of_pos hpow] at this
    rw [div_le_iff₀ hpow] at this
    have e : (M.getD i []).getD j 0 = M[i][j] := by
      simp [List.getD_eq_getElem?_getD, hi, hj]
    rw [e] at this
    linarith
  have hlz := length_encList_le encIntBin z hzb
  have hlrow : ∀ row ∈ M, (encList encIntBin row).length ≤ d * (2 * (E + 2) + 1) := by
    intro row hr
    have := length_encList_le encIntBin row (hMb row hr)
    rwa [hrow row hr] at this
  have hlM := length_encList_le (encList encIntBin) M hlrow
  have hlf : (encOption encBool f).length ≤ 2 := by
    cases f with
    | none => simp [encOption_none]
    | some b => simp [encOption_some]
  rw [hz] at hlz
  rw [hM] at hlM
  simp only [encState, length_encPair]
  set F := 2 * (E + 2) + 1
  have hX : 2 * T + 2 * a + p + 5 = E + 3 := by omega
  rw [hX]
  have hF : F ≤ 2 * (E + 3) := by omega
  have h1 : d * F ≤ d * (2 * (E + 3)) := Nat.mul_le_mul_left d hF
  have h2 : d * (d * F) ≤ d * (d * (2 * (E + 3))) := Nat.mul_le_mul_left d h1
  have h3 : 1 ≤ E + 3 := by omega
  have h4 : d ≤ d * (E + 3) := Nat.le_mul_of_pos_right d (by omega)
  have h5 : (d + 1) ^ 2 = d * d + 2 * d + 1 := by ring
  rw [h5]
  nlinarith

end Background.Ellipsoid.Impl
