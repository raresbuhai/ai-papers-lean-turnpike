module

public import Background.Ellipsoid.Numerics

/-!
# Correctness of the method

* `ellipsoid_some'`: a returned point has length `d` and was accepted by the oracle (the status
  `some true` is set only on acceptance, and the center is never changed afterwards).
* `ellipsoid_none'`: suppose the run returns nothing although `K ⊆ B(0, R)` contains a ball of
  radius `ρ` and the oracle is valid. Along the run, `K` stays inside the current ellipsoid
  (`round_spec`), the oracle never reports emptiness and every cut has `γ > 0` (the ball forces
  `A ⪰ ρ² I`), so the run does all its rounds. The current matrix stays below `μ^t B_t` in the
  Loewner order, where the comparison matrices `B_t` follow the exact cuts from `4^a I`
  (monotonicity and homogeneity of the cut), with `det B_t = (κ^d (1 - β))^t 4^{ad}` (matrix
  determinant lemma). At the end the ball gives `μ^T B_T ⪰ ρ² I`, so
  `ρ^{2d} ≤ (μ^d κ^d (1 - β))^T 4^{ad}`, contradicting `phi_pow_lt`.
-/

@[expose] public section

namespace Background.Ellipsoid.Impl

open Matrix

variable {d : ℕ}

/-- `O` is a valid separation oracle for `K ⊆ ℝ^d` at every query of length `d` (the
interface's `ValidOracle`). -/
def ValidOracle (d : ℕ) (O : QVec → Option (Option QVec))
    (K : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ c : QVec, c.length = d →
    (O c = some none → K = ∅) ∧
      ∀ g, O c = some (some g) → (∃ i : Fin d, vecOf d g i ≠ 0) ∧
        ∀ x ∈ K, ∑ i, ((vecOf d g i : ℚ) : ℝ) * (x i - ((vecOf d c i : ℚ) : ℝ)) ≤ 0

theorem iterate_induction {α : Type*} (f : α → α) (P : ℕ → α → Prop) {s : α} (h0 : P 0 s)
    (hs : ∀ t a, P t a → P (t + 1) (f a)) (n : ℕ) : P n (f^[n] s) := by
  induction n with
  | zero => exact h0
  | succ n ih => rw [Function.iterate_succ_apply']; exact hs n _ ih

theorem step_of_flag_some {p k : ℕ} {O : QVec → Option (Option QVec)} {s : State} {b : Bool}
    (h : s.2.2 = some b) : step d p k O s = s := by
  obtain ⟨z, M, f⟩ := s
  simp only at h
  subst h
  rfl

theorem step_of_flag_none {p k : ℕ} {O : QVec → Option (Option QVec)} (z : List ℤ)
    (M : List (List ℤ)) : step d p k O (z, M, none) =
      (O (center d p z)).elim (z, M, some true)
        fun o ↦ o.elim (z, M, some false) (update d p k z M) := rfl

theorem update_flag {p k : ℕ} (z : List ℤ) (M : List (List ℤ)) (g : List ℚ) :
    (update d p k z M g).2.2 ≠ some true := by
  unfold update
  split_ifs <;> simp

/-- The status `some true` certifies that the current center was accepted. -/
theorem step_accept {p k : ℕ} {O : QVec → Option (Option QVec)} {s : State}
    (h : s.2.2 = some true → O (center d p s.1) = none) :
    (step d p k O s).2.2 = some true → O (center d p (step d p k O s).1) = none := by
  obtain ⟨z, M, f⟩ := s
  cases f with
  | some b => rw [step_of_flag_some rfl]; exact h
  | none =>
    rw [step_of_flag_none]
    cases hO : O (center d p z) with
    | none => intro _; exact hO
    | some o =>
      cases o with
      | none => simp
      | some g => intro h'; exact absurd h' (update_flag z M g)

/-- **A returned point** has length `d` and is accepted by the oracle. -/
theorem ellipsoid_some' {R ρ : ℚ} {O : QVec → Option (Option QVec)} {c : QVec}
    (h : ellipsoid d R ρ O = some c) : c.length = d ∧ O c = none := by
  have hinv := iterate_induction (step d (gridExp d ρ) (sqrtExp d) O)
    (fun _ s ↦ s.2.2 = some true → O (center d (gridExp d ρ) s.1) = none) (s := init d R ρ)
    (by simp [init]) (fun _ _ ha ↦ step_accept ha) (steps d R ρ)
  unfold ellipsoid finish at h
  split_ifs at h with hf
  cases h
  exact ⟨length_center _ _ _, hinv hf⟩

/-! ### No point returned -/

/-- The determinant factor of the exact cut. -/
noncomputable def ratio (d : ℕ) : ℝ := (cutK d : ℝ) ^ d * (1 - cutB d)

/-- The invariant of a running state after `t` rounds: `K` lies in the current ellipsoid, the
matrix is symmetric and lies below `μ^t B` for a comparison matrix `B` of known determinant. -/
def RunInv (d p : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) (μ R₀ : ℝ) (t : ℕ) (z : List ℤ)
    (M : List (List ℤ)) : Prop :=
  (∀ y ∈ K, ⇑y ∈ Ell (cR d p z) (AR d p M)) ∧ (AR d p M).IsSymm ∧
    ∃ B : Matrix (Fin d) (Fin d) ℝ, B.IsSymm ∧ (∀ u, qf (AR d p M) u ≤ μ ^ t * qf B u) ∧
      B.det = ratio d ^ t * R₀

theorem cutB_nonneg : (0 : ℝ) ≤ cutB d := by rw [cutB]; push_cast; positivity

theorem cutB_le_one : (cutB d : ℝ) ≤ 1 := by
  rw [cutB]; push_cast
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ d := by positivity
  linarith

theorem cutK_nonneg : (0 : ℝ) ≤ cutK d := by rw [cutK]; push_cast; positivity

/-- The comparison matrices follow the exact cuts. -/
theorem runInv_cut {p : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} {μ R₀ : ℝ} (hμ : 0 < μ)
    {t : ℕ} {z z' : List ℤ} {M M' : List (List ℤ)} {G : Fin d → ℝ}
    (hrun : RunInv d p K μ R₀ t z M) (hγ : 0 < qf (AR d p M) G)
    (hK' : ∀ y ∈ K, ⇑y ∈ Ell (cR d p z') (AR d p M')) (hsym' : (AR d p M').IsSymm)
    (hle : ∀ u, qf (AR d p M') u ≤ μ * qf (cutR (AR d p M) G) u) :
    RunInv d p K μ R₀ (t + 1) z' M' := by
  obtain ⟨-, hsym, B, hB, hAB, hdet⟩ := hrun
  have hμt : 0 < μ ^ t := pow_pos hμ t
  have hBsym : (μ ^ t • B).IsSymm := hB.smul _
  have hγB : 0 < qf (μ ^ t • B) G := by
    rw [qf_smul]
    have := hAB G
    linarith
  refine ⟨hK', hsym', cutR B G, (isSymm_cutM hB G).smul _, fun u ↦ ?_, ?_⟩
  · have h1 := qf_cutM_mono (cutB_nonneg (d := d)) (cutB_le_one (d := d)) hsym hBsym hγ hγB
      (fun u ↦ by rw [qf_smul]; exact hAB u) u
    rw [cutM_smul _ hμt.ne', qf_smul] at h1
    calc qf (AR d p M') u ≤ μ * qf (cutR (AR d p M) G) u := hle u
      _ = μ * (cutK d * qf (cutM (cutB d) (AR d p M) G) u) := by rw [cutR, qf_smul]
      _ ≤ μ * (cutK d * (μ ^ t * qf (cutM (cutB d) B G) u)) := by
          gcongr
          exact cutK_nonneg
      _ = μ ^ (t + 1) * qf (cutR B G) u := by rw [cutR, qf_smul]; ring
  · have hγB' : qf B G ≠ 0 := by
      rw [qf_smul] at hγB
      exact (pos_of_mul_pos_right hγB hμt.le).ne'
    rw [cutR, det_smul, det_cutM _ hγB', hdet, Fintype.card_fin, ratio, pow_succ]
    ring

theorem dotProduct_self_pos_of_ne {G : Fin d → ℝ} {i : Fin d} (hi : G i ≠ 0) :
    0 < G ⬝ᵥ G := by
  have h := Finset.single_le_sum (f := fun j ↦ G j * G j) (fun j _ ↦ mul_self_nonneg (G j))
    (Finset.mem_univ i)
  have : 0 < G i * G i := mul_self_pos.mpr hi
  exact this.trans_le h

/-- **No point returned**: then `K` contains no ball of radius `ρ`. -/
theorem ellipsoid_none' {R ρ : ℚ} {O : QVec → Option (Option QVec)} (hρ : 0 < ρ)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : K ⊆ Metric.closedBall 0 (R : ℝ))
    (hO : ValidOracle d O K) (h : ellipsoid d R ρ O = none) (x : EuclideanSpace ℝ (Fin d)) :
    ¬ Metric.ball x (ρ : ℝ) ⊆ K := by
  intro hball
  set p := gridExp d ρ
  set k := sqrtExp d
  set μ := mu d p ρ with hμdef
  set R₀ : ℝ := ((4 : ℝ) ^ radExp R) ^ d with hR₀
  have hρR : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hxK : x ∈ K := hball (Metric.mem_ball_self hρR)
  have hμ : 0 < μ := by
    rw [hμdef, mu]
    have : (0 : ℝ) < infl d := by rw [infl_eq]; have := eps_pos (d := d); positivity
    positivity
  -- the invariant along the run
  let Inv : ℕ → State → Prop := fun t s ↦
    s.2.2 ≠ some false ∧ (s.2.2 = none → RunInv d p K μ R₀ t s.1 s.2.1)
  have h0 : Inv 0 (init d R ρ) := by
    refine ⟨by simp [init], fun _ ↦ ?_⟩
    refine ⟨fun y hy u ↦ ?_, ?_, (4 : ℝ) ^ radExp R • 1, (isSymm_one).smul _, fun u ↦ ?_, ?_⟩
    · rw [cR_init, AR_init, sub_zero, qf_smul, qf_one]
      have hy' := hK hy
      rw [Metric.mem_closedBall, dist_zero_right] at hy'
      have hCS := sq_le_qf_mul_qf (isSymm_one (n := Fin d) (α := ℝ))
        (fun v ↦ by rw [qf_one, dotProduct_self_eq_norm_sq]; positivity) u ⇑y
      rw [one_mulVec, qf_one, qf_one] at hCS
      have hyy : ⇑y ⬝ᵥ ⇑y ≤ (4 : ℝ) ^ radExp R := by
        rw [dotProduct_self_eq_norm_sq, WithLp.toLp_ofLp]
        have h1 := radExp_spec R
        have h2 : (4 : ℝ) ^ radExp R = (2 ^ radExp R) ^ 2 := by
          rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]
        rw [h2]
        exact pow_le_pow_left₀ (norm_nonneg _) (hy'.trans h1) 2
      have hu : 0 ≤ u ⬝ᵥ u := by rw [dotProduct_self_eq_norm_sq]; positivity
      calc (u ⬝ᵥ ⇑y) ^ 2 ≤ (u ⬝ᵥ u) * (⇑y ⬝ᵥ ⇑y) := hCS
        _ ≤ (u ⬝ᵥ u) * (4 : ℝ) ^ radExp R := mul_le_mul_of_nonneg_left hyy hu
        _ = _ := by ring
    · rw [AR_init]; exact (isSymm_one).smul _
    · rw [AR_init, pow_zero, one_mul]
    · rw [pow_zero, one_mul, det_smul, det_one, mul_one, Fintype.card_fin]
  have hstep : ∀ t s, Inv t s → Inv (t + 1) (step d p k O s) := by
    rintro t ⟨z, M, f⟩ ⟨hf, hrun⟩
    cases f with
    | some b =>
      rw [step_of_flag_some rfl]
      exact ⟨hf, fun h ↦ by simp at h⟩
    | none =>
      have hrun := hrun rfl
      rw [step_of_flag_none]
      obtain ⟨hempty, hcutO⟩ := hO (center d p z) (length_center _ _ _)
      cases hOc : O (center d p z) with
      | none => exact ⟨by simp, fun h ↦ by simp at h⟩
      | some o =>
        cases o with
        | none =>
          have := hempty hOc
          rw [this] at hxK
          exact absurd hxK (Set.notMem_empty x)
        | some g =>
          obtain ⟨⟨i, hi⟩, hcut⟩ := hcutO g hOc
          have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (fun h ↦ by subst h; exact i.elim0)
          have hGi : gR d g i ≠ 0 := by simpa [gR] using hi
          obtain ⟨hK0, hsym, -⟩ := id hrun
          have hA := qf_ge_of_ball hρR (fun y hy ↦ hK0 y (hball hy))
          have hγR : 0 < qf (AR d p M) (gR d g) :=
            (mul_pos (pow_pos hρR 2) (dotProduct_self_pos_of_ne hGi)).trans_le (hA _)
          have hγ : 0 < dotQ d g (mulVecG d p M g) := by
            have := dotQ_mulVecG (d := d) (p := p) M g
            rw [← this] at hγR
            exact_mod_cast hγR
          have hcut' : ∀ y ∈ K, gR d g ⬝ᵥ (⇑y - cR d p z) ≤ 0 := by
            intro y hy
            have := hcut y hy
            simp only [vecOf_center] at this
            exact this
          obtain ⟨hf', hK', hsym', hle⟩ := round_spec hd hρR hball hK0 hsym hcut' hγ
            (two_pow_gridExp ρ) two_pow_sqrtExp
          refine ⟨by simp only [Option.elim]; rw [hf']; simp, fun _ ↦ ?_⟩
          exact runInv_cut hμ hrun hγR hK' hsym' hle
  have hT := iterate_induction (step d p k O) Inv h0 hstep (steps d R ρ)
  set sT := (step d p k O)^[steps d R ρ] (init d R ρ)
  have hnone : sT.2.2 = none := by
    have h' : finish d p sT = none := h
    unfold finish at h'
    split_ifs at h' with hf
    rcases hs : sT.2.2 with _ | b
    · rfl
    · cases b
      · exact absurd hs hT.1
      · exact absurd hs hf
  obtain ⟨hKT, hsymT, B, hB, hAB, hdet⟩ := hT.2 hnone
  have hAT := qf_ge_of_ball hρR (fun y hy ↦ hKT y (hball hy))
  have hBlo : ∀ u, (ρ : ℝ) ^ 2 / μ ^ steps d R ρ * (u ⬝ᵥ u) ≤ qf B u := by
    intro u
    have := (hAT u).trans (hAB u)
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hμ _)]
    linarith
  have hdetB := pow_le_det_of_qf_ge hB (by positivity) hBlo
  rw [hdet, div_pow, div_le_iff₀ (by positivity)] at hdetB
  have hlt := phi_pow_lt (d := d) (R := R) hρ
  have e : ratio d ^ steps d R ρ * R₀ * (μ ^ steps d R ρ) ^ d =
      ((mu d (gridExp d ρ) ρ) ^ d * ((cutK d : ℝ) ^ d * (1 - cutB d))) ^ steps d R ρ *
        ((4 : ℝ) ^ radExp R) ^ d := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm d (steps d R ρ)]
    simp only [ratio, hR₀, hμdef, p]
    ring
  rw [e, ← pow_mul] at hdetB
  linarith

end Background.Ellipsoid.Impl
