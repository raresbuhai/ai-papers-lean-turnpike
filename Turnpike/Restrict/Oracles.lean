module

public import Turnpike.Restrict.Proj
public import Turnpike.Restrict.Balls

/-!
# The separation oracles

The two oracles of the restriction algorithm are valid separation oracles
(`Ellipsoid.ValidOracle`) for the sets they search, in the coordinates of the chart:

* the primal set `primalSet`: the chart matrices `G(t)` with `G(t) ⪰ a Π`
  (`valid_primalOracle`);
* the dual set `dualSet`: the chart matrices `Y(s)` with `Y(s) ⪰ 0` and `⟨Y(s), G₀⟩ ≤ δ`
  (`valid_dualOracle`).

A negative direction `u` of `M(c)` from `LinAlg.psdTest` gives the cut `g_l = -uᵀ A_l u`, since
`uᵀ M(t) u` is affine in `t` and nonnegative on the set; a violated pairing gives the cut
`g_l = ⟨A_l, G₀⟩`. If the cut vanishes, the set is empty (`cutOr_valid`).
-/

@[expose] public section

open Background

namespace Turnpike.Restrict

open Matrix

/-! ### Casts and flat sums -/

theorem cast_quad {K : Type*} [Field K] [CharZero K] {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ)
    (x : Fin n → ℚ) :
    ((x ⬝ᵥ (M *ᵥ x) : ℚ) : K) = (fun i ↦ (x i : K)) ⬝ᵥ (M.map (Rat.cast : ℚ → K) *ᵥ
      fun i ↦ (x i : K)) := by
  simp [quad_eq_sum, Rat.cast_sum]

theorem cast_frob {K : Type*} [Field K] [CharZero K] {n : ℕ} (X H : Matrix (Fin n) (Fin n) ℚ) :
    ((frob X H : ℚ) : K) = frob (X.map (Rat.cast : ℚ → K)) (H.map (Rat.cast : ℚ → K)) := by
  simp [frob, Rat.cast_sum]

theorem sumR_sq (m : ℕ) (h : ℕ → ℚ) :
    sumR (m * m) h = ∑ i : Fin m, ∑ j : Fin m, h (m * i + j) := by
  rw [sumR_eq, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [finProdFinEquiv_val]

theorem pt_eq (m : ℕ) (x₀ : QVec) (dirs : List QVec) (c : QVec) (i j : Fin m) :
    pt x₀ dirs c (m * i + j) = chartMat (K := ℚ) m x₀ dirs (fun l ↦ atv c l) i j := by
  rw [← matOf_ptM]
  exact (ent_tab (r := m) (c := m) (fun i j ↦ pt x₀ dirs c (m * i + j)) i.isLt j.isLt).symm

theorem quadF_eq {K : Type*} [Field K] [CharZero K] (m : ℕ) (v u : QVec) :
    ((quadF m v u : ℚ) : K) =
      (fun i : Fin m ↦ (atv u i : K)) ⬝ᵥ (dirM m v *ᵥ fun i : Fin m ↦ (atv u i : K)) := by
  rw [quad_eq_sum, quadF, sumR_eq]
  simp only [sumR_eq, Rat.cast_sum, Rat.cast_mul, dirM_apply, atv]

theorem dirM_getD {K : Type*} [Field K] (m : ℕ) (dirs : List QVec) (l : Fin dirs.length) :
    dirM (K := K) m (dirs.getD l []) = dirM m dirs[l] := by
  rw [List.getD_eq_getElem _ _ l.isLt, Fin.getElem_fin]

theorem quad_chartMat_sub {K : Type} [Field K] [CharZero K] {m : ℕ} (x₀ : QVec)
    (dirs : List QVec) (t s : Fin dirs.length → K) (M : Matrix (Fin m) (Fin m) K)
    (U : Fin m → K) :
    U ⬝ᵥ ((chartMat m x₀ dirs t - M) *ᵥ U) - U ⬝ᵥ ((chartMat m x₀ dirs s - M) *ᵥ U) =
      ∑ l, (t l - s l) * U ⬝ᵥ (dirM m dirs[l] *ᵥ U) := by
  simp only [chartMat, quad_sub, quad_add, quad_sum, quad_smul]
  rw [show ∀ a b c d : K, a + b - c - (a + d - c) = b - d by intros; ring,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

theorem frob_chartMat_sub {K : Type} [Field K] [CharZero K] {m : ℕ} (x₀ : QVec)
    (dirs : List QVec) (t s : Fin dirs.length → K) (H : Matrix (Fin m) (Fin m) K) :
    frob (chartMat m x₀ dirs t) H - frob (chartMat m x₀ dirs s) H =
      ∑ l, (t l - s l) * frob (dirM m dirs[l]) H := by
  rw [frob_comm (chartMat m x₀ dirs t) H, frob_comm (chartMat m x₀ dirs s) H]
  simp only [chartMat, frob_add, frob_sum, frob_smul]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [frob_comm H]; ring

/-! ### Cuts -/

/-- `cutOr g` answers correctly when `g` separates `c` from the set. -/
theorem cutOr_valid {p : ℕ} (g : ℕ → ℚ) (K : Set (EuclideanSpace ℝ (Fin p))) (c : Fin p → ℝ)
    (hK : ∀ x ∈ K, ∑ l : Fin p, (g l : ℝ) * (x l - c l) < 0) :
    (cutOr (vec p g) = some none → K = ∅) ∧
      ∀ g', cutOr (vec p g) = some (some g') → (∃ i : Fin p, vecOf p g' i ≠ 0) ∧
        ∀ x ∈ K, ∑ i, ((vecOf p g' i : ℚ) : ℝ) * (x i - c i) ≤ 0 := by
  unfold cutOr
  split_ifs with h
  · refine ⟨fun _ ↦ ?_, fun g' hg' ↦ by simp at hg'⟩
    rw [List.all_eq_true] at h
    have hz : ∀ l : Fin p, g l = 0 := fun l ↦ by
      have := h (g l) (List.mem_map.2 ⟨l, List.mem_range.2 l.isLt, rfl⟩)
      simpa using this
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have := hK x hx
    simp [hz] at this
  · refine ⟨fun h' ↦ by simp at h', fun g' hg' ↦ ?_⟩
    simp only [Option.some.injEq] at hg'
    subst hg'
    have hv : vecOf p (vec p g) = fun i : Fin p ↦ g i := vecOf_vec p g
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [List.all_eq_true] at h
      push Not at h
      obtain ⟨q, hq, hq0⟩ := h
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hq
      refine ⟨⟨l, List.mem_range.1 hl⟩, ?_⟩
      rw [hv]
      simpa using hq0
    · rw [hv]; exact (hK x hx).le

/-! ### The primal oracle -/

/-- The primal search set: chart coordinates `t` with `G(t) ⪰ a Π`. -/
def primalSet (m : ℕ) (a : ℝ) (P : Matrix (Fin m) (Fin m) ℝ) (x₀ : QVec)
    (dirs : List QVec) :
    Set (EuclideanSpace ℝ (Fin dirs.length)) :=
  {t | ∀ x, 0 ≤ x ⬝ᵥ ((chartMat m x₀ dirs (fun l ↦ t l) - a • P) *ᵥ x)}

/-- The matrix tested by the primal oracle. -/
theorem matOf_primalTest (m : ℕ) (a : ℚ) (P : QMat) (x₀ : QVec) (dirs : List QVec) (c : QVec) :
    matOf m m (tab m m fun i j ↦ pt x₀ dirs c (m * i + j) - a * ent P i j) =
      chartMat (K := ℚ) m x₀ dirs (fun l ↦ atv c l) - a • matOf m m P := by
  rw [matOf_tab]
  funext i j
  simp only [Matrix.of_apply, pt_eq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rfl

/-- A negative direction of a symmetric affine family gives a valid cut. -/
theorem psd_cut {m : ℕ} (x₀ : QVec) (dirs : List QVec) (M : Matrix (Fin m) (Fin m) ℝ)
    (K : Set (EuclideanSpace ℝ (Fin dirs.length)))
    (hK : ∀ t ∈ K, ∀ x, 0 ≤ x ⬝ᵥ ((chartMat m x₀ dirs (fun l ↦ t l) - M) *ᵥ x))
    (c : QVec) (u : QVec)
    (hneg : (fun i : Fin m ↦ (atv u i : ℝ)) ⬝ᵥ ((chartMat m x₀ dirs (fun l ↦ (atv c l : ℝ)) - M) *ᵥ
      fun i : Fin m ↦ (atv u i : ℝ)) < 0) :
    ∀ t ∈ K, ∑ l : Fin dirs.length, ((-quadF m (dirs.getD l []) u : ℚ) : ℝ) *
      (t l - (atv c l : ℝ)) < 0 := by
  intro t ht
  have h1 := hK t ht fun i : Fin m ↦ (atv u i : ℝ)
  have h2 := quad_chartMat_sub x₀ dirs (fun l ↦ t l) (fun l ↦ (atv c l : ℝ)) M
    fun i : Fin m ↦ (atv u i : ℝ)
  have h3 : ∑ l : Fin dirs.length, ((-quadF m (dirs.getD l []) u : ℚ) : ℝ) *
      (t l - (atv c l : ℝ)) = -∑ l, (t l - (atv c l : ℝ)) *
        (fun i : Fin m ↦ (atv u i : ℝ)) ⬝ᵥ (dirM m dirs[l] *ᵥ fun i : Fin m ↦ (atv u i : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Rat.cast_neg, quadF_eq, dirM_getD]
    ring
  rw [h3]
  linarith

/-- **The primal oracle is valid.** -/
theorem valid_primalOracle {m T₀ : ℕ} {eqs : MatSys} {P : QMat}
    (hPs : (matOf m m P)ᵀ = matOf m m P) {x₀ : QVec} {dirs : List QVec} {free : List ℕ}
    (hch : solveSys m (primalSys m T₀ eqs P) = some (x₀, dirs, free)) (a : ℚ) :
    Ellipsoid.ValidOracle dirs.length (primalOracle m a P x₀ dirs)
      (primalSet m a ((matOf m m P).map (Rat.cast : ℚ → ℝ)) x₀ dirs) := by
  intro c _
  unfold primalOracle
  cases hu : LinAlg.psdTest m (tab m m fun i j ↦ pt x₀ dirs c (m * i + j) - a * ent P i j) with
  | none => simp
  | some u =>
    simp only [Option.elim]
    have hsymm : (matOf m m (tab m m fun i j ↦ pt x₀ dirs c (m * i + j) -
        a * ent P i j)).IsSymm := by
      rw [matOf_primalTest]
      have := (primalSys_iff (K := ℚ) P _).1 (solveSys_chartMat hch (fun l ↦ atv c l))
      rw [unflat_flatOf] at this
      have hs : (chartMat (K := ℚ) m x₀ dirs fun l ↦ atv c l)ᵀ = _ := this.1.1
      change ((chartMat m x₀ dirs fun l ↦ atv c l) - a • matOf m m P)ᵀ = _
      rw [transpose_sub, transpose_smul, hs, hPs]
    have hneg := LinAlg.psdTest_some hsymm hu
    rw [matOf_primalTest] at hneg
    have hneg' : (fun i : Fin m ↦ (atv u i : ℝ)) ⬝ᵥ ((chartMat m x₀ dirs (fun l ↦ (atv c l : ℝ)) -
        (a : ℝ) • (matOf m m P).map (Rat.cast : ℚ → ℝ)) *ᵥ fun i : Fin m ↦ (atv u i : ℝ)) < 0 := by
      have := (Rat.cast_lt (K := ℝ)).2 hneg
      have hmap : ((chartMat m x₀ dirs fun l ↦ atv c l) - a • matOf m m P).map
          (Rat.cast : ℚ → ℝ) = chartMat m x₀ dirs (fun l ↦ (atv c l : ℝ)) -
            (a : ℝ) • (matOf m m P).map (Rat.cast : ℚ → ℝ) := by
        rw [← map_chartMat]; funext i j; simp
      rw [cast_quad, Rat.cast_zero, hmap] at this
      exact this
    have hcut := psd_cut x₀ dirs ((a : ℝ) • (matOf m m P).map (Rat.cast : ℚ → ℝ))
      (primalSet m a ((matOf m m P).map (Rat.cast : ℚ → ℝ)) x₀ dirs)
      (fun t ht ↦ ht) c u hneg'
    exact cutOr_valid (fun l ↦ -quadF m (dirs.getD l []) u) _ _ hcut

/-! ### The dual oracle -/

/-- The dual search set: chart coordinates `s` with `Y(s) ⪰ 0` and `⟨Y(s), G₀⟩ ≤ δ`. -/
def dualSet (m : ℕ) (δ : ℝ) (x₀ y₀ : QVec) (dirs : List QVec) :
    Set (EuclideanSpace ℝ (Fin dirs.length)) :=
  {s | (∀ x, 0 ≤ x ⬝ᵥ (chartMat m y₀ dirs (fun l ↦ s l) *ᵥ x)) ∧
    frob (chartMat m y₀ dirs (fun l ↦ s l)) (dirM m x₀) ≤ δ}

theorem cast_sumR_ent {K : Type} [Field K] [CharZero K] (m : ℕ) (dirs : List QVec) (x₀ : QVec)
    (l : Fin dirs.length) :
    ((sumR (m * m) (fun f ↦ ent dirs l f * atv x₀ f) : ℚ) : K) =
      frob (dirM m dirs[l]) (dirM m x₀) := by
  rw [sumR_sq, ← dirM_getD]
  simp only [Rat.cast_sum, Rat.cast_mul, frob, dirM_apply, ent, atv]

theorem cast_sumR_pt {K : Type} [Field K] [CharZero K] (m : ℕ) (y₀ : QVec) (dirs : List QVec)
    (x₀ c : QVec) :
    ((sumR (m * m) (fun f ↦ pt y₀ dirs c f * atv x₀ f) : ℚ) : K) =
      frob (chartMat m y₀ dirs (fun l ↦ (atv c l : K))) (dirM m x₀) := by
  rw [← map_chartMat, sumR_sq]
  simp only [pt_eq, Rat.cast_sum, Rat.cast_mul, frob, Matrix.map_apply, dirM_apply, atv]

/-- **The dual oracle is valid.** -/
theorem valid_dualOracle {m : ℕ} {P : QMat} {pdirs : List QVec} {y₀ : QVec}
    {dirs : List QVec} {free : List ℕ}
    (hch : solveSys m (dualSys m P pdirs) = some (y₀, dirs, free)) (δ : ℚ) (x₀ : QVec) :
    Ellipsoid.ValidOracle dirs.length (dualOracle m δ x₀ y₀ dirs) (dualSet m δ x₀ y₀ dirs) := by
  intro c _
  unfold dualOracle
  cases hu : LinAlg.psdTest m (ptM m y₀ dirs c) with
  | none =>
    simp only [Option.elim]
    split_ifs with hval
    · simp
    · push Not at hval
      refine cutOr_valid (fun l ↦ sumR (m * m) fun f ↦ ent dirs l f * atv x₀ f) _ _ ?_
      intro s hs
      have h1 := frob_chartMat_sub (K := ℝ) y₀ dirs (fun l ↦ s l) (fun l ↦ (atv c l : ℝ))
        (dirM m x₀)
      have h2 := (Rat.cast_lt (K := ℝ)).2 hval
      rw [cast_sumR_pt] at h2
      have h3 := hs.2
      have h4 : ∑ l : Fin dirs.length, ((sumR (m * m) fun f ↦ ent dirs l f * atv x₀ f : ℚ) : ℝ) *
          (s l - (atv c l : ℝ)) = ∑ l, (s l - (atv c l : ℝ)) * frob (dirM m dirs[l]) (dirM m x₀) :=
        Finset.sum_congr rfl fun l _ ↦ by rw [cast_sumR_ent]; ring
      change ∑ l : Fin dirs.length, ((sumR (m * m) fun f ↦ ent dirs l f * atv x₀ f : ℚ) : ℝ) *
        (s l - (atv c l : ℝ)) < 0
      rw [h4, ← h1]
      linarith
  | some u =>
    simp only [Option.elim]
    have hY := (dualSys_iff (K := ℚ) P pdirs _).1 (solveSys_chartMat hch (fun l ↦ atv c l))
    rw [unflat_flatOf] at hY
    have hsymm : (matOf m m (ptM m y₀ dirs c)).IsSymm := by
      rw [matOf_ptM]; exact hY.1.1
    have hneg := LinAlg.psdTest_some hsymm hu
    rw [matOf_ptM] at hneg
    have hneg' : (fun i : Fin m ↦ (atv u i : ℝ)) ⬝ᵥ ((chartMat m y₀ dirs (fun l ↦ (atv c l : ℝ)) -
        0) *ᵥ fun i : Fin m ↦ (atv u i : ℝ)) < 0 := by
      have := (Rat.cast_lt (K := ℝ)).2 hneg
      rw [cast_quad, Rat.cast_zero, map_chartMat] at this
      rw [sub_zero]; exact this
    have hcut := psd_cut y₀ dirs 0 (dualSet m δ x₀ y₀ dirs)
      (fun t ht x ↦ by rw [sub_zero]; exact ht.1 x) c u hneg'
    exact cutOr_valid (fun l ↦ -quadF m (dirs.getD l []) u) _ _ hcut

/-! ### Outer balls -/

/-- The primal search set lies in the ball of radius `p T₀ + 1`. -/
theorem primalSet_subset {m T₀ : ℕ} {eqs : MatSys} {P : QMat} {x₀ : QVec} {dirs : List QVec}
    {free : List ℕ} (hch : solveSys m (primalSys m T₀ eqs P) = some (x₀, dirs, free))
    (hPs : ((matOf m m P).map (Rat.cast : ℚ → ℝ))ᵀ = (matOf m m P).map (Rat.cast : ℚ → ℝ))
    (hPP : (matOf m m P).map (Rat.cast : ℚ → ℝ) * (matOf m m P).map (Rat.cast : ℚ → ℝ) =
      (matOf m m P).map (Rat.cast : ℚ → ℝ)) {a : ℝ} (ha : 0 ≤ a) :
    primalSet m a ((matOf m m P).map (Rat.cast : ℚ → ℝ)) x₀ dirs ⊆
      Metric.closedBall 0 ((dirs.length * (T₀ : ℚ) + 1 : ℚ) : ℝ) := by
  intro t ht
  set G := chartMat m x₀ dirs (fun l ↦ t l)
  have hG := (primalSys_iff (K := ℝ) P _).1 (solveSys_chartMat hch (fun l ↦ t l))
  rw [unflat_flatOf] at hG
  have hpsd : ∀ x, 0 ≤ x ⬝ᵥ (G *ᵥ x) := fun x ↦ by
    have h1 := ht x
    rw [quad_sub, quad_smul] at h1
    have h2 := quad_proj_nonneg hPs hPP x
    nlinarith
  have hent : ∀ i j, |G i j| ≤ T₀ := fun i j ↦ by
    have := abs_le_trace_of_psd hG.1.1 hpsd i j
    rwa [hG.1.2.1] at this
  have hl : ∀ l, |t l| ≤ T₀ := fun l ↦ by
    obtain ⟨i, j, hij⟩ := exists_entry_eq hch (fun l ↦ t l) l
    rw [← hij]; exact hent i j
  rw [Metric.mem_closedBall, dist_zero_right]
  have := norm_le_of_abs_le t (Nat.cast_nonneg T₀) hl
  push_cast
  exact this

/-- The dual search set lies in the ball of radius `p + 1`. -/
theorem dualSet_subset {m : ℕ} {P : QMat} {pdirs : List QVec} {y₀ : QVec} {dirs : List QVec}
    {free : List ℕ} (hch : solveSys m (dualSys m P pdirs) = some (y₀, dirs, free)) (δ : ℝ)
    (x₀ : QVec) :
    dualSet m δ x₀ y₀ dirs ⊆ Metric.closedBall 0 ((dirs.length + 1 : ℚ) : ℝ) := by
  intro s hs
  set Y := chartMat m y₀ dirs (fun l ↦ s l)
  have hY := (dualSys_iff (K := ℝ) P pdirs _).1 (solveSys_chartMat hch (fun l ↦ s l))
  rw [unflat_flatOf] at hY
  have hent : ∀ i j, |Y i j| ≤ 1 := fun i j ↦ by
    have := abs_le_trace_of_psd hY.1.1 hs.1 i j
    rwa [hY.2.1] at this
  have hl : ∀ l, |s l| ≤ 1 := fun l ↦ by
    obtain ⟨i, j, hij⟩ := exists_entry_eq hch (fun l ↦ s l) l
    rw [← hij]; exact hent i j
  rw [Metric.mem_closedBall, dist_zero_right]
  have := norm_le_of_abs_le s zero_le_one hl
  push_cast
  linarith

end Turnpike.Restrict
