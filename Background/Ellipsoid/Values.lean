module

public import Background.Ellipsoid.Defs
public import Background.Ellipsoid.Quad

/-!
# What the stored data denote

The real center `cR d p z = 2^{-p} z`, the real matrix `AR d p M = 2^{-p} M` and the real cut
`gR d g` (the first `d` entries of `g`), and the values of the list computations of a round in
these terms: `mulVecG` is `A g`, `dotQ d g (A g)` is `gᵀ A g`, `sqrtApprox` approximates `√γ`
from below with relative error `2^{-k}`, and the rounded center and matrix are within one grid
step `2^{-p}` (from below) of the exact values. Symmetry of the stored matrix is preserved.
-/

@[expose] public section

namespace Background.Ellipsoid.Impl

open Matrix

/-- The real center. -/
noncomputable def cR (d p : ℕ) (z : List ℤ) : Fin d → ℝ := fun i ↦ (z.getD i 0 : ℝ) / 2 ^ p

/-- The real matrix. -/
noncomputable def AR (d p : ℕ) (M : List (List ℤ)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ (entry M i j : ℝ) / 2 ^ p

/-- The real cut vector. -/
noncomputable def gR (d : ℕ) (g : List ℚ) : Fin d → ℝ := fun i ↦ ((vecOf d g i : ℚ) : ℝ)

theorem sum_range_eq_sum_fin {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range]
  rfl

theorem getD_map_range {β : Type*} (n : ℕ) (f : ℕ → β) (b : β) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i b = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

@[simp]
theorem length_center (d p : ℕ) (z : List ℤ) : (center d p z).length = d := by
  simp [center]

theorem vecOf_center (d p : ℕ) (z : List ℤ) (i : Fin d) :
    ((vecOf d (center d p z) i : ℚ) : ℝ) = cR d p z i := by
  simp only [vecOf, center, getD_map_range _ _ _ i.isLt, cR]
  push_cast
  rfl

theorem AR_apply (d p : ℕ) (M : List (List ℤ)) (i j : Fin d) :
    AR d p M i j = (entry M i j : ℝ) / 2 ^ p := rfl

theorem getD_mulVecG {d p : ℕ} (M : List (List ℤ)) (g : List ℚ) (i : Fin d) :
    (((mulVecG d p M g).getD i 0 : ℚ) : ℝ) = (AR d p M *ᵥ gR d g) i := by
  simp only [mulVecG, getD_map_range _ _ _ i.isLt, sum_range_eq_sum_fin, mulVec, dotProduct,
    AR_apply, gR, vecOf]
  push_cast
  rfl

theorem dotQ_eq {d : ℕ} (u v : List ℚ) :
    ((dotQ d u v : ℚ) : ℝ) = ∑ i : Fin d, ((u.getD i 0 : ℚ) : ℝ) * ((v.getD i 0 : ℚ) : ℝ) := by
  simp only [dotQ, sum_range_eq_sum_fin]
  push_cast
  rfl

theorem dotQ_mulVecG {d p : ℕ} (M : List (List ℤ)) (g : List ℚ) :
    ((dotQ d g (mulVecG d p M g) : ℚ) : ℝ) = qf (AR d p M) (gR d g) := by
  rw [dotQ_eq, qf, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [getD_mulVecG]
  rfl

/-! ### The square root -/

/-- `sqrtApprox k γ` is at most `√γ`, with relative error at most `2^{-k}`. -/
theorem sqrtApprox_spec (k : ℕ) {γ : ℚ} (hγ : 0 < γ) :
    0 < sqrtApprox k γ ∧ sqrtApprox k γ ^ 2 ≤ γ ∧
      γ ≤ sqrtApprox k γ ^ 2 * (1 + 1 / (2 : ℚ) ^ k) ^ 2 := by
  set n := γ.num.toNat
  set m := γ.den
  have hn : (n : ℤ) = γ.num := Int.toNat_of_nonneg (Rat.num_pos.mpr hγ).le
  have hn1 : 1 ≤ n := by have := Rat.num_pos.mpr hγ; omega
  have hm : 0 < m := γ.den_pos
  have hγnm : γ = (n : ℚ) / m := by
    rw [← Rat.num_div_den γ]
    congr 1
    exact_mod_cast hn.symm
  set N := n * m * 4 ^ k
  set s := Nat.sqrt N
  have hs1 : s * s ≤ N := Nat.sqrt_le N
  have hs2 : N < (s + 1) * (s + 1) := Nat.lt_succ_sqrt N
  have hs3 : 2 ^ k ≤ s := by
    rw [Nat.le_sqrt]
    calc 2 ^ k * 2 ^ k = 1 * 1 * 4 ^ k := by rw [← mul_pow]; ring
      _ ≤ N := Nat.mul_le_mul_right _ (Nat.mul_le_mul hn1 hm)
  have hr : sqrtApprox k γ = (s : ℚ) / (m * 2 ^ k) := rfl
  have hspos : (0 : ℚ) < s := by
    have : 0 < s := lt_of_lt_of_le (Nat.two_pow_pos k) hs3
    exact_mod_cast this
  have hmq : (0 : ℚ) < m := by exact_mod_cast hm
  have h2k : (0 : ℚ) < 2 ^ k := by positivity
  have hNq : (N : ℚ) = n * m * 4 ^ k := by simp [N]
  have hs1q : (s : ℚ) * s ≤ n * m * 4 ^ k := by rw [← hNq]; exact_mod_cast hs1
  have hs2q : (n : ℚ) * m * 4 ^ k < (s + 1) * (s + 1) := by rw [← hNq]; exact_mod_cast hs2
  have hs3q : (2 : ℚ) ^ k ≤ s := by exact_mod_cast hs3
  have h4 : (4 : ℚ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  have hm4 : (0 : ℚ) < m * m * 4 ^ k := by positivity
  refine ⟨by rw [hr]; positivity, ?_, ?_⟩
  · have e1 : ((s : ℚ) / (m * 2 ^ k)) ^ 2 = (s * s) / (m * m * 4 ^ k) := by
      rw [h4]; field_simp
    have e2 : (n : ℚ) / m = (n * m * 4 ^ k) / (m * m * 4 ^ k) := by
      field_simp
    rw [hr, hγnm, e1, e2]
    exact div_le_div_of_nonneg_right hs1q hm4.le
  · have e3 : ((s : ℚ) / (m * 2 ^ k)) ^ 2 * (1 + 1 / 2 ^ k) ^ 2 =
        (s * (2 ^ k + 1)) ^ 2 / (m * m * 4 ^ k * 4 ^ k) := by
      rw [h4]; field_simp
    have e4 : (n : ℚ) / m = (n * m * 4 ^ k * 4 ^ k) / (m * m * 4 ^ k * 4 ^ k) := by
      field_simp
    rw [hr, hγnm, e3, e4]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h5 : ((s : ℚ) + 1) * 2 ^ k ≤ s * (2 ^ k + 1) := by nlinarith
    have h6 : (((s : ℚ) + 1) * 2 ^ k) ^ 2 ≤ (s * (2 ^ k + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h5 2
    have h7 : (n : ℚ) * m * 4 ^ k * 4 ^ k ≤ (s + 1) * (s + 1) * 4 ^ k :=
      mul_le_mul_of_nonneg_right hs2q.le (by positivity)
    rw [h4] at h7 ⊢
    nlinarith

/-! ### Rounding to the grid -/

theorem floor_div_pow_le (x : ℚ) (p : ℕ) : ((⌊x * 2 ^ p⌋ : ℤ) : ℝ) / 2 ^ p ≤ (x : ℝ) := by
  have h := Int.floor_le (x * 2 ^ p)
  have h' : ((⌊x * 2 ^ p⌋ : ℤ) : ℝ) ≤ (x : ℝ) * 2 ^ p := by exact_mod_cast h
  rw [div_le_iff₀ (by positivity)]
  exact h'

theorem lt_floor_div_pow (x : ℚ) (p : ℕ) :
    (x : ℝ) - 1 / 2 ^ p < ((⌊x * 2 ^ p⌋ : ℤ) : ℝ) / 2 ^ p := by
  have h := Int.lt_floor_add_one (x * 2 ^ p)
  have h' : (x : ℝ) * 2 ^ p < ((⌊x * 2 ^ p⌋ : ℤ) : ℝ) + 1 := by exact_mod_cast h
  rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ (by positivity)]
  exact h'

theorem abs_floor_div_pow_sub_le (x : ℚ) (p : ℕ) :
    |((⌊x * 2 ^ p⌋ : ℤ) : ℝ) / 2 ^ p - (x : ℝ)| ≤ 1 / 2 ^ p := by
  rw [abs_le]
  constructor <;> linarith [floor_div_pow_le x p, lt_floor_div_pow x p]

/-- The rounded center coordinate. -/
theorem cR_newCenter {d p : ℕ} (z : List ℤ) (w : List ℚ) (r : ℚ) (i : Fin d) :
    cR d p (newCenter d p z w r) i =
      ((⌊((z.getD i 0 : ℚ) / 2 ^ p - shift d * w.getD i 0 / r) * 2 ^ p⌋ : ℤ) : ℝ) / 2 ^ p := by
  simp only [cR, newCenter, getD_map_range _ _ _ i.isLt, toGrid, movedCoord]

/-- The rounded matrix entry. -/
theorem AR_newMat {d p : ℕ} (M : List (List ℤ)) (w : List ℚ) (γ : ℚ) (i j : Fin d) :
    AR d p (newMat d p M w γ) i j =
      ((⌊infl d * cutK d * ((entry M i j : ℚ) / 2 ^ p - cutB d * (w.getD i 0 * w.getD j 0) / γ) *
        2 ^ p⌋ : ℤ) : ℝ) / 2 ^ p + if i = j then 2 * (d : ℝ) / 2 ^ p else 0 := by
  simp only [AR_apply, entry, newMat, getD_map_range _ _ _ i.isLt, getD_map_range _ _ _ j.isLt,
    toGrid, cutEntry, diagGrid, Fin.val_inj]
  split_ifs <;> push_cast <;> ring

theorem isSymm_AR_newMat {d p : ℕ} {M : List (List ℤ)} (hM : (AR d p M).IsSymm) (w : List ℚ)
    (γ : ℚ) : (AR d p (newMat d p M w γ)).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  have h : (entry M j i : ℝ) = entry M i j := by
    have := congrFun (congrFun hM.eq i) j
    simp only [transpose_apply, AR_apply] at this
    field_simp at this
    exact this
  have h' : (entry M j i : ℚ) = entry M i j := by exact_mod_cast h
  rw [AR_newMat, AR_newMat, h', mul_comm (w.getD j 0)]
  simp only [eq_comm (a := i)]

/-! ### The initial state -/

theorem cR_init (d : ℕ) (R ρ : ℚ) : cR d (gridExp d ρ) (init d R ρ).1 = 0 := by
  funext i
  simp [cR, init]

theorem AR_init (d : ℕ) (R ρ : ℚ) :
    AR d (gridExp d ρ) (init d R ρ).2.1 = (4 : ℝ) ^ radExp R • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext i j
  simp only [AR_apply, entry, init, getD_map_range _ _ _ i.isLt, getD_map_range _ _ _ j.isLt,
    Fin.val_inj, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs
  · push_cast
    rw [pow_add, pow_mul]
    field_simp
    norm_num
  · simp

end Background.Ellipsoid.Impl
