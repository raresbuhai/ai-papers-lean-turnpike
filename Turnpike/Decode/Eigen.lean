module

public import Turnpike.Decode.Eval

/-!
# The multiplication matrix and its characteristic polynomial

Let `βs` be a point at which every reduction is exact: the reduction `red μ` of each monomial
`t^μ` of degree `s + 1` takes the value of `t^μ` at `βs` (`HR` below; this holds at the coordinates
of `b_P`, by `Turnpike.Decode.Impl.sum_red`). Then the row vector `v = (t^β(βs))_β` of the values of
the monomials of degree at most `s` is a left eigenvector of the multiplication matrix `mMat`, with
eigenvalue `λ(βs) = lam0 + ∑_l lamCoef_l βs_l`: the column of `mMat` at `t^β` is that of
`λ(t) t^β` after the reductions (`sum_tcol`, `vecMul_mMat`). Since `v` has the entry `1` at the
constant monomial, `λ(βs)` is a root of the characteristic polynomial (`eval_charpoly_lam`).

The coefficients of the characteristic polynomial are the unique solution of the Vandermonde system
of its values at `0, …, N` (`charCoefs`), so `hornerEval (charCoefs N M)` is the characteristic
polynomial (`hornerEval_charCoefs`), whose leading coefficient `1` is listed
(`exists_ne_zero_charCoefs`).
-/

@[expose] public section

open Background

namespace Turnpike.Decode.Impl

open Turnpike Polynomial Matrix

/-! ### Sums over lists -/

theorem sum_range_getD {α M : Type*} [AddCommMonoid M] (l : List α) (x : α) (f : α → M) :
    ∑ a ∈ Finset.range l.length, f (l.getD a x) = (l.map f).sum := by
  rw [← Fin.sum_univ_fun_getElem, ← Fin.sum_univ_eq_sum_range (fun a ↦ f (l.getD a x))]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [List.getD_eq_getElem _ _ a.isLt]

theorem sum_list_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ l ∈ Finset.range n, f l := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

theorem getD_map_range {β : Type*} (n : ℕ) (f : ℕ → β) (x : β) {a : ℕ} (ha : a < n) :
    ((List.range n).map f).getD a x = f a := by
  rw [List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_map, List.getElem_range]

/-- `hornerEval` is the evaluation of the polynomial with the listed coefficients. -/
theorem hornerEval_eq (fs : List ℚ) (x : ℚ) :
    hornerEval fs x = ∑ j ∈ Finset.range fs.length, fs.getD j 0 * x ^ j := by
  induction fs with
  | nil => rfl
  | cons c fs ih =>
    rw [hornerEval, List.foldr_cons, ← hornerEval, ih, List.length_cons, Finset.sum_range_succ',
      Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### The eigenvector -/

variable {d s : ℕ} {D : List ℕ} {W : List (List (ℕ × ℚ))} (βs : Fin d → ℚ)

/-- The reductions are exact at `βs`. -/
def RedExact (d s : ℕ) (D : List ℕ) (W : List (List (ℕ × ℚ))) (βs : Fin d → ℚ) : Prop :=
  ∀ μ ∈ monos d (s + 1), ∑ a ∈ Finset.range (monos d s).length,
    (red d s D W μ).getD a 0 * monoEval d ((monos d s).getD a []) βs = monoEval d μ βs

theorem sum_indicator_monos {γ : List ℕ} (hγ : γ ∈ monos d s) :
    ∑ a ∈ Finset.range (monos d s).length,
      (if (monos d s).getD a [] = γ then (1 : ℚ) else 0) * monoEval d ((monos d s).getD a []) βs =
        monoEval d γ βs := by
  rw [sum_range_getD (monos d s) [] fun β ↦
    (if β = γ then (1 : ℚ) else 0) * monoEval d β βs]
  have : (fun β ↦ (if β = γ then (1 : ℚ) else 0) * monoEval d β βs) =
      fun β ↦ if γ = β then monoEval d β βs else 0 := by
    funext β
    by_cases h : β = γ
    · simp [h]
    · simp [h, Ne.symm h]
  rw [this, sum_map_ite_of_nodup (nodup_monos d s) hγ]

/-- The column of multiplication by `t_l` at `t^β` evaluates to `βs_l t^β(βs)`. -/
theorem sum_tcol (hR : RedExact d s D W βs) {β : List ℕ} (hβ : β ∈ monos d s) {l : ℕ}
    (hl : l < d) :
    ∑ a ∈ Finset.range (monos d s).length,
      (tcol d s D W β l).getD a 0 * monoEval d ((monos d s).getD a []) βs =
        βs ⟨l, hl⟩ * monoEval d β βs := by
  have hβ' := mem_monos.1 hβ
  have hlen : β.length = (unitVec d l).length := by rw [hβ'.1, length_unitVec]
  have hsum : (incr d β l).sum = β.sum + 1 := by rw [incr, sum_tAdd hlen, sum_unitVec hl]
  have hilen : (incr d β l).length = d := length_tAdd hβ'.1 (length_unitVec d l)
  rw [← monoEval_incr βs hβ'.1 hl]
  unfold tcol
  split_ifs with hs
  · rw [← sum_indicator_monos βs hs]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    congr 1
    rw [List.getD_eq_getElem _ _ (by simpa using Finset.mem_range.1 ha), List.getElem_map,
      List.getD_eq_getElem _ _ (Finset.mem_range.1 ha)]
  · have : ¬ (incr d β l).sum ≤ s := fun h ↦ hs (mem_monos.2 ⟨hilen, h⟩)
    exact hR _ (mem_monos.2 ⟨hilen, by omega⟩)

/-- The eigenvalue `λ(βs)`. -/
def lamAt (d : ℕ) (D : List ℕ) (W : List (List (ℕ × ℚ))) (βs : Fin d → ℚ) : ℚ :=
  lam0 D W + ∑ l : Fin d, lamCoef D W l * βs l

theorem getD_mMat {a b : ℕ} (ha : a < (monos d s).length) (hb : b < (monos d s).length) :
    ((mMat d s D W).getD a []).getD b 0 = (if a = b then lam0 D W else 0) +
      ∑ l ∈ Finset.range d, lamCoef D W l * (tcol d s D W ((monos d s).getD b []) l).getD a 0 := by
  have hcd : (colsData d s D W).getD b [] =
      (List.range d).map (tcol d s D W ((monos d s).getD b [])) := by
    rw [colsData, List.getD_eq_getElem _ _ (by simpa using hb), List.getElem_map,
      List.getD_eq_getElem _ _ hb]
  rw [mMat, mMatOf, getD_map_range _ _ _ ha, getD_map_range _ _ _ hb, sum_list_range, hcd]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.1 hl
  rw [getD_map_range _ _ _ hl', getD_map_range _ _ _ hl']

/-- `λ(βs)` is a root of the characteristic polynomial of the multiplication matrix. -/
theorem eval_charpoly_lam (hR : RedExact d s D W βs) :
    ((matOf (monos d s).length (monos d s).length (mMat d s D W)).charpoly).eval
      (lamAt d D W βs) = 0 := by
  set N := (monos d s).length
  set v : Fin N → ℚ := fun a ↦ monoEval d ((monos d s).getD a []) βs
  have hcol : ∀ b : Fin N, ∑ a : Fin N, v a * matOf N N (mMat d s D W) a b =
      lamAt d D W βs * v b := by
    intro b
    have hb' := b.isLt
    have hmem : (monos d s).getD b [] ∈ monos d s := by
      rw [List.getD_eq_getElem _ _ hb']
      exact List.getElem_mem _
    simp only [matOf, v]
    rw [Fin.sum_univ_eq_sum_range (fun a ↦ monoEval d ((monos d s).getD a []) βs *
      ((mMat d s D W).getD a []).getD b 0) N]
    rw [Finset.sum_congr rfl fun a ha ↦ by
      rw [getD_mMat (Finset.mem_range.1 ha) hb']]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∑ a ∈ Finset.range N, monoEval d ((monos d s).getD a []) βs *
        (if a = (b : ℕ) then lam0 D W else 0) =
          lam0 D W * monoEval d ((monos d s).getD b []) βs := by
      rw [Finset.sum_eq_single (b : ℕ)]
      · simp [mul_comm]
      · intro a _ hab
        simp [hab]
      · intro h
        exact absurd (Finset.mem_range.2 hb') h
    have h2 : ∀ l ∈ Finset.range d, ∑ a ∈ Finset.range N, monoEval d ((monos d s).getD a []) βs *
        (lamCoef D W l * (tcol d s D W ((monos d s).getD b []) l).getD a 0) =
          lamCoef D W l * (if h : l < d then βs ⟨l, h⟩ else 0) *
            monoEval d ((monos d s).getD b []) βs := by
      intro l hl
      have hl' := Finset.mem_range.1 hl
      rw [dite_eq_left hl', mul_assoc, ← sum_tcol βs hR hmem hl', Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [h1, Finset.sum_congr rfl h2, lamAt, add_mul, Finset.sum_mul,
      ← Fin.sum_univ_eq_sum_range (fun l ↦ lamCoef D W l * (if h : l < d then βs ⟨l, h⟩ else 0) *
        monoEval d ((monos d s).getD b []) βs) d]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [l.isLt]
  have hv : v ≠ 0 := by
    have hz : zeroVec d ∈ monos d s := mem_monos.2 ⟨length_zeroVec d, by rw [sum_zeroVec]; omega⟩
    obtain ⟨a, ha, hza⟩ := List.getElem_of_mem hz
    intro h0
    have := congrFun h0 ⟨a, ha⟩
    simp only [v, Pi.zero_apply, List.getD_eq_getElem _ _ ha, hza, monoEval, getD_zeroVec,
      pow_zero, Finset.prod_const_one] at this
    exact one_ne_zero this
  rw [eval_charpoly, ← exists_vecMul_eq_zero_iff]
  refine ⟨v, hv, funext fun b ↦ ?_⟩
  rw [vecMul_sub, Pi.sub_apply, scalar_apply, vecMul_diagonal, Pi.zero_apply]
  have := hcol b
  simp only [vecMul, dotProduct] at this ⊢
  rw [this]
  ring

/-! ### The characteristic polynomial from its values -/

theorem matOf_shiftMat (N : ℕ) (M : QMat) (k : ℚ) :
    matOf N N (shiftMat N M k) = scalar (Fin N) k - matOf N N M := by
  ext a b
  rw [Matrix.sub_apply, scalar_apply, diagonal_apply]
  simp only [matOf, shiftMat]
  rw [getD_map_range _ _ _ a.isLt, getD_map_range _ _ _ b.isLt]
  simp [Fin.ext_iff]

theorem solves_vand (N : ℕ) (M : QMat) :
    LinAlg.Solves (N + 1) (N + 1) (vand N) (charVals N M)
      (fun j ↦ (matOf N N M).charpoly.coeff j) := by
  funext k
  simp only [mulVec, dotProduct, Matrix.map_apply, matOf, vecOf, vand, charVals, Rat.cast_id]
  rw [getD_map_range _ _ _ k.isLt, getD_map_range _ _ _ k.isLt, LinAlg.det, matOf_shiftMat,
    ← eval_charpoly, eval_eq_sum_range' (n := N + 1)
      (by rw [charpoly_natDegree_eq_dim, Fintype.card_fin]; omega),
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [getD_map_range _ _ _ j.isLt, mul_comm]

theorem det_matOf_vand (N : ℕ) : (matOf (N + 1) (N + 1) (vand N)).det ≠ 0 := by
  have : matOf (N + 1) (N + 1) (vand N) = vandermonde fun k : Fin (N + 1) ↦ ((k : ℕ) : ℚ) := by
    ext k j
    rw [vandermonde_apply, matOf, vand, getD_map_range _ _ _ k.isLt,
      getD_map_range _ _ _ j.isLt]
  rw [this, det_vandermonde_ne_zero_iff]
  intro a b h
  exact Fin.ext (Nat.cast_injective h)

/-- `charCoefs` lists the coefficients of the characteristic polynomial. -/
theorem charCoefs_spec (N : ℕ) (M : QMat) : (charCoefs N M).length = N + 1 ∧
    ∀ j < N + 1, (charCoefs N M).getD j 0 = (matOf N N M).charpoly.coeff j := by
  cases h : LinAlg.chart (N + 1) (N + 1) (vand N) (charVals N M) with
  | none => exact absurd (solves_vand N M) (LinAlg.chart_none h ℚ _)
  | some c =>
    obtain ⟨x₀, dirs, free⟩ := c
    have hcc : charCoefs N M = x₀ := by rw [charCoefs, h]
    obtain ⟨hlen, -, -, -, -, -, -, hsol⟩ := LinAlg.chart_some h
    have hx := (hsol ℚ (fun i ↦ ((vecOf (N + 1) x₀ i : ℚ) : ℚ))).2 ⟨fun _ ↦ 0, by simp⟩
    have hc := solves_vand N M
    simp only [LinAlg.Solves, Rat.cast_id] at hx hc
    have hzero : matOf (N + 1) (N + 1) (vand N) *ᵥ
        ((fun i ↦ vecOf (N + 1) x₀ i) - fun j : Fin (N + 1) ↦ (matOf N N M).charpoly.coeff j) =
          0 := by
      have hmap : (matOf (N + 1) (N + 1) (vand N)).map (fun q : ℚ ↦ q) =
          matOf (N + 1) (N + 1) (vand N) := by ext; rfl
      rw [hmap] at hx hc
      rw [mulVec_sub, hx, hc, sub_self]
    have := eq_zero_of_mulVec_eq_zero (det_matOf_vand N) hzero
    refine ⟨hcc ▸ hlen, fun j hj ↦ ?_⟩
    have := congrFun this ⟨j, hj⟩
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero, vecOf] at this
    rw [hcc, this]

theorem hornerEval_charCoefs (N : ℕ) (M : QMat) (x : ℚ) :
    hornerEval (charCoefs N M) x = ((matOf N N M).charpoly).eval x := by
  obtain ⟨hlen, hco⟩ := charCoefs_spec N M
  rw [hornerEval_eq, hlen, eval_eq_sum_range' (n := N + 1) (by
    rw [charpoly_natDegree_eq_dim, Fintype.card_fin]; omega)]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [hco j (Finset.mem_range.1 hj)]

theorem exists_ne_zero_charCoefs (N : ℕ) (M : QMat) : ∃ c ∈ charCoefs N M, c ≠ 0 := by
  obtain ⟨hlen, hco⟩ := charCoefs_spec N M
  refine ⟨(charCoefs N M).getD N 0, ?_, ?_⟩
  · rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  · rw [hco N (by omega)]
    have hm := charpoly_monic (matOf N N M)
    rw [Monic, leadingCoeff, charpoly_natDegree_eq_dim, Fintype.card_fin] at hm
    rw [hm]
    exact one_ne_zero

end Turnpike.Decode.Impl
