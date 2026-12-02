module

public import Turnpike.Restrict.Oracles
public import Turnpike.Restrict.Separation
public import Turnpike.Restrict.Lattice
public import Turnpike.Restrict.Consts
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# One round of the restriction

The invariant of the loop (`Inv`): the current basis has at most `m` linearly independent vectors,
and every integral `v` with `v vᵀ ∈ 𝒜` (`Req`) is an integer combination of them. Under it:

* if the primal chart is empty, no `v` has `v vᵀ ∈ 𝒜` (`no_req_of_chart_none`);
* a point of the primal search is an answer with the properties of Proposition 5.1
  (`primal_answer`);
* if the primal search fails, the dual search succeeds (`dual_exists`): the separation theorem
  gives a separator `Y`, the dual chart exists, and the mixture `(1 - γ) Y + (γ / d) Π` is the
  center of a ball in the dual set.
-/

@[expose] public section

open Background

namespace Turnpike.Restrict

open Matrix

variable {m T₀ : ℕ} {eqs : MatSys}

/-- The integral `v` with `v vᵀ ∈ 𝒜`. -/
def Req (m T₀ : ℕ) (eqs : MatSys) (v : Fin m → ℤ) : Prop :=
  InAff m T₀ eqs (vecMulVec (fun i ↦ (v i : ℚ)) (fun i ↦ (v i : ℚ)))

/-- **The invariant of the loop.** -/
structure Inv (m T₀ : ℕ) (eqs : MatSys) (D : ZMat) : Prop where
  len : D.length ≤ m
  indep : LinearIndependent ℚ (cols m D)
  cover : ∀ v, Req m T₀ eqs v →
    ∃ z : Fin D.length → ℤ, (fun i ↦ (v i : ℚ)) = bmat m D *ᵥ fun k ↦ (z k : ℚ)

theorem bmat_injective {D : ZMat} (hD : LinearIndependent ℚ (cols m D)) (y : Fin D.length → ℚ)
    (hy : bmat m D *ᵥ y = 0) : y = 0 := by
  rw [bmat_mulVec] at hy
  funext k
  exact Fintype.linearIndependent_iff.1 hD y hy k

/-! ### The primal system under the invariant -/

theorem map_cast_id {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℚ) : M.map (Rat.cast : ℚ → ℚ) = M := by
  funext i j; simp

/-- A required `v` gives a solution `v vᵀ` of the primal system. -/
theorem req_solves {D : ZMat} (hinv : Inv m T₀ eqs D) {v : Fin m → ℤ} (hv : Req m T₀ eqs v) :
    ∀ q ∈ primalSys m T₀ eqs (proj m D),
      rowVal q.1 (flatOf (vecMulVec (fun i ↦ (v i : ℚ)) (fun i ↦ (v i : ℚ)))) = q.2 := by
  obtain ⟨z, hz⟩ := hinv.cover v hv
  have hA := isUnit_det_gram hinv.indep
  refine (primalSys_iff (K := ℚ) _ _).2 ⟨by rw [unflat_flatOf]; exact hv, ?_⟩
  rw [unflat_flatOf, map_cast_id, matOf_proj hinv.indep, mul_vecMulVec, hz,
    projMat_mulVec_of_mem _ hA]

/-- **No chart, no answer.** -/
theorem no_req_of_chart_none {D : ZMat} (hinv : Inv m T₀ eqs D)
    (h : solveSys m (primalSys m T₀ eqs (proj m D)) = none) (v : Fin m → ℤ) :
    ¬ Req m T₀ eqs v :=
  fun hv ↦ solveSys_none h _ (req_solves hinv hv)

/-- The chart matrices of the primal system are in `𝒜` and supported. -/
theorem primal_chartMat {D : ZMat} (hinv : Inv m T₀ eqs D) {x₀ : QVec} {dirs : List QVec}
    {free : List ℕ} (hch : solveSys m (primalSys m T₀ eqs (proj m D)) = some (x₀, dirs, free))
    (K : Type) [Field K] [CharZero K] (t : Fin dirs.length → K) :
    InAff m T₀ eqs (chartMat m x₀ dirs t) ∧
      (projMat (bmat m D)).map (Rat.cast : ℚ → K) * chartMat m x₀ dirs t =
        chartMat m x₀ dirs t := by
  have := (primalSys_iff (K := K) (proj m D) _).1 (solveSys_chartMat hch t)
  rwa [unflat_flatOf, matOf_proj hinv.indep] at this

theorem chartMat_zero {K : Type} [Field K] [CharZero K] (m : ℕ) (x₀ : QVec) (dirs : List QVec) :
    chartMat (K := K) m x₀ dirs 0 = dirM m x₀ := by
  simp [chartMat]

theorem chartMat_single {K : Type} [Field K] [CharZero K] (m : ℕ) (x₀ : QVec) (dirs : List QVec)
    (l : Fin dirs.length) :
    chartMat (K := K) m x₀ dirs (Pi.single l 1) - chartMat m x₀ dirs 0 = dirM m dirs[l] := by
  rw [chartMat_zero, chartMat, add_sub_cancel_left,
    Finset.sum_eq_single l (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, zero_smul]) (by simp),
    Pi.single_eq_same, one_smul]

/-- The base point and the directions of the primal chart. -/
theorem primal_dirs {D : ZMat} (hinv : Inv m T₀ eqs D) {x₀ : QVec} {dirs : List QVec}
    {free : List ℕ} (hch : solveSys m (primalSys m T₀ eqs (proj m D)) = some (x₀, dirs, free))
    (K : Type) [Field K] [CharZero K] :
    ((dirM (K := K) m x₀)ᵀ = dirM m x₀ ∧
      (projMat (bmat m D)).map (Rat.cast : ℚ → K) * dirM m x₀ = dirM m x₀ ∧
      (dirM (K := K) m x₀).trace = T₀) ∧
    ∀ l : Fin dirs.length, (dirM (K := K) m dirs[l])ᵀ = dirM m dirs[l] ∧
      (projMat (bmat m D)).map (Rat.cast : ℚ → K) * dirM m dirs[l] = dirM m dirs[l] ∧
      (dirM (K := K) m dirs[l]).trace = 0 := by
  have h0 := primal_chartMat hinv hch K 0
  rw [chartMat_zero] at h0
  refine ⟨⟨h0.1.1, h0.2, h0.1.2.1⟩, fun l ↦ ?_⟩
  have h1 := primal_chartMat hinv hch K (Pi.single l 1)
  have h2 := primal_chartMat hinv hch K 0
  rw [← chartMat_single]
  exact ⟨by rw [transpose_sub, h1.1.1, h2.1.1], by rw [Matrix.mul_sub, h1.2, h2.2],
    by rw [trace_sub, h1.1.2.1, h2.1.2.1, sub_self]⟩

/-! ### A primal point is an answer -/

/-- **The answer of a successful primal search.** -/
theorem primal_answer {D : ZMat} (hinv : Inv m T₀ eqs D) {x₀ : QVec} {dirs : List QVec}
    {free : List ℕ} (hch : solveSys m (primalSys m T₀ eqs (proj m D)) = some (x₀, dirs, free))
    {c : QVec} (hc : primalPoint m T₀ (proj m D) (x₀, dirs, free) = some c) :
    InAff m T₀ eqs (matOf m m (ptM m x₀ dirs c)) ∧
      (∀ x : Fin m → ℚ, (∀ w ∈ D, ∑ i, ((intVecOf m w i : ℤ) : ℚ) * x i = 0) →
        matOf m m (ptM m x₀ dirs c) *ᵥ x = 0) ∧
      (∀ x ∈ Submodule.span ℚ (Set.range (cols m D)), x ≠ 0 →
        0 < x ⬝ᵥ (matOf m m (ptM m x₀ dirs c) *ᵥ x)) := by
  have hA := isUnit_det_gram hinv.indep
  set B := bmat m D
  set PB := projMat B
  obtain ⟨-, hO⟩ := Ellipsoid.ellipsoid_some hc
  have hG := primal_chartMat hinv hch ℚ fun l ↦ atv c l
  rw [map_cast_id] at hG
  rw [matOf_ptM]
  set G := chartMat (K := ℚ) m x₀ dirs fun l ↦ atv c l
  -- the oracle accepted: `G - a Π ⪰ 0`
  have hpsd : ∀ x, 0 ≤ x ⬝ᵥ ((G - aC m T₀ • PB) *ᵥ x) := by
    unfold primalOracle at hO
    cases hu : LinAlg.psdTest m (tab m m fun i j ↦ pt x₀ dirs c (m * i + j) -
        aC m T₀ * ent (proj m D) i j) with
    | some u =>
      rw [hu] at hO
      simp only [Option.elim, cutOr] at hO
      split_ifs at hO
    | none =>
      have hsymm : (matOf m m (tab m m fun i j ↦ pt x₀ dirs c (m * i + j) -
          aC m T₀ * ent (proj m D) i j)).IsSymm := by
        rw [matOf_primalTest, matOf_proj hinv.indep]
        change (G - aC m T₀ • PB)ᵀ = _
        rw [transpose_sub, transpose_smul, hG.1.1, projMat_transpose]
      have := LinAlg.psdTest_none hsymm hu
      rw [matOf_primalTest, matOf_proj hinv.indep, posSemidef_iff_dotProduct_mulVec] at this
      intro x
      simpa using this.2 x
  refine ⟨hG.1, fun x hx ↦ ?_, fun x hx hx0 ↦ ?_⟩
  · have hperp : Bᵀ *ᵥ x = 0 := by
      funext k
      have := hx D[k] (List.getElem_mem _)
      simpa [mulVec, dotProduct, B, bmat, cols, transpose_apply] using this
    have hGP : G * PB = G := mul_proj_of_supported (projMat_transpose B) hG.1.1 hG.2
    rw [← hGP, ← mulVec_mulVec, projMat_mulVec_of_perp B x hperp, mulVec_zero]
  · obtain ⟨y, rfl⟩ : ∃ y : Fin D.length → ℚ, bmat m D *ᵥ y = x := by
      obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hx
      exact ⟨y, by rw [bmat_mulVec, hy]⟩
    have h1 := hpsd (B *ᵥ y)
    rw [quad_sub, quad_smul, projMat_mulVec_of_mem B hA] at h1
    have h2 : 0 < (B *ᵥ y) ⬝ᵥ (B *ᵥ y) := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hx0
      have := Finset.single_le_sum (f := fun k ↦ (B *ᵥ y) k * (B *ᵥ y) k)
        (fun k _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
      have : 0 < (B *ᵥ y) i * (B *ᵥ y) i := mul_self_pos.2 hi
      simp only [dotProduct]
      linarith
    have := aC_pos (m := m) (T₀ := T₀)
    nlinarith

/-! ### The dual search succeeds -/

/-- The base point and the directions of the dual chart. -/
theorem dual_dirs {D : ZMat} (hinv : Inv m T₀ eqs D) {pdirs : List QVec} {y₀ : QVec}
    {dirs : List QVec} {free : List ℕ}
    (hch : solveSys m (dualSys m (proj m D) pdirs) = some (y₀, dirs, free))
    (K : Type) [Field K] [CharZero K] (l : Fin dirs.length) :
    (dirM (K := K) m dirs[l])ᵀ = dirM m dirs[l] ∧
      (projMat (bmat m D)).map (Rat.cast : ℚ → K) * dirM m dirs[l] = dirM m dirs[l] := by
  have h1 := (dualSys_iff (K := K) (proj m D) pdirs _).1 (solveSys_chartMat hch (Pi.single l 1))
  have h2 := (dualSys_iff (K := K) (proj m D) pdirs _).1 (solveSys_chartMat hch 0)
  rw [unflat_flatOf, matOf_proj hinv.indep] at h1 h2
  rw [← chartMat_single]
  exact ⟨by rw [transpose_sub, h1.1.1, h2.1.1], by rw [Matrix.mul_sub, h1.1.2, h2.1.2]⟩

theorem cast_chartK (m : ℕ) (dirs : List QVec) :
    (((chartK m dirs - 1 : ℚ)) : ℝ) =
      ∑ l : Fin dirs.length, ∑ i, ∑ j, |dirM (K := ℝ) m dirs[l] i j| := by
  rw [chartK, add_sub_cancel_left, sumR_eq, Rat.cast_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [l1_eq, dirM_getD, Rat.cast_sum]
  simp only [Rat.cast_sum, Rat.cast_abs, dirM_apply, Rat.cast_id]

theorem one_le_chartK (m : ℕ) (dirs : List QVec) : 1 ≤ chartK m dirs := by
  rw [chartK, le_add_iff_nonneg_right, sumR_eq]
  exact Finset.sum_nonneg fun l _ ↦ by
    rw [l1, sumR_eq]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- **If the primal search fails, the dual search succeeds.** -/
theorem dual_exists (hT₀ : 0 < T₀) {D : ZMat} (hinv : Inv m T₀ eqs D) {x₀ : QVec}
    {dirs : List QVec} {free : List ℕ}
    (hch : solveSys m (primalSys m T₀ eqs (proj m D)) = some (x₀, dirs, free))
    (hp : primalPoint m T₀ (proj m D) (x₀, dirs, free) = none) :
    0 < D.length ∧ ∃ y₀ ydirs yfree c,
      solveSys m (dualSys m (proj m D) dirs) = some (y₀, ydirs, yfree) ∧
        dualPoint m T₀ D.length x₀ (y₀, ydirs, yfree) = some c := by
  classical
  have hA := isUnit_det_gram hinv.indep
  have hPm : matOf m m (proj m D) = projMat (bmat m D) := matOf_proj hinv.indep
  obtain ⟨hPRs, hPRP, hPRtr⟩ := projMat_map_props (bmat m D) hA ℝ
  obtain ⟨⟨hG₀s, hG₀P, hG₀tr⟩, hdirs⟩ := primal_dirs hinv hch ℝ
  set PR : Matrix (Fin m) (Fin m) ℝ := (projMat (bmat m D)).map (Rat.cast : ℚ → ℝ) with hPR
  set G₀ : Matrix (Fin m) (Fin m) ℝ := dirM m x₀ with hG₀
  set A : Fin dirs.length → Matrix (Fin m) (Fin m) ℝ := fun l ↦ dirM m dirs[l] with hAdef
  have hAs : ∀ l, (A l)ᵀ = A l := fun l ↦ (hdirs l).1
  have hAP : ∀ l, PR * A l = A l := fun l ↦ (hdirs l).2.1
  have hAtr : ∀ l, (A l).trace = 0 := fun l ↦ (hdirs l).2.2
  -- the dimension is positive
  have hd : 0 < D.length := by
    rcases Nat.eq_zero_or_pos D.length with h0 | h0
    · exfalso
      have : IsEmpty (Fin D.length) := by rw [h0]; infer_instance
      have hP0 : PR = 0 := by
        funext i j
        simp [PR, projMat, Matrix.mul_apply]
      have : G₀ = 0 := by rw [← hG₀P, hP0, Matrix.zero_mul]
      rw [this, trace_zero] at hG₀tr
      have : (T₀ : ℝ) ≠ 0 := by exact_mod_cast hT₀.ne'
      exact this hG₀tr.symm
    · exact h0
  refine ⟨hd, ?_⟩
  -- the primal search failed: no matrix of the chart is above `2 a Π`
  have ha : 0 < aC m T₀ := aC_pos
  have hK1 := one_le_chartK m dirs
  have hρ : 0 < aC m T₀ / (2 * chartK m dirs) := div_pos ha (by linarith)
  have hρA : ((aC m T₀ / (2 * chartK m dirs) : ℚ) : ℝ) * (∑ l, ∑ i, ∑ j, |A l i j|) ≤
      aC m T₀ := by
    rw [← cast_chartK]
    have : aC m T₀ / (2 * chartK m dirs) * (chartK m dirs - 1) ≤ aC m T₀ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    exact_mod_cast this
  have hPq : (matOf m m (proj m D))ᵀ = matOf m m (proj m D) := by
    rw [hPm]; exact projMat_transpose (bmat m D)
  have hno : ∀ τ : Fin dirs.length → ℝ,
      ¬ ∀ x, (2 * (aC m T₀ : ℝ)) * (x ⬝ᵥ (PR *ᵥ x)) ≤ x ⬝ᵥ ((G₀ + ∑ l, τ l • A l) *ᵥ x) := by
    intro τ hτ
    have hball := ball_subset_primal (G₀ := G₀) hPRs hPRP hAs hAP hρA τ hτ
    have hout := primalSet_subset (a := (aC m T₀ : ℝ)) hch (by rw [hPm]; exact hPRs)
      (by rw [hPm]; exact hPRP) (by exact_mod_cast ha.le)
    have hval := valid_primalOracle hPq hch (aC m T₀)
    have := Ellipsoid.ellipsoid_none (d := dirs.length)
      (O := primalOracle m (aC m T₀) (proj m D) x₀ dirs)
      (R := dirs.length * (T₀ : ℚ) + 1) hρ hout hval hp (WithLp.toLp 2 τ)
    apply this
    rw [hPm]
    exact hball
  -- the separator
  obtain ⟨Ys, hYss, hYsP, hYspsd, hYsA, hYstr, hYsG⟩ :=
    exists_separator (c := 2 * (aC m T₀ : ℝ)) (by positivity) hPRs hPRP hG₀s hG₀P hAs hAP hno
  have horth : ∀ (Y : Matrix (Fin m) (Fin m) ℝ), (∀ l, frob Y (A l) = 0) →
      ∀ v ∈ dirs, rowVal v (flatOf Y) = 0 := by
    intro Y hY v hv
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hv
    rw [rowVal_eq_frob, unflat_flatOf, frob_comm]
    exact hY ⟨l, hl⟩
  have hYsdual : ∀ q ∈ dualSys m (proj m D) dirs, rowVal q.1 (flatOf Ys) = q.2 :=
    (dualSys_iff (K := ℝ) (proj m D) dirs _).2
      ⟨⟨by rw [unflat_flatOf]; exact hYss, by rw [unflat_flatOf, hPm]; exact hYsP⟩,
        by rw [unflat_flatOf]; exact hYstr, horth Ys hYsA⟩
  cases hdch : solveSys m (dualSys m (proj m D) dirs) with
  | none => exact absurd hYsdual (solveSys_none hdch _)
  | some dch =>
  obtain ⟨y₀, ydirs, yfree⟩ := dch
  -- the mixture `(1 - γ) Y + (γ / d) Π`
  have hγ0 : 0 < gammaC m T₀ := gammaC_pos
  have hγ1 : gammaC m T₀ ≤ 1 := gammaC_le_one
  have hdR : (0 : ℝ) < D.length := by exact_mod_cast hd
  set Ymix : Matrix (Fin m) (Fin m) ℝ :=
    (1 - (gammaC m T₀ : ℝ)) • Ys + ((gammaC m T₀ : ℝ) / D.length) • PR with hYmix
  have hmixs : Ymixᵀ = Ymix := by
    rw [hYmix, transpose_add, transpose_smul, transpose_smul, hYss, hPRs]
  have hmixP : PR * Ymix = Ymix := by
    rw [hYmix, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hYsP, hPRP]
  have hmixtr : Ymix.trace = 1 := by
    rw [hYmix, trace_add, trace_smul, trace_smul, hYstr, hPRtr, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have hmixA : ∀ l, frob Ymix (A l) = 0 := fun l ↦ by
    rw [hYmix, frob_comm, frob_add, frob_smul, frob_smul, frob_comm (A l) Ys, hYsA,
      trace_eq_frob_proj hPRs (hAs l) (hAP l), hAtr]
    ring
  have hmix : ∀ q ∈ dualSys m (proj m D) dirs, rowVal q.1 (flatOf Ymix) = q.2 :=
    (dualSys_iff (K := ℝ) (proj m D) dirs _).2
      ⟨⟨by rw [unflat_flatOf]; exact hmixs, by rw [unflat_flatOf, hPm]; exact hmixP⟩,
        by rw [unflat_flatOf]; exact hmixtr, horth Ymix hmixA⟩
  obtain ⟨σ, hσ⟩ := (solveSys_some_mat hdch Ymix).1 hmix
  -- the ball in the dual set
  have hδ : 0 < delta m T₀ := delta_pos
  have hC0 : 0 ≤ l1 (m * m) x₀ := by
    rw [l1, sumR_eq]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hCR : ((l1 (m * m) x₀ : ℚ) : ℝ) = ∑ i, ∑ j, |G₀ i j| := by
    rw [l1_eq]; simp [G₀, Rat.cast_sum]
  have hKD := one_le_chartK m ydirs
  have hmin : dualRho m T₀ D.length x₀ ydirs * chartK m ydirs =
      min (gammaC m T₀ / D.length) (delta m T₀ / (4 * (1 + l1 (m * m) x₀))) := by
    rw [dualRho, div_mul_cancel₀ _ (by linarith)]
  have hρD : 0 < dualRho m T₀ D.length x₀ ydirs := by
    refine div_pos (lt_min (div_pos hγ0 (by exact_mod_cast hd)) (div_pos hδ (by positivity)))
      (by linarith)
  have hρD1 : dualRho m T₀ D.length x₀ ydirs * (chartK m ydirs - 1) ≤ gammaC m T₀ / D.length := by
    have h2 : dualRho m T₀ D.length x₀ ydirs * (chartK m ydirs - 1) ≤
        dualRho m T₀ D.length x₀ ydirs * chartK m ydirs := by nlinarith
    rw [hmin] at h2
    linarith [min_le_left (gammaC m T₀ / D.length) (delta m T₀ / (4 * (1 + l1 (m * m) x₀)))]
  have hρD2 : dualRho m T₀ D.length x₀ ydirs * (chartK m ydirs - 1) * l1 (m * m) x₀ ≤
      delta m T₀ / 4 := by
    have h2 : dualRho m T₀ D.length x₀ ydirs * (chartK m ydirs - 1) * l1 (m * m) x₀ ≤
        dualRho m T₀ D.length x₀ ydirs * chartK m ydirs * l1 (m * m) x₀ := by nlinarith
    have h3 : min (gammaC m T₀ / D.length) (delta m T₀ / (4 * (1 + l1 (m * m) x₀))) *
        l1 (m * m) x₀ ≤ delta m T₀ / (4 * (1 + l1 (m * m) x₀)) * l1 (m * m) x₀ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hC0
    have h4 : delta m T₀ / (4 * (1 + l1 (m * m) x₀)) * l1 (m * m) x₀ ≤ delta m T₀ / 4 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    rw [hmin] at h2
    linarith
  have hball := ball_subset_dual (Y₀ := dirM m y₀) (G₀ := G₀) (Ys := Ys)
    (B := fun l ↦ dirM m ydirs[l]) (γ := gammaC m T₀) (d := D.length) (δ := delta m T₀)
    (a := aC m T₀) (T := T₀) (ρ := dualRho m T₀ D.length x₀ ydirs) (C := l1 (m * m) x₀)
    hPRs hPRP (fun l ↦ (dual_dirs hinv hdch ℝ l).1) (fun l ↦ (dual_dirs hinv hdch ℝ l).2)
    σ hσ.symm hYspsd hYsG
    (by rw [frob_comm, trace_eq_frob_proj hPRs hG₀s hG₀P, hG₀tr])
    (by exact_mod_cast hγ0.le) (by exact_mod_cast hγ1) (by exact_mod_cast ha.le)
    (fun i j ↦ by rw [hCR]; exact abs_le_l1 G₀ i j)
    (by rw [← cast_chartK]; exact_mod_cast hρD1)
    (by rw [← cast_chartK]; exact_mod_cast hρD2)
    (by have := two_aC (m := m) (T₀ := T₀); exact_mod_cast this.le)
    (by have := gammaC_mul_le (m := m) (T₀ := T₀) hd; exact_mod_cast this)
    (by exact_mod_cast hδ)
  cases hc : dualPoint m T₀ D.length x₀ (y₀, ydirs, yfree) with
  | some c => exact ⟨y₀, ydirs, yfree, c, rfl, hc⟩
  | none =>
    exfalso
    have hout := dualSet_subset hdch (delta m T₀ : ℝ) x₀
    have hval := valid_dualOracle hdch (delta m T₀) x₀
    exact Ellipsoid.ellipsoid_none (d := ydirs.length) (R := ydirs.length + 1)
      (O := dualOracle m (delta m T₀) x₀ y₀ ydirs) hρD hout hval hc (WithLp.toLp 2 σ) hball

end Turnpike.Restrict
