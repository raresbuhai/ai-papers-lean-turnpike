module

public import Turnpike.Restrict.Values

/-!
# Charts of the linear systems, as matrices

`solveSys m sys` is `LinAlg.chart` on the `m²` entries. When it returns `(x₀, dirs, free)`, the
solutions of `sys` over any field of characteristic zero are the matrices
`chartMat x₀ dirs t = M(x₀) + ∑ t_j M(dirs_j)` (`solveSys_some_iff`), where `M(v)` reads a list
as an `m × m` matrix (`dirM`); each coordinate `t_l` is an entry of `chartMat x₀ dirs t`
(`exists_entry_eq`). When it returns `none`, there are no solutions (`solveSys_none`). The
computed chart points `ptM m x₀ dirs c` are the chart matrices at `t = c` (`matOf_ptM`).
-/

@[expose] public section

open Background

namespace Turnpike.Restrict

open Matrix

variable {K : Type} [Field K] [CharZero K]

/-- The flattened chart point `x₀ + ∑ t_j dirs_j`. -/
def cpt (c : ℕ) (x₀ : QVec) (dirs : List QVec) (t : Fin dirs.length → K) : Fin c → K :=
  fun f ↦ ((vecOf c x₀ f : ℚ) : K) + ∑ j, t j * ((vecOf c dirs[j] f : ℚ) : K)

/-- The chart point as a matrix. -/
def chartMat (m : ℕ) (x₀ : QVec) (dirs : List QVec) (t : Fin dirs.length → K) :
    Matrix (Fin m) (Fin m) K :=
  dirM m x₀ + ∑ j, t j • dirM m dirs[j]

omit [CharZero K] in
theorem unflat_cpt (m : ℕ) (x₀ : QVec) (dirs : List QVec) (t : Fin dirs.length → K) :
    unflat m (cpt (m * m) x₀ dirs t) = chartMat m x₀ dirs t := by
  funext i j
  simp only [unflat_apply, cpt, chartMat, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, dirM_apply, vecOf, finProdFinEquiv_val]

omit [Field K] [CharZero K] in
theorem unflat_injective {m : ℕ} {x y : Fin (m * m) → K} (h : unflat m x = unflat m y) : x = y := by
  funext f
  have := congrFun (congrFun h (finProdFinEquiv.symm f).1) (finProdFinEquiv.symm f).2
  simp only [unflat_apply, Prod.mk.eta, Equiv.apply_symm_apply] at this
  exact this

theorem solveSys_none {m : ℕ} {sys : List (QVec × ℚ)} (h : solveSys m sys = none)
    (x : Fin (m * m) → K) : ¬ ∀ q ∈ sys, rowVal q.1 x = q.2 := by
  rw [← solves_iff]
  exact LinAlg.chart_none h K x

theorem solveSys_some_iff {m : ℕ} {sys : List (QVec × ℚ)} {x₀ : QVec} {dirs : List QVec}
    {free : List ℕ} (h : solveSys m sys = some (x₀, dirs, free)) (x : Fin (m * m) → K) :
    (∀ q ∈ sys, rowVal q.1 x = q.2) ↔ ∃ t : Fin dirs.length → K, x = cpt (m * m) x₀ dirs t := by
  rw [← solves_iff]
  exact (LinAlg.chart_some h).2.2.2.2.2.2.2 K x

/-- The solutions of a system, as matrices, are the chart matrices. -/
theorem solveSys_some_mat {m : ℕ} {sys : List (QVec × ℚ)} {x₀ : QVec} {dirs : List QVec}
    {free : List ℕ} (h : solveSys m sys = some (x₀, dirs, free)) (G : Matrix (Fin m) (Fin m) K) :
    (∀ q ∈ sys, rowVal q.1 (flatOf G) = q.2) ↔
      ∃ t : Fin dirs.length → K, G = chartMat m x₀ dirs t := by
  rw [solveSys_some_iff h]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, by rw [← unflat_cpt, ← ht, unflat_flatOf]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, unflat_injective (by rw [unflat_flatOf, unflat_cpt])⟩

/-- Every chart matrix solves the system. -/
theorem solveSys_chartMat {m : ℕ} {sys : List (QVec × ℚ)} {x₀ : QVec} {dirs : List QVec}
    {free : List ℕ} (h : solveSys m sys = some (x₀, dirs, free)) (t : Fin dirs.length → K) :
    ∀ q ∈ sys, rowVal q.1 (flatOf (chartMat m x₀ dirs t)) = q.2 :=
  (solveSys_some_mat h _).2 ⟨t, rfl⟩

/-- Each chart coordinate is an entry of the chart matrix. -/
theorem exists_entry_eq {m : ℕ} {sys : List (QVec × ℚ)} {x₀ : QVec} {dirs : List QVec}
    {free : List ℕ} (h : solveSys m sys = some (x₀, dirs, free)) (t : Fin dirs.length → K)
    (l : Fin dirs.length) : ∃ i j : Fin m, chartMat m x₀ dirs t i j = t l := by
  obtain ⟨-, -, hlen, -, hfree, hx₀, hdirs, -⟩ := LinAlg.chart_some h
  have hl : (l : ℕ) < free.length := by rw [hlen]; exact l.isLt
  set f : Fin (m * m) := ⟨free[(l : ℕ)], hfree _ (List.getElem_mem _)⟩
  refine ⟨(finProdFinEquiv.symm f).1, (finProdFinEquiv.symm f).2, ?_⟩
  rw [← unflat_cpt, unflat_apply, Prod.mk.eta, Equiv.apply_symm_apply, cpt]
  simp only [vecOf, f, Fin.getElem_fin]
  rw [hx₀ _ (List.getElem_mem _), Rat.cast_zero, zero_add,
    Finset.sum_eq_single l (fun j _ hj ↦ by
      rw [hdirs j l j.isLt hl, ite_eq_right (Fin.val_ne_of_ne hj), Rat.cast_zero, mul_zero])
      (by simp),
    hdirs l l l.isLt hl, ite_eq_left rfl, Rat.cast_one, mul_one]

/-- The computed chart point at `c` is the chart matrix at `t = c`. -/
theorem matOf_ptM (m : ℕ) (x₀ : QVec) (dirs : List QVec) (c : QVec) :
    matOf m m (ptM m x₀ dirs c) = chartMat (K := ℚ) m x₀ dirs fun l ↦ atv c l := by
  rw [ptM, matOf_tab]
  funext i j
  simp only [Matrix.of_apply, pt, chartMat, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, dirM_apply, Rat.cast_id, sumR_eq, ent, atv]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [List.getD_eq_getElem _ _ l.isLt, Fin.getElem_fin]

/-- The chart point as a matrix over another field. -/
theorem map_chartMat (m : ℕ) (x₀ : QVec) (dirs : List QVec) (t : Fin dirs.length → ℚ) :
    (chartMat (K := ℚ) m x₀ dirs t).map (Rat.cast : ℚ → K) =
      chartMat m x₀ dirs fun l ↦ (t l : K) := by
  funext i j
  simp [chartMat, Matrix.add_apply, Matrix.sum_apply, dirM_apply, Rat.cast_sum]

end Turnpike.Restrict
