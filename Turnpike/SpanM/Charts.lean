module

public import Turnpike.SpanM.Sparse

/-!
# Consequences of the chart specification

From the specification of `LinAlg.chart` (over `ℚ`):

* a chart exists exactly when the system is solvable (`isSome_chart_iff`);
* for a homogeneous system, the base point and the directions of the chart (`chartVecs`) are
  solutions (`solves_of_mem_chartVecs`) and span all of them (`mem_span_chartVecs`);
* the greedy selection `greedyIdx`, which asks a chart whether a vector is a combination of the
  earlier ones, is `LinAlg.indepIdx` (`greedyIdx_eq_indepIdx`).
-/

@[expose] public section

open Background

namespace Turnpike.SpanM.Impl

open Matrix

/-- An entry of a tabulated list. -/
theorem getD_map_range {α : Type*} {n r : ℕ} (f : ℕ → α) (d : α) (hr : r < n) :
    ((List.range n).map f).getD r d = f r := by
  simp [List.getD_eq_getElem?_getD, hr]

@[simp]
theorem vecOf_zeroVec (r : ℕ) : vecOf r (zeroVec r) = 0 := by
  ext i
  simp [vecOf, zeroVec, List.getD_eq_getElem?_getD]

/-- Over `ℚ`, `Solves` is a plain matrix equation. -/
theorem solves_iff {r c : ℕ} {A : QMat} {b : QVec} {x : Fin c → ℚ} :
    LinAlg.Solves r c A b x ↔ matOf r c A *ᵥ x = vecOf r b := by
  unfold LinAlg.Solves
  simp only [Rat.cast_id, Matrix.map_id']

/-- A chart exists exactly when the system is solvable. -/
theorem isSome_chart_iff {r c : ℕ} {A : QMat} {b : QVec} :
    (LinAlg.chart r c A b).isSome ↔ ∃ x : Fin c → ℚ, LinAlg.Solves r c A b x := by
  constructor
  · intro h
    obtain ⟨⟨x₀, dirs, free⟩, hc⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨-, -, -, -, -, -, -, hsol⟩ := LinAlg.chart_some hc
    exact ⟨_, (hsol ℚ _).2 ⟨fun _ ↦ 0, rfl⟩⟩
  · rintro ⟨x, hx⟩
    cases hc : LinAlg.chart r c A b with
    | none => exact absurd hx (LinAlg.chart_none hc ℚ x)
    | some _ => rfl

/-- The vectors of the chart of a homogeneous system are solutions. -/
theorem solves_of_mem_chartVecs {r c : ℕ} {A : QMat} {v : QVec}
    (hv : v ∈ chartVecs (LinAlg.chart r c A (zeroVec r))) :
    LinAlg.Solves r c A (zeroVec r) (vecOf c v) := by
  cases hc : LinAlg.chart r c A (zeroVec r) with
  | none => simp [hc, chartVecs] at hv
  | some d =>
    obtain ⟨x₀, dirs, free⟩ := d
    obtain ⟨-, -, -, -, -, -, -, hsol⟩ := LinAlg.chart_some hc
    have hsolQ : ∀ x : Fin c → ℚ, LinAlg.Solves r c A (zeroVec r) x ↔
        ∃ t : Fin dirs.length → ℚ, x = fun i ↦ vecOf c x₀ i + ∑ j, t j * vecOf c dirs[j] i := by
      intro x
      simpa only [Rat.cast_id] using hsol ℚ x
    have hx₀ : LinAlg.Solves r c A (zeroVec r) (vecOf c x₀) :=
      (hsolQ _).2 ⟨fun _ ↦ 0, by ext i; simp⟩
    rw [hc] at hv
    simp only [chartVecs, Option.elim_some, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact hx₀
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    have h1 : LinAlg.Solves r c A (zeroVec r) (vecOf c x₀ + vecOf c dirs[j]) := by
      refine (hsolQ _).2 ⟨Pi.single ⟨j, hj⟩ 1, ?_⟩
      ext i
      simp [Pi.single_apply, Finset.sum_ite_eq']
    rw [solves_iff, vecOf_zeroVec] at h1 hx₀ ⊢
    rw [mulVec_add, hx₀, zero_add] at h1
    exact h1

/-- The vectors of the chart of a homogeneous system span its solutions. -/
theorem mem_span_chartVecs {r c : ℕ} {A : QMat} {x : Fin c → ℚ}
    (hx : LinAlg.Solves r c A (zeroVec r) x) :
    x ∈ Submodule.span ℚ (vecOf c '' {v | v ∈ chartVecs (LinAlg.chart r c A (zeroVec r))}) := by
  cases hc : LinAlg.chart r c A (zeroVec r) with
  | none => exact absurd hx (LinAlg.chart_none hc ℚ x)
  | some d =>
    obtain ⟨x₀, dirs, free⟩ := d
    obtain ⟨-, -, -, -, -, -, -, hsol⟩ := LinAlg.chart_some hc
    obtain ⟨t, rfl⟩ := (hsol ℚ x).1 hx
    simp only [Rat.cast_id, chartVecs, Option.elim_some]
    have hmem : ∀ v ∈ x₀ :: dirs, vecOf c v ∈
        Submodule.span ℚ (vecOf c '' {v | v ∈ x₀ :: dirs}) :=
      fun v hv ↦ Submodule.subset_span ⟨v, hv, rfl⟩
    have heq : (fun i ↦ vecOf c x₀ i + ∑ j, t j * vecOf c dirs[j] i) =
        vecOf c x₀ + ∑ j, t j • vecOf c dirs[j] := by
      ext i
      simp [Finset.sum_apply]
    rw [heq]
    refine Submodule.add_mem _ (hmem _ (List.mem_cons_self ..)) (Submodule.sum_mem _ fun j _ ↦ ?_)
    exact Submodule.smul_mem _ _ (hmem _ (List.mem_cons_of_mem _ (List.getElem_mem _)))

/-! ### Greedy bases -/

theorem matOf_colMat_mulVec (c i : ℕ) (vs : List QVec) (t : Fin i → ℚ) :
    matOf c i (colMat c i vs) *ᵥ t = ∑ k, t k • vecOf c (vs.getD k []) := by
  ext r
  simp only [mulVec, dotProduct, matOf, colMat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [getD_map_range _ _ r.isLt, getD_map_range _ _ k.isLt, mul_comm]
  rfl

/-- A chart of the columns answers whether a vector is a combination of the earlier ones. -/
theorem isNone_chart_colMat_iff (c i : ℕ) (vs : List QVec) :
    (LinAlg.chart c i (colMat c i vs) (vs.getD i [])).isNone = true ↔
      vecOf c (vs.getD i []) ∉
        Submodule.span ℚ (Set.range fun k : Fin i ↦ vecOf c (vs.getD k [])) := by
  rw [Option.isNone_iff_eq_none, ← Option.not_isSome_iff_eq_none, isSome_chart_iff,
    Submodule.mem_span_range_iff_exists_fun]
  simp only [solves_iff, matOf_colMat_mulVec]

open Classical in
/-- The greedy selection by charts is `LinAlg.indepIdx`. -/
theorem greedyIdx_eq_indepIdx (c : ℕ) (vs : List QVec) :
    greedyIdx c vs = LinAlg.indepIdx c vs := by
  unfold greedyIdx LinAlg.indepIdx
  refine List.filter_congr fun i _ ↦ ?_
  rw [Bool.eq_iff_iff, isNone_chart_colMat_iff, decide_eq_true_iff]

end Turnpike.SpanM.Impl
