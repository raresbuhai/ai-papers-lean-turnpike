module

public import Background.LinAlg.Psd

/-!
# Exact rational linear algebra: the main statements

The statements of the interface `Background/LinAlg/API.lean`, verbatim, in the namespace
`Background.LinAlg.Impl`. The specifications `det`, `inv`, `indepIdx`, `Solves` and `ChartData`
are restated here with the bodies of the interface (`Background/LinAlg/Det.lean`,
`Background/LinAlg/Indep.lean`, `Background/LinAlg/Chart.lean`), and the algorithms are
`Impl.chart` (`Background/LinAlg/Chart.lean`) and `Impl.psdTest` (`Background/LinAlg/Psd.lean`).

The polynomial-time certificates of `det`, `inv` and `indepIdx` are those of the algorithms
`detAlg`, `invAlg` and `indepAlg`, rewritten by the value lemmas `detAlg_eq`, `invAlg_eq` and
`indepAlg_eq`; those of `chart` and `psdTest` are in `Background/LinAlg/Chart.lean` and
`Background/LinAlg/Psd.lean`.
-/

@[expose] public section

namespace Background.LinAlg.Impl

open Turing.MultiTapeTM Matrix

/-! ### Determinants and inverses -/

/-- The determinant is computable in polynomial time. -/
theorem det_polytime :
    ComputableInPolyTime (fun p : ℕ × QMat ↦ det p.1 p.2) (encPair encUnary encQMat) encQ := by
  have h := detAlg_polytime
  simp only [detAlg_eq] at h
  exact h

/-- The inverse is computable in polynomial time. -/
theorem inv_polytime :
    ComputableInPolyTime (fun p : ℕ × QMat ↦ inv p.1 p.2) (encPair encUnary encQMat) encQMat := by
  have h := invAlg_polytime
  simp only [invAlg_eq] at h
  exact h

/-! ### Affine charts -/

/-- If there is no chart, the system has no solution over any field of characteristic zero. -/
theorem chart_none {r c : ℕ} {A : QMat} {b : QVec} (h : chart r c A b = none)
    (K : Type) [Field K] [CharZero K] (x : Fin c → K) : ¬ Solves r c A b x :=
  none_of_chart h K x

/-- A chart `(x₀, dirs, free)` parametrizes the solutions by the coordinates at `free`. -/
theorem chart_some {r c : ℕ} {A : QMat} {b : QVec} {x₀ : QVec} {dirs : List QVec}
    {free : List ℕ} (h : chart r c A b = some (x₀, dirs, free)) :
    x₀.length = c ∧ (∀ v ∈ dirs, v.length = c) ∧
      free.length = dirs.length ∧ free.Nodup ∧ (∀ f ∈ free, f < c) ∧
      (∀ l ∈ free, x₀.getD l 0 = 0) ∧
      (∀ (j l : ℕ) (hj : j < dirs.length) (hl : l < free.length),
        dirs[j].getD free[l] 0 = if j = l then 1 else 0) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x : Fin c → K),
        Solves r c A b x ↔ ∃ t : Fin dirs.length → K,
          x = fun i ↦ ((vecOf c x₀ i : ℚ) : K) + ∑ j, t j * ((vecOf c dirs[j] i : ℚ) : K) :=
  spec_of_chart h

/-! ### Greedy bases of spans -/

/-- The greedy basis is linearly independent. -/
theorem linearIndependent_indepIdx (c : ℕ) (vs : List QVec) :
    LinearIndependent ℚ fun k : Fin (indepIdx c vs).length ↦
      vecOf c (vs.getD (indepIdx c vs)[k] []) :=
  linearIndependent_greedy c vs

/-- The greedy basis spans the span of all the vectors. -/
theorem span_indepIdx (c : ℕ) (vs : List QVec) :
    Submodule.span ℚ (Set.range fun k : Fin (indepIdx c vs).length ↦
        vecOf c (vs.getD (indepIdx c vs)[k] [])) =
      Submodule.span ℚ (Set.range fun i : Fin vs.length ↦ vecOf c vs[i]) :=
  span_greedy c vs

/-- The greedy basis is computable in polynomial time. -/
theorem indepIdx_polytime :
    ComputableInPolyTime (fun p : ℕ × List QVec ↦ indepIdx p.1 p.2)
      (encPair encUnary (encList encQVec)) (encList encUnary) := by
  have h := indepAlg_polytime
  simp only [indepAlg_eq] at h
  exact h

/-! ### Positive-semidefiniteness test -/

/-- On a symmetric matrix, `none` certifies positive semidefiniteness. -/
theorem psdTest_none {n : ℕ} {M : QMat} (hM : (matOf n n M).IsSymm) (h : psdTest n M = none) :
    (matOf n n M).PosSemidef :=
  posSemidef_of_psdTest hM h

/-- On a symmetric matrix, `some u` is a negative direction. -/
theorem psdTest_some {n : ℕ} {M : QMat} {u : QVec} (hM : (matOf n n M).IsSymm)
    (h : psdTest n M = some u) : vecOf n u ⬝ᵥ (matOf n n M *ᵥ vecOf n u) < 0 :=
  neg_of_psdTest hM h

end Background.LinAlg.Impl
