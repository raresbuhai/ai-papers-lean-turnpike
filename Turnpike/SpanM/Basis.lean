module

public import Turnpike.SpanM.PSD

/-!
# The basis of `W`

Correctness of `basisWOf D eqs B Gs`, the greedy basis of the generators `gens D eqs B Gs` (the
polynomials `b(G_*)` and `b(H)` for `H` in a spanning set of the directions `𝓛` of `𝒜_U`), for
the affine set `𝒜 = InAff m T₀ eqs` cut out by any list of sparse equations `eqs` and any trace
`T₀`.

* `basisWOf_linearIndependent`: the greedy basis is linearly independent, since its dense
  vectors are (`LinAlg.linearIndependent_indepIdx`), on every input.
* `mem_polySpan_basisWOf`: it spans every generator (`LinAlg.span_indepIdx`; the exponent list
  contains every listed exponent).
* `bGPoly_mem_polySpan_basisWOf`: for `G ∈ 𝒜` supported on `U`, `G - G_*` is a direction, hence
  a combination of the spanning directions, and `b` is linear.
* `polySpan_basisWOf_le_span_psd`: for each spanning direction `H`, `G_* + t H ∈ 𝒜` is positive
  semidefinite for a small rational `t > 0` (`exists_posSemidef_add_smul`), and
  `b_H = (b(G_* + tH) - b(G_*)) / t`.
-/

@[expose] public section

open Background

namespace Turnpike.SpanM.Impl

open Polynomial Matrix

theorem mem_expList {L : List (List (ℕ × ℚ))} {g : List (ℕ × ℚ)} (hg : g ∈ L) {p : ℕ × ℚ}
    (hp : p ∈ g) : p.1 ∈ expList L :=
  List.mem_flatMap.2 ⟨g, hg, List.mem_map_of_mem hp⟩

theorem length_basisWOf (D : List ℕ) (eqs : MatSys) (B : ZMat) (Gs : QMat) :
    (basisWOf D eqs B Gs).length = (LinAlg.indepIdx (expList (gens D eqs B Gs)).length
      ((gens D eqs B Gs).map (denseOf (expList (gens D eqs B Gs))))).length := by
  simp [basisWOf, greedyIdx_eq_indepIdx]

theorem getElem_basisWOf (D : List ℕ) (eqs : MatSys) (B : ZMat) (Gs : QMat) (k : ℕ)
    (hk : k < (basisWOf D eqs B Gs).length) :
    (basisWOf D eqs B Gs)[k] = (gens D eqs B Gs).getD
      ((LinAlg.indepIdx (expList (gens D eqs B Gs)).length
        ((gens D eqs B Gs).map (denseOf (expList (gens D eqs B Gs)))))[k]'
          (length_basisWOf D eqs B Gs ▸ hk)) [] := by
  simp only [basisWOf, List.getElem_map, greedyIdx_eq_indepIdx]

theorem vecOf_getD_map_denseOf (E : List ℕ) (L : List (List (ℕ × ℚ))) (i : ℕ) :
    vecOf E.length ((L.map (denseOf E)).getD i []) = vecOf E.length (denseOf E (L.getD i [])) := by
  by_cases hi : i < L.length
  · simp [List.getD_eq_getElem?_getD, hi]
  · push Not at hi
    have hi' : (L.map (denseOf E)).length ≤ i := by simpa using hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi', List.getD_eq_getElem?_getD,
      List.getElem?_eq_none hi]
    ext j
    simp [vecOf, denseOf, List.getD_eq_getElem?_getD, sparseCoeff]

theorem getElem_basisWOf_fin (D : List ℕ) (eqs : MatSys) (B : ZMat) (Gs : QMat)
    (k : Fin (basisWOf D eqs B Gs).length) :
    (basisWOf D eqs B Gs)[k] = (gens D eqs B Gs).getD
      ((LinAlg.indepIdx (expList (gens D eqs B Gs)).length
        ((gens D eqs B Gs).map (denseOf (expList (gens D eqs B Gs)))))[Fin.cast
          (length_basisWOf D eqs B Gs) k]) [] := by
  simp only [Fin.getElem_fin, getElem_basisWOf, Fin.val_cast]

/-- Reindexing a range along a cast. -/
theorem range_comp_cast {α : Type*} {n n' : ℕ} (h : n = n') (f : Fin n' → α) :
    Set.range (f ∘ Fin.cast h) = Set.range f :=
  Function.Surjective.range_comp (fun i ↦ ⟨Fin.cast h.symm i, by simp⟩) f

/-- The dense vectors of the basis, reindexed from the greedy selection. -/
theorem vecOf_denseOf_basisWOf (D : List ℕ) (eqs : MatSys) (B : ZMat) (Gs : QMat) :
    (fun k : Fin (basisWOf D eqs B Gs).length ↦ vecOf (expList (gens D eqs B Gs)).length
        (denseOf (expList (gens D eqs B Gs)) (basisWOf D eqs B Gs)[k])) =
      (fun k : Fin (LinAlg.indepIdx (expList (gens D eqs B Gs)).length
          ((gens D eqs B Gs).map (denseOf (expList (gens D eqs B Gs))))).length ↦
        vecOf (expList (gens D eqs B Gs)).length (((gens D eqs B Gs).map
          (denseOf (expList (gens D eqs B Gs)))).getD
            (LinAlg.indepIdx (expList (gens D eqs B Gs)).length
              ((gens D eqs B Gs).map (denseOf (expList (gens D eqs B Gs)))))[k] [])) ∘
        Fin.cast (length_basisWOf D eqs B Gs) := by
  ext k : 1
  rw [Function.comp_apply, vecOf_getD_map_denseOf, getElem_basisWOf_fin]

/-- **The greedy basis is linearly independent**, on every input. -/
theorem basisWOf_linearIndependent (D : List ℕ) (eqs : MatSys) (B : ZMat) (Gs : QMat) :
    LinearIndependent ℚ fun k : Fin (basisWOf D eqs B Gs).length ↦
      sparsePoly (basisWOf D eqs B Gs)[k] := by
  apply linearIndependent_of_dense (expList (gens D eqs B Gs))
  rw [vecOf_denseOf_basisWOf]
  exact (LinAlg.linearIndependent_indepIdx _ _).comp _ (Fin.cast_injective _)

theorem getD_mem_or {α : Type*} (L : List (List α)) (i : ℕ) :
    L.getD i [] ∈ L ∨ L.getD i [] = [] := by
  rw [List.getD_eq_getElem?_getD]
  cases h : L[i]? with
  | none => exact Or.inr rfl
  | some g => exact Or.inl (List.mem_of_getElem? h)

/-- The greedy basis spans every generator. -/
theorem mem_polySpan_basisWOf (D : List ℕ) (eqs : MatSys) (B : ZMat) (Gs : QMat)
    {g : List (ℕ × ℚ)} (hg : g ∈ gens D eqs B Gs) :
    sparsePoly g ∈ polySpan (basisWOf D eqs B Gs) := by
  refine sparsePoly_mem_span_of_dense (E := expList (gens D eqs B Gs))
    (fun p hp ↦ mem_expList hg hp) (fun k p hp ↦ ?_) ?_
  · rw [getElem_basisWOf_fin] at hp
    rcases getD_mem_or (gens D eqs B Gs) _ with h | h
    · exact mem_expList h hp
    · rw [h] at hp
      simp at hp
  · rw [vecOf_denseOf_basisWOf, range_comp_cast, LinAlg.span_indepIdx]
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    refine Submodule.subset_span ⟨⟨i, by simpa using hi⟩, ?_⟩
    simp

/-- The span of the basis lies in every subspace containing the generators. -/
theorem polySpan_basisWOf_le (D : List ℕ) (eqs : MatSys) (B : ZMat) (Gs : QMat)
    {S : Submodule ℚ ℚ[X]} (hS : ∀ g ∈ gens D eqs B Gs, sparsePoly g ∈ S) :
    polySpan (basisWOf D eqs B Gs) ≤ S := by
  rw [polySpan, Submodule.span_le, Set.range_subset_iff]
  intro k
  rw [getElem_basisWOf_fin]
  rcases getD_mem_or (gens D eqs B Gs) _ with h | h
  · exact hS _ h
  · rw [h, sparsePoly_nil]
    exact S.zero_mem

theorem onIdx_add {D : List ℕ} (G G' : Matrix (Fin (dimM D)) (Fin (dimM D)) ℚ) :
    onIdx (G + G') = onIdx G + onIdx G' := rfl

theorem onIdx_smul {D : List ℕ} (t : ℚ) (G : Matrix (Fin (dimM D)) (Fin (dimM D)) ℚ) :
    onIdx (t • G) = t • onIdx G := rfl

/-- The directions of the chart are directions of `𝒜_U`. -/
theorem inDir_of_mem_dirVecs {m : ℕ} {eqs : MatSys} {B : ZMat} {v : QVec}
    (hv : v ∈ dirVecs m eqs B) : InDir eqs B (Hmat m (vecOf (m * m) v)) :=
  (solves_dirRows_iff m eqs B _).1 (solves_of_mem_chartVecs hv)

/-- **Every rational `G ∈ 𝒜` supported on `U` has `b_G ∈ W`.** -/
theorem bGPoly_mem_polySpan_basisWOf {D : List ℕ} {eqs : MatSys} {T₀ : ℕ} {B : ZMat}
    {Gs : QMat} (hGs : InAff (dimM D) T₀ eqs (matOf (dimM D) (dimM D) Gs))
    (hGsU : SupportedOn B (matOf (dimM D) (dimM D) Gs))
    {G : Matrix (Fin (dimM D)) (Fin (dimM D)) ℚ}
    (hG : InAff (dimM D) T₀ eqs G) (hGU : SupportedOn B G) :
    bGPoly D (onIdx G) ∈ polySpan (basisWOf D eqs B Gs) := by
  set Gm := matOf (dimM D) (dimM D) Gs
  set X := G - Gm with hX
  have hdir : InDir eqs B X := by
    refine ⟨hG.1.sub hGs.1, ?_, fun e he ↦ ?_, fun x hx ↦ ?_⟩
    · rw [hX, trace_sub, hG.2.1, hGs.2.1, sub_self]
    · rw [hX, linE_sub, (holds_iff e G).1 (hG.2.2 e he), (holds_iff e Gm).1 (hGs.2.2 e he),
        sub_self]
    · rw [hX, sub_mulVec, hGU x hx, hGsU x hx, sub_self]
  have hsol := (solves_dirRows_iff (dimM D) eqs B (flatV (dimM D) X)).2 (by rwa [Hmat_flatV])
  have hspan := Submodule.mem_map_of_mem (f := bGLin D) (mem_span_chartVecs hsol)
  rw [Submodule.map_span, bGLin_apply, Hmat_flatV] at hspan
  have hle : Submodule.span ℚ (bGLin D '' (vecOf (dimM D * dimM D) ''
      {v | v ∈ dirVecs (dimM D) eqs B})) ≤ polySpan (basisWOf D eqs B Gs) := by
    rw [Submodule.span_le]
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    rw [bGLin_vecOf]
    exact mem_polySpan_basisWOf D eqs B Gs (List.mem_cons_of_mem _ (List.mem_map_of_mem hv))
  have hGX : G = X + Gm := by rw [hX, sub_add_cancel]
  rw [hGX, onIdx_add, bGPoly_add]
  refine Submodule.add_mem _ (hle hspan) ?_
  rw [← sparsePoly_bGFlat]
  exact mem_polySpan_basisWOf D eqs B Gs (List.mem_cons_self ..)

/-- **Every element of `W` is a combination of `b_G`'s of rational positive semidefinite
`G ∈ 𝒜`**, when `G_*` is supported on `U` and positive definite on `U`. -/
theorem polySpan_basisWOf_le_span_psd {D : List ℕ} {eqs : MatSys} {T₀ : ℕ} {B : ZMat}
    {Gs : QMat} (hGs : InAff (dimM D) T₀ eqs (matOf (dimM D) (dimM D) Gs))
    (hGsU : SupportedOn B (matOf (dimM D) (dimM D) Gs))
    (hGspd : ∀ x ∈ Restrict.spanOf (dimM D) B, x ≠ 0 →
      0 < x ⬝ᵥ (matOf (dimM D) (dimM D) Gs *ᵥ x)) :
    polySpan (basisWOf D eqs B Gs) ≤ Submodule.span ℚ {b | ∃ G : Matrix (Fin (dimM D))
      (Fin (dimM D)) ℚ, InAff (dimM D) T₀ eqs G ∧
        (G.map (fun q : ℚ ↦ (q : ℝ))).PosSemidef ∧ b = bGPoly D (onIdx G)} := by
  set Gm := matOf (dimM D) (dimM D) Gs
  set S := Submodule.span ℚ {b | ∃ G : Matrix (Fin (dimM D)) (Fin (dimM D)) ℚ,
    InAff (dimM D) T₀ eqs G ∧ (G.map (fun q : ℚ ↦ (q : ℝ))).PosSemidef ∧
      b = bGPoly D (onIdx G)} with hS
  refine polySpan_basisWOf_le D eqs B Gs fun g hg ↦ ?_
  have hGm : bGPoly D (onIdx Gm) ∈ S :=
    Submodule.subset_span ⟨Gm, hGs, posSemidef_of_posDef_on hGs.1 hGsU hGspd, rfl⟩
  rcases List.mem_cons.1 hg with rfl | hg
  · rw [sparsePoly_bGFlat]
    exact hGm
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hg
  set H := Hmat (dimM D) (vecOf (dimM D * dimM D) v) with hH
  obtain ⟨hHs, hHt, hHe, hHU⟩ := inDir_of_mem_dirVecs hv
  obtain ⟨t, ht, hpsd⟩ := exists_posSemidef_add_smul hGs.1 hGsU hGspd hHs hHU
  have hA : InAff (dimM D) T₀ eqs (Gm + t • H) := by
    refine ⟨hGs.1.add (hHs.smul t), ?_, fun e he ↦ ?_⟩
    · rw [trace_add, trace_smul, hHt, smul_zero, add_zero, hGs.2.1]
    · rw [holds_iff, linE_add_smul, hHe e he, mul_zero, add_zero, ← holds_iff]
      exact hGs.2.2 e he
  have hmem : bGPoly D (onIdx (Gm + t • H)) ∈ S := Submodule.subset_span ⟨_, hA, hpsd, rfl⟩
  have heq : sparsePoly (bGFlat D (unflat (dimM D) v)) =
      t⁻¹ • (bGPoly D (onIdx (Gm + t • H)) - bGPoly D (onIdx Gm)) := by
    rw [onIdx_add, bGPoly_add, onIdx_smul, bGPoly_smul, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ ht.ne', one_smul, sparsePoly_bGFlat, matOf_unflat]
  rw [heq]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hmem hGm)

end Turnpike.SpanM.Impl
