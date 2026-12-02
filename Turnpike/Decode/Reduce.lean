module

public import Turnpike.Decode.Span
public import Turnpike.Decode.Eval

/-!
# The reductions: from Lemma 7.3 to the linear systems

The reduction system for a monomial `t^μ` (`sysMat`, `rhsOf`) asks for a combination of the
columns (monomials `t^β`, `|β| ≤ s`, and generators of the row space) equal to `t^μ`, comparing
the coefficients of all keys. All keys are valid (`validKey_of_mem_keys`), so the monomials of the
keys are distinct and the system says exactly that the combination of the column polynomials is
`t^μ`:

* over `ℂ`, a membership `t^μ ∈ colSpan` gives a solution (`solves_of_mem_colSpan`), so
  `LinAlg.chart` returns a solution (`chart_isSome`);
* over `ℚ`, the solution returned by `LinAlg.chart` gives the polynomial identity, which, evaluated
  at a realization (where every generator vanishes, `evalPt_denot_gens`), shows that the
  reduction `red μ` takes the value of `t^μ` there (`sum_red`).
-/

@[expose] public section

open Background

namespace Turnpike.Decode.Impl

open Turnpike Polynomial

variable {d s : ℕ} {D : List ℕ} {W : List (List (ℕ × ℚ))}

/-! ### Valid keys -/

theorem pairwise_snd_of_mem_gRow {k : ℕ} {t : Term} (ht : t ∈ gRow d D k) :
    t.1.2.Pairwise (· ≤ ·) := by
  simp only [gRow, List.mem_append, List.mem_map, List.mem_filter, List.mem_singleton] at ht
  rcases ht with ⟨_, _, rfl⟩ | rfl
  · exact pairwise_pKey _ _
  · exact List.Pairwise.nil

theorem validKey_of_mem_cols {g : List Term} (hg : g ∈ cols d s D W) {t : Term} (ht : t ∈ g) :
    ValidKey d t.1 := by
  simp only [cols, monoCols, gens, List.mem_append, List.mem_map, List.mem_flatMap] at hg
  rcases hg with ⟨β, hβ, rfl⟩ | ⟨β, hβ, k, -, rfl⟩ | ⟨β, hβ, i, -, k, -, rfl⟩
  · rw [List.mem_singleton] at ht
    subst ht
    exact ⟨(mem_monos.1 hβ).1, List.Pairwise.nil⟩
  · simp only [shiftT, List.mem_map] at ht
    obtain ⟨t', ht', rfl⟩ := ht
    refine ⟨length_tAdd (mem_monos.1 hβ).1 ?_, pairwise_snd_of_mem_gRow (t := t') ht'⟩
    rw [fst_of_mem_gRow ht', length_zeroVec]
  · simp only [shiftT, List.mem_map] at ht
    obtain ⟨t', ht', rfl⟩ := ht
    obtain ⟨t'', ht'', h1, -⟩ := fst_of_mem_mulP ht'
    refine ⟨length_tAdd (mem_monos.1 hβ).1 ?_, ?_⟩
    · rw [h1]
      exact (fst_of_mem_fRow ht'').1
    · simp only [mulP, List.mem_map] at ht'
      obtain ⟨t₃, -, rfl⟩ := ht'
      exact pairwise_pKey _ _

theorem validKey_of_mem_keys {κ : Key} (hκ : κ ∈ keys d s D W) : ValidKey d κ := by
  simp only [keys, mem_dd, List.mem_append, List.mem_map, List.mem_flatMap] at hκ
  rcases hκ with ⟨β, hβ, rfl⟩ | ⟨g, hg, t, ht, rfl⟩
  · exact ⟨(mem_monos.1 hβ).1, List.Pairwise.nil⟩
  · exact validKey_of_mem_cols hg ht

theorem nodup_keys : (keys d s D W).Nodup := nodup_dd _

theorem mem_keys_of_mem_cols {g : List Term} (hg : g ∈ cols d s D W) {t : Term} (ht : t ∈ g) :
    t.1 ∈ keys d s D W := by
  rw [keys, mem_dd, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨g, hg, List.mem_map.2 ⟨t, ht, rfl⟩⟩

theorem mem_keys_of_mem_monos {μ : List ℕ} (hμ : μ ∈ monos d (s + 1)) :
    (μ, ([] : List ℕ)) ∈ keys d s D W := by
  rw [keys, mem_dd, List.mem_append]
  exact Or.inl (List.mem_map.2 ⟨μ, hμ, rfl⟩)

/-! ### The system -/

theorem solves_iff (K : Type) [Field K] [CharZero K] (μ : List ℕ)
    (x : Fin (cols d s D W).length → K) :
    LinAlg.Solves (keys d s D W).length (cols d s D W).length (sysMat d s D W) (rhsOf d s D W μ) x ↔
      ∀ i : Fin (keys d s D W).length, ∑ j : Fin (cols d s D W).length,
        ((coefAt (cols d s D W)[j] (keys d s D W)[i] : ℚ) : K) * x j =
          if (keys d s D W)[i] = (μ, []) then 1 else 0 := by
  rw [LinAlg.Solves, funext_iff]
  refine forall_congr' fun i ↦ ?_
  have hrow : ∀ j : Fin (cols d s D W).length,
      (matOf (keys d s D W).length (cols d s D W).length (sysMat d s D W)).map
        (fun q : ℚ ↦ (q : K)) i j = ((coefAt (cols d s D W)[j] (keys d s D W)[i] : ℚ) : K) := by
    intro j
    simp [matOf, sysMat, List.getD_eq_getElem?_getD]
  have hrhs : (vecOf (keys d s D W).length (rhsOf d s D W μ) i : ℚ) =
      if (keys d s D W)[i] = (μ, []) then 1 else 0 := by
    simp [vecOf, rhsOf, List.getD_eq_getElem?_getD]
  simp only [Matrix.mulVec, dotProduct, hrow, hrhs]
  split_ifs <;> simp

/-! ### Over `ℂ`: the systems are solvable -/

theorem coeff_denot_col {g : List Term} (hg : g ∈ cols d s D W) {κ : Key}
    (hκ : κ ∈ keys d s D W) :
    (denot ℂ d g).coeff (keyFin d κ) = ((coefAt g κ : ℚ) : ℂ) :=
  coeff_denot fun _ ht he ↦
    keyFin_inj (validKey_of_mem_cols hg ht) (validKey_of_mem_keys hκ) he

/-- Over `ℂ`, a membership of `t^μ` in the column space solves the reduction system. -/
theorem solves_of_mem_colSpan {μ : List ℕ} (hμ : μ ∈ monos d (s + 1))
    (hmem : MvPolynomial.monomial (keyFin d (μ, [])) (1 : ℂ) ∈ colSpan d s D W) :
    ∃ x : Fin (cols d s D W).length → ℂ, LinAlg.Solves (keys d s D W).length
      (cols d s D W).length (sysMat d s D W) (rhsOf d s D W μ) x := by
  obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
  refine ⟨y, (solves_iff ℂ μ y).2 fun i ↦ ?_⟩
  have hi := congrArg (fun p : MvPolynomial (Fin d ⊕ ℕ) ℂ ↦ p.coeff (keyFin d (keys d s D W)[i])) hy
  simp only [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul_apply, MvPolynomial.coeff_monomial,
    smul_eq_mul] at hi
  have h1 : ∑ j, ((coefAt (cols d s D W)[j] (keys d s D W)[i] : ℚ) : ℂ) * y j =
      ∑ j, y j * (denot ℂ d (cols d s D W)[j]).coeff (keyFin d (keys d s D W)[i]) :=
    Finset.sum_congr rfl fun j _ ↦ by
      simp only [Fin.getElem_fin]
      rw [coeff_denot_col (List.getElem_mem _) (List.getElem_mem _), mul_comm]
  rw [h1, hi]
  have hval : ValidKey d (μ, []) := ⟨(mem_monos.1 hμ).1, List.Pairwise.nil⟩
  have : keyFin d (μ, []) = keyFin d (keys d s D W)[i] ↔ (keys d s D W)[i] = (μ, []) :=
    ⟨fun he ↦ (keyFin_inj hval (validKey_of_mem_keys (List.getElem_mem _)) he).symm,
      fun he ↦ by rw [he]⟩
  simp only [this]

/-- Over `ℂ`, a membership of `t^μ` in the column space makes `LinAlg.chart` return a
solution. -/
theorem chart_isSome {μ : List ℕ} (hμ : μ ∈ monos d (s + 1))
    (hmem : MvPolynomial.monomial (keyFin d (μ, [])) (1 : ℂ) ∈ colSpan d s D W) :
    (LinAlg.chart (keys d s D W).length (cols d s D W).length (sysMat d s D W)
      (rhsOf d s D W μ)).isSome := by
  obtain ⟨x, hx⟩ := solves_of_mem_colSpan hμ hmem
  cases h : LinAlg.chart (keys d s D W).length (cols d s D W).length (sysMat d s D W)
      (rhsOf d s D W μ) with
  | none => exact absurd hx (LinAlg.chart_none h ℂ x)
  | some _ => rfl

/-! ### Over `ℚ`: the reductions at a realization -/

variable {P : ℤ[X]} (βs : Fin d → ℚ)

/-- Every generator of the row space vanishes at a realization. -/
theorem evalPt_denot_gens (hP : IsRealizingM D P) (hb : (bPoly P).map (Int.castRingHom ℚ) =
      ∑ l : Fin d, βs l • sparsePoly (W.getD l [])) {g : List Term} (hg : g ∈ gens d s D W) :
    evalPt βs P (denot ℚ d g) = 0 := by
  simp only [gens, List.mem_append, List.mem_flatMap, List.mem_map] at hg
  rcases hg with ⟨β, hβ, k, -, rfl⟩ | ⟨β, hβ, i, -, k, -, rfl⟩
  · rw [denot_shiftT (mem_monos.1 hβ).1 (g := gRow d D k) fun t ht ↦ by
      rw [fst_of_mem_gRow ht]; simp, denot_gRow, map_mul]
    have := congrArg (fun p ↦ p.coeff k) (map_gPolyA βs hP)
    simp only [coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coeff_zero] at this
    rw [this, mul_zero]
  · rw [denot_shiftT (mem_monos.1 hβ).1 (g := mulP i (fRow d D W k)) fun t ht ↦ by
        obtain ⟨t', ht', h1, -⟩ := fst_of_mem_mulP ht
        rw [h1]
        exact (fst_of_mem_fRow ht').1,
      denot_mulP i (g := fRow d D W k) fun t ht ↦ (fst_of_mem_fRow ht).2, denot_fRow, map_mul,
      map_mul]
    have := congrArg (fun p ↦ p.coeff k) (map_fPolyA βs hP hb)
    simp only [coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coeff_zero] at this
    rw [this, mul_zero, mul_zero]

theorem evalPt_monomial' (κ : Key) (c : ℚ) :
    evalPt βs P (MvPolynomial.monomial (keyFin d κ) c) =
      c * evalPt βs P (MvPolynomial.monomial (keyFin d κ) 1) := by
  have : MvPolynomial.monomial (keyFin d κ) c = c • MvPolynomial.monomial (keyFin d κ) (1 : ℚ) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, smul_eq_mul]

theorem getD_take_of_lt {α : Type*} (l : List α) (d : α) {i n : ℕ} (h : i < n) :
    (l.take n).getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, h]

/-- **The reductions at a realization**: the reduction of `t^μ` takes the value of `t^μ` at the
coordinates `βs` of `b_P`. -/
theorem sum_red (hP : IsRealizingM D P) (hb : (bPoly P).map (Int.castRingHom ℚ) =
      ∑ l : Fin d, βs l • sparsePoly (W.getD l [])) {μ : List ℕ} (hμ : μ ∈ monos d (s + 1))
    (hsome : (LinAlg.chart (keys d s D W).length (cols d s D W).length (sysMat d s D W)
      (rhsOf d s D W μ)).isSome) :
    ∑ a ∈ Finset.range (monos d s).length,
      (red d s D W μ).getD a 0 * monoEval d ((monos d s).getD a []) βs = monoEval d μ βs := by
  obtain ⟨⟨x₀, dirs, free⟩, hch⟩ := Option.isSome_iff_exists.1 hsome
  have hred : red d s D W μ = x₀.take (monos d s).length := by rw [red, hch]
  obtain ⟨hlen, -, -, -, -, -, -, hsol⟩ := LinAlg.chart_some hch
  have hx := (hsol ℚ (fun i ↦ ((vecOf (cols d s D W).length x₀ i : ℚ) : ℚ))).2
    ⟨fun _ ↦ 0, by simp⟩
  rw [solves_iff] at hx
  simp only [Fin.getElem_fin, Rat.cast_id] at hx
  set φ := evalPt βs P with hφ
  have hcol : ∀ j : Fin (cols d s D W).length,
      φ (denot ℚ d (cols d s D W)[(j : ℕ)]) = ∑ i : Fin (keys d s D W).length,
        coefAt (cols d s D W)[(j : ℕ)] (keys d s D W)[(i : ℕ)] *
          φ (MvPolynomial.monomial (keyFin d (keys d s D W)[(i : ℕ)]) 1) := by
    intro j
    rw [denot_eq_sum_keys nodup_keys
      fun t ht ↦ mem_keys_of_mem_cols (List.getElem_mem _) ht, ← Fin.sum_univ_fun_getElem,
      map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [evalPt_monomial', Rat.cast_id]
  -- the value of the combination of the columns, through the system
  have hS1 : ∑ j : Fin (cols d s D W).length,
      vecOf (cols d s D W).length x₀ j * φ (denot ℚ d (cols d s D W)[(j : ℕ)]) =
        monoEval d μ βs := by
    simp only [hcol, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ i : Fin (keys d s D W).length, ∑ j : Fin (cols d s D W).length,
        vecOf (cols d s D W).length x₀ j * (coefAt (cols d s D W)[(j : ℕ)]
          (keys d s D W)[(i : ℕ)] *
            φ (MvPolynomial.monomial (keyFin d (keys d s D W)[(i : ℕ)]) 1)) =
          (if (keys d s D W)[(i : ℕ)] = (μ, []) then 1 else 0) *
            φ (MvPolynomial.monomial (keyFin d (keys d s D W)[(i : ℕ)]) 1) := by
      intro i
      rw [← hx i, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    simp only [this]
    rw [Fin.sum_univ_fun_getElem (keys d s D W) fun κ ↦
      (if κ = (μ, []) then (1 : ℚ) else 0) * φ (MvPolynomial.monomial (keyFin d κ) 1)]
    have hfun : (fun κ : Key ↦ (if κ = (μ, []) then (1 : ℚ) else 0) *
        φ (MvPolynomial.monomial (keyFin d κ) 1)) =
        fun κ ↦ if (μ, []) = κ then φ (MvPolynomial.monomial (keyFin d κ) 1) else 0 := by
      funext κ
      by_cases h : κ = (μ, [])
      · simp [h]
      · simp [h, Ne.symm h]
    rw [hfun, sum_map_ite_of_nodup nodup_keys
      (mem_keys_of_mem_monos hμ), hφ, evalPt_monomial, one_mul]
  -- the same combination, column by column
  have hterm : ∀ j : Fin (cols d s D W).length,
      vecOf (cols d s D W).length x₀ j * φ (denot ℚ d (cols d s D W)[(j : ℕ)]) =
        (fun j : ℕ ↦ x₀.getD j 0 * φ (denot ℚ d ((cols d s D W).getD j []))) j := by
    intro j
    simp only [vecOf, List.getD_eq_getElem _ _ j.isLt]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Fin.sum_univ_eq_sum_range
    (fun j : ℕ ↦ x₀.getD j 0 * φ (denot ℚ d ((cols d s D W).getD j []))), cols,
    List.length_append, Finset.sum_range_add] at hS1
  have hlenm : (monoCols d s).length = (monos d s).length := by simp [monoCols]
  rw [Finset.sum_eq_zero (s := Finset.range (gens d s D W).length), add_zero, hlenm] at hS1
  · rw [← hS1]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha' := Finset.mem_range.1 ha
    have hcolA : (monoCols d s ++ gens d s D W).getD a [] = [(((monos d s)[a], []), 1)] := by
      rw [List.getD_append _ _ _ _ (by rw [hlenm]; exact ha'),
        List.getD_eq_getElem _ _ (by rw [hlenm]; exact ha')]
      simp [monoCols]
    rw [hcolA, hred, getD_take_of_lt _ _ ha', List.getD_eq_getElem _ _ ha']
    congr 1
    simp [denot, hφ, evalPt_monomial]
  · intro x hx'
    rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
      List.getD_eq_getElem _ _ (Finset.mem_range.1 hx'),
      evalPt_denot_gens βs hP hb (List.getElem_mem _), mul_zero]

end Turnpike.Decode.Impl
