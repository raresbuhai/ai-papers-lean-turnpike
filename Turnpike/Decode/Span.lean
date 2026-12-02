module

public import Turnpike.Decode.Rows
public import Turnpike.Decode.Forms

/-!
# The reductions exist over `ℂ` (Lemma 7.3)

With `d = |W|` coordinates, the column space `colSpan` of the reduction system (spanned over `ℂ` by
the monomials `t^β`, `|β| ≤ s`, and the generators `t^β [x^k] G`, `t^β p_i [x^k] F`) contains every
monomial `t^μ` of degree at most `s + 1`, where `s = sBound D` (`monomial_mem_colSpan`). This is
Lemma 7.3 of the paper: at each good root `α_i`, the local computation (`exists_mem_rowSpace`)
puts `q ∏_{k ≤ e_i} (u_i - k)` in the row space, which lies in `colSpan`
(`rowSpace_le_colSpan`); the residue forms `u_i` have independent linear parts, by `GoodRoots`; and
`∑ e_i ≤ s` gives the reductions (`exists_reduction`).
-/

@[expose] public section

open Background

namespace Turnpike.Decode.Impl

open Turnpike Polynomial

variable {d : ℕ} {D : List ℕ} {W : List (List (ℕ × ℚ))}

/-- The polynomials in the coordinates inside `ℂ[t, p]`. -/
noncomputable abbrev ιC (d : ℕ) : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial (Fin d ⊕ ℕ) ℂ :=
  MvPolynomial.rename Sum.inl

/-- `a₀ = 𝒟h / 2`. -/
noncomputable def a0C (D : List ℕ) : ℂ[X] := (1 / 2 : ℂ) • dOp (hC D)

/-- `a_l = W_l / 2`. -/
noncomputable def aLC (d : ℕ) (W : List (List (ℕ × ℚ))) (l : Fin d) : ℂ[X] :=
  (1 / 2 : ℂ) • (sparsePoly (W.getD l [])).map (algebraMap ℚ ℂ)

theorem hPolyA_eq : hPolyA ℂ d D = (hC D).map (algebraMap ℂ (MvPolynomial (Fin d ⊕ ℕ) ℂ)) := by
  rw [hPolyA, hC, Polynomial.map_map]
  congr 1

theorem aPolyA_eq : aPolyA ℂ d D W = aPoly (ιC d) (a0C D) (aLC d W) := by
  have hφ : (algebraMap ℂ (MvPolynomial (Fin d ⊕ ℕ) ℂ)).comp (algebraMap ℚ ℂ) =
      algebraMap ℚ _ := RingHom.ext_rat _ _
  rw [aPolyA, aPoly, a0C, Polynomial.map_smul, dOp_map', ← hPolyA_eq, bPolyA, mul_add,
    Finset.mul_sum, smul_eq_C_mul]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [aLC, Polynomial.map_smul, Polynomial.map_map, hφ, smul_eq_C_mul, MvPolynomial.rename_X,
    tVar]
  simp only [MvPolynomial.algebraMap_eq]
  ring

theorem fPolyA_eq : fPolyA ℂ d D W = fPoly (ιC d) (hC D) (a0C D) (aLC d W) (pPoly ℂ d D) := by
  rw [fPolyA, fPoly, hPolyA_eq, aPolyA_eq]

theorem gPolyA_eq : gPolyA ℂ d D = gPoly (hC D) (pPoly ℂ d D) (qPoly ℂ d D) := by
  rw [gPolyA, gPoly, hPolyA_eq]

/-! ### The structure of the rows -/

theorem fst_of_mem_gRow {k : ℕ} {t : Term} (ht : t ∈ gRow d D k) : t.1.1 = zeroVec d := by
  simp only [gRow, List.mem_append, List.mem_map, List.mem_filter, List.mem_singleton] at ht
  rcases ht with ⟨_, _, rfl⟩ | rfl <;> rfl

theorem fst_of_mem_fRow {k : ℕ} {t : Term} (ht : t ∈ fRow d D W k) :
    t.1.1.length = d ∧ ∃ j, t.1.2 = [j] := by
  simp only [fRow, List.mem_flatMap] at ht
  obtain ⟨j, -, hj⟩ := ht
  split_ifs at hj
  · simp only [List.mem_cons, List.mem_map, List.mem_range] at hj
    rcases hj with rfl | ⟨l, -, rfl⟩
    · exact ⟨length_zeroVec d, j, rfl⟩
    · exact ⟨length_unitVec d l, j, rfl⟩
  · simp at hj

theorem fst_of_mem_mulP {i : ℕ} {g : List Term} {t : Term} (ht : t ∈ mulP i g) :
    ∃ t' ∈ g, t.1.1 = t'.1.1 ∧ t.2 = t'.2 := by
  simp only [mulP, List.mem_map] at ht
  obtain ⟨t', ht', rfl⟩ := ht
  exact ⟨t', ht', rfl, rfl⟩

theorem coeff_eq_zero_of_mem_gRow {k : ℕ} (hk : k ∉ kG D) {t : Term} (ht : t ∈ gRow d D k) :
    t.2 = 0 := by
  have hfil : (pairs D).filter (fun ij ↦ decide (ij.1 + (diam D - ij.2) = k)) = [] := by
    refine List.filter_eq_nil_iff.2 fun ij hij h ↦ hk ?_
    rw [kG, mem_dd, List.mem_append, List.mem_map]
    exact Or.inl ⟨ij, hij, of_decide_eq_true h⟩
  rw [gRow, hfil, List.map_nil, List.nil_append, List.mem_singleton] at ht
  rw [ht, hCoef, sparseCoeff_eq_zero (fun h ↦ hk ?_)]
  · simp
  · rw [kG, mem_dd, List.mem_append]
    exact Or.inr h

theorem coeff_eq_zero_of_mem_fRow {k : ℕ} (hk : k ∉ kF D W) {t : Term} (ht : t ∈ fRow d D W k) :
    t.2 = 0 := by
  simp only [fRow, List.mem_flatMap] at ht
  obtain ⟨j, hj, hjt⟩ := ht
  split_ifs at hjt with hjk
  · have hnot : k - j ∉ (hSparse D).map Prod.fst ++ wExps W := by
      intro h
      refine hk ?_
      rw [kF, mem_dd, List.mem_flatMap]
      exact ⟨k - j, h, List.mem_map.2 ⟨j, hj, by omega⟩⟩
    rw [List.mem_append, not_or] at hnot
    simp only [List.mem_cons, List.mem_map, List.mem_range] at hjt
    rcases hjt with rfl | ⟨l, -, rfl⟩
    · simp [hCoef, sparseCoeff_eq_zero hnot.1]
    · have : k - j ∉ (W.getD l []).map Prod.fst := by
        intro h
        refine hnot.2 ?_
        rw [wExps, mem_dd, List.mem_flatMap]
        refine ⟨W.getD l [], ?_, h⟩
        rw [List.getD_eq_getElem?_getD]
        cases hW : W[l]? with
        | none => simp [hW] at h
        | some w => simpa [hW] using List.mem_of_getElem? hW
      change -sparseCoeff (W.getD l []) (k - j) / 2 = 0
      rw [sparseCoeff_eq_zero this]
      simp
  · simp at hjt

/-! ### The column space -/

/-- The linear forms in the sites. -/
noncomputable def linSpan (d : ℕ) (D : List ℕ) : Submodule ℂ (MvPolynomial (Fin d ⊕ ℕ) ℂ) :=
  Submodule.span ℂ (Set.range fun j : candSet D ↦ pVar ℂ d j)

theorem taylor_qPoly_mem (α : ℂ) (i : ℕ) :
    (taylor (algebraMap ℂ (MvPolynomial (Fin d ⊕ ℕ) ℂ) α) (qPoly ℂ d D)).coeff i ∈
      linSpan d D := by
  rw [qPoly, map_sum, finsetSum_coeff]
  refine Submodule.sum_mem _ fun j hj ↦ ?_
  rw [← C_mul_X_pow_eq_monomial, taylor_C_mul, coeff_C_mul, taylor_X_pow, coeff_X_add_C_pow,
    mul_comm, ← map_pow, ← map_natCast (algebraMap ℂ (MvPolynomial (Fin d ⊕ ℕ) ℂ)), ← map_mul,
    ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)

/-- The space spanned over `ℂ` by the columns of the reduction system. -/
noncomputable def colSpan (d s : ℕ) (D : List ℕ) (W : List (List (ℕ × ℚ))) :
    Submodule ℂ (MvPolynomial (Fin d ⊕ ℕ) ℂ) :=
  Submodule.span ℂ (Set.range fun j : Fin (cols d s D W).length ↦ denot ℂ d (cols d s D W)[j])

theorem denot_mem_colSpan {s : ℕ} {g : List Term} (hg : g ∈ cols d s D W) :
    denot ℂ d g ∈ colSpan d s D W := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩

/-- The monomials `t^β`, `β ∈ monos d m`, in `ℂ[t, p]`. -/
def monoSet (d m : ℕ) : Set (MvPolynomial (Fin d ⊕ ℕ) ℂ) :=
  {x | ∃ β ∈ monos d m, x = MvPolynomial.monomial (keyFin d (β, [])) 1}

theorem ιC_monomial_of_toFin {β : List ℕ} {μ : Fin d →₀ ℕ} (h : toFin d β = μ) (c : ℂ) :
    ιC d (MvPolynomial.monomial μ c) = MvPolynomial.monomial (keyFin d (β, [])) c := by
  rw [MvPolynomial.rename_monomial, keyFin_nil, h]

theorem ιC_mem_span_monoSet {m : ℕ} {q : MvPolynomial (Fin d) ℂ} (hq : q.totalDegree ≤ m) :
    ιC d q ∈ Submodule.span ℂ (monoSet d m) := by
  rw [q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun μ hμ ↦ ?_
  obtain ⟨β, hβ, hβμ⟩ := exists_mem_monos μ ((MvPolynomial.le_totalDegree hμ).trans hq)
  rw [ιC_monomial_of_toFin hβμ, ← mul_one (q.coeff μ), ← smul_eq_mul,
    ← MvPolynomial.smul_monomial]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, hβ, rfl⟩)

theorem monoSet_subset_colSpan (s : ℕ) : monoSet d s ⊆ colSpan d s D W := by
  rintro _ ⟨β, hβ, rfl⟩
  have : denot ℂ d [((β, []), 1)] = MvPolynomial.monomial (keyFin d (β, [])) 1 := by
    simp [denot]
  rw [← this]
  exact denot_mem_colSpan (List.mem_append_left _ (List.mem_map.2 ⟨β, hβ, rfl⟩))

theorem ιC_mem_colSpan {s : ℕ} {q : MvPolynomial (Fin d) ℂ} (hq : q.totalDegree ≤ s) :
    ιC d q ∈ colSpan d s D W :=
  (Submodule.span_le.2 (monoSet_subset_colSpan s)) (ιC_mem_span_monoSet hq)

/-- The row space of Lemma 7.3 lies in the column space. -/
theorem rowSpace_le_colSpan (s : ℕ) :
    rowSpace (ιC d) (hC D) (a0C D) (aLC d W) (pPoly ℂ d D) (qPoly ℂ d D) (linSpan d D) (s + 1) ≤
      colSpan d s D W := by
  refine Submodule.span_le.2 ?_
  rintro x (⟨q, g, hg, hq, rfl⟩ | ⟨q, y, hy, f, hf, hq, rfl⟩)
  · have hmul := Submodule.mul_mem_mul (ιC_mem_span_monoSet hq) hg
    rw [cSpan, Submodule.span_mul_span] at hmul
    refine (Submodule.span_le.2 ?_) hmul
    rintro _ ⟨_, ⟨β, hβ, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
    dsimp only
    rw [← gPolyA_eq, ← denot_gRow]
    by_cases hk : k ∈ kG D
    · rw [← denot_shiftT (mem_monos.1 hβ).1 (g := gRow d D k) fun t ht ↦ by
        rw [fst_of_mem_gRow ht]; simp]
      refine denot_mem_colSpan (List.mem_append_right _ (List.mem_append_left _ ?_))
      exact List.mem_flatMap.2 ⟨β, hβ, List.mem_map.2 ⟨k, hk, rfl⟩⟩
    · rw [denot_eq_zero_of_coeff fun t ht ↦ coeff_eq_zero_of_mem_gRow hk ht, mul_zero]
      exact zero_mem _
  · have hq' : q.totalDegree ≤ s := by omega
    have hmul := Submodule.mul_mem_mul (Submodule.mul_mem_mul (ιC_mem_span_monoSet hq') hy) hf
    rw [linSpan, cSpan, Submodule.span_mul_span, Submodule.span_mul_span] at hmul
    refine (Submodule.span_le.2 ?_) hmul
    rintro _ ⟨_, ⟨_, ⟨β, hβ, rfl⟩, _, ⟨⟨j, hj⟩, rfl⟩, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
    dsimp only
    rw [← fPolyA_eq, ← denot_fRow, mul_assoc]
    by_cases hk : k ∈ kF D W
    · rw [← denot_mulP j (g := fRow d D W k) fun t ht ↦ (fst_of_mem_fRow ht).2,
        ← denot_shiftT (mem_monos.1 hβ).1 (g := mulP j (fRow d D W k)) fun t ht ↦ by
          obtain ⟨t', ht', h1, -⟩ := fst_of_mem_mulP ht
          rw [h1]
          exact (fst_of_mem_fRow ht').1]
      refine denot_mem_colSpan (List.mem_append_right _ (List.mem_append_right _ ?_))
      refine List.mem_flatMap.2 ⟨β, hβ, List.mem_flatMap.2 ⟨j, ?_, List.mem_map.2 ⟨k, hk, rfl⟩⟩⟩
      rw [candList, Finset.mem_sort]
      exact hj
    · rw [denot_eq_zero_of_coeff fun t ht ↦ coeff_eq_zero_of_mem_fRow hk ht, mul_zero, mul_zero]
      exact zero_mem _

/-! ### Lemma 7.3 -/

theorem residue_smul (h b : ℂ[X]) (α c : ℂ) : residue h (c • b) α = c * residue h b α := by
  rw [residue, residue, smul_divByMonic, eval_smul, smul_eq_mul, mul_div_assoc]

/-- **Lemma 7.3**: under good roots, every monomial `t^μ` of degree at most `sBound D + 1` lies in
the column space of the reduction system over `ℂ`. -/
theorem monomial_mem_colSpan {P : ℤ[X]} (hP : IsRealizingM D P)
    (hres : ∀ b ∈ polySpan W,
      IsCentered D b ∧ HasSimpleRealResidues (hC D) (b.map (algebraMap ℚ ℂ)))
    (hgood : GoodRoots D W) {μ : List ℕ} (hμ : μ ∈ monos W.length (sBound D + 1)) :
    MvPolynomial.monomial (keyFin W.length (μ, [])) (1 : ℂ) ∈
      colSpan W.length (sBound D) D W := by
  obtain ⟨α, hroot, hmult, hdet⟩ := hgood
  have hh0 : (hC D).coeff 0 ≠ 0 := by
    have := cL_pos hP
    rw [cL] at this
    rw [hC, coeff_map, eq_intCast, Int.cast_ne_zero]
    omega
  have hh : hC D ≠ 0 := fun h ↦ hh0 (by rw [h, coeff_zero])
  have hα : ∀ i, α i ≠ 0 := by
    intro i h
    have := hroot i
    rw [h, IsRoot, ← coeff_zero_eq_eval_zero] at this
    exact hh0 this
  have hdvd : ∀ i (l : Fin W.length),
      (X - C (α i)) ^ ((hC D).rootMultiplicity (α i) - 1) ∣ aLC W.length W l := by
    intro i l
    have hmem : sparsePoly W[l] ∈ polySpan W := Submodule.subset_span ⟨l, rfl⟩
    have := ((hres _ hmem).2 (α i) (hroot i)).1
    rw [aLC, List.getD_eq_getElem _ _ l.isLt, smul_eq_C_mul]
    exact this.mul_left _
  have hdvd0 : ∀ i, (X - C (α i)) ^ ((hC D).rootMultiplicity (α i) - 1) ∣ a0C D := by
    intro i
    rw [a0C, smul_eq_C_mul, dOp]
    exact ((pow_sub_one_dvd_derivative_of_pow_dvd (pow_rootMultiplicity_dvd _ _)).mul_left
      _).mul_left _
  choose c hc using fun i ↦ exists_mem_rowSpace (ιC W.length) (hC D) (a0C D) (aLC W.length W)
    (pPoly ℂ _ D) (qPoly ℂ _ D) (α i) (hα i) hh (hroot i) (hdvd0 i) (hdvd i) (linSpan _ D)
    (taylor_qPoly_mem (α i))
  set r : Matrix (Fin W.length) (Fin W.length) ℂ :=
    Matrix.of fun i l ↦ residue (hC D) (aLC W.length W l) (α i)
  have hr : r.det ≠ 0 := by
    have : r = (1 / 2 : ℂ) • Matrix.of fun i j : Fin W.length ↦
        residue (hC D) ((sparsePoly W[j]).map (algebraMap ℚ ℂ)) (α i) := by
      ext i l
      simp only [r, aLC, Matrix.of_apply, Matrix.smul_apply, residue_smul, smul_eq_mul,
        List.getD_eq_getElem _ _ l.isLt]
      rfl
    rw [this, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hdet
  have hf : (MvPolynomial.monomial (toFin W.length μ) (1 : ℂ)).totalDegree ≤ sBound D + 1 := by
    rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, sum_toFin (mem_monos.1 hμ).1]
    exact (mem_monos.1 hμ).2
  obtain ⟨R, hR, hfR⟩ := exists_reduction
    ((colSpan W.length (sBound D) D W).comap (ιC W.length).toLinearMap)
    (fun i ↦ (hC D).rootMultiplicity (α i)) c r hr (by omega)
    (fun i q hq ↦ rowSpace_le_colSpan _ (hc i q _ hq)) hf
  rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, map_sub] at hfR
  have hsum := Submodule.add_mem _ hfR (ιC_mem_colSpan (D := D) (W := W) (by omega :
    R.totalDegree ≤ sBound D))
  rwa [sub_add_cancel, ιC_monomial_of_toFin rfl] at hsum

end Turnpike.Decode.Impl
