module

public import Turnpike.Decode.Rows

/-!
# The rows vanish at a realization

Let `P` be a realizing polynomial and `βs` coordinates of `b_P` on `W`
(`b_P = ∑_l βs_l W_l`). Evaluating the coordinates at `βs` and the site variables at the
multiplicities `p_j = [x^j] P` (`evalPt`) turns the polynomials `P`, `P^#`, `h` and `a(t)` of
`Turnpike/Decode/Rows.lean` into `P`, its reversal, `h` and `(𝒟h + b_P) / 2`; since
`a P = h 𝒟P` and `P P^# = h`, the polynomials `F` and `G` vanish (`map_fPolyA`, `map_gPolyA`), and
so does every generator of the row space (`evalPt_denot_gens`). A monomial `t^β` evaluates to
`∏_l βs_l^{β_l}` (`evalPt_monomial`).
-/

@[expose] public section

open Background

namespace Turnpike.Decode.Impl

open Turnpike Polynomial

variable {d : ℕ}

/-- The value of a monomial `t^β` at `βs`. -/
def monoEval (d : ℕ) (β : List ℕ) (βs : Fin d → ℚ) : ℚ := ∏ l : Fin d, βs l ^ β.getD l 0

/-- Evaluation at the coordinates `βs` and the multiplicities of `P`. -/
noncomputable def evalPt (βs : Fin d → ℚ) (P : ℤ[X]) : MvPolynomial (Fin d ⊕ ℕ) ℚ →ₐ[ℚ] ℚ :=
  MvPolynomial.aeval (Sum.elim βs fun j ↦ (P.coeff j : ℚ))

theorem le_diam_of_mem_candSet {D : List ℕ} {j : ℕ} (hj : j ∈ candSet D) : j ≤ diam D := by
  simp only [candSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_filter, Finset.mem_range] at hj
  omega

theorem evalPt_monomial (βs : Fin d → ℚ) (P : ℤ[X]) (β : List ℕ) (c : ℚ) :
    evalPt βs P (MvPolynomial.monomial (keyFin d (β, [])) c) = c * monoEval d β βs := by
  rw [evalPt, MvPolynomial.aeval_monomial, keyFin_nil, Finsupp.prod_mapDomain_index (by simp)
    (fun _ _ _ ↦ pow_add _ _ _), Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp [monoEval, toFin_apply]

theorem monoEval_incr (βs : Fin d → ℚ) {β : List ℕ} (hβ : β.length = d) {l : ℕ} (hl : l < d) :
    monoEval d (incr d β l) βs = βs ⟨l, hl⟩ * monoEval d β βs := by
  have hlen : β.length = (unitVec d l).length := by simp [hβ]
  have h : ∀ m : Fin d, (incr d β l).getD m 0 = β.getD m 0 + if (m : ℕ) = l then 1 else 0 := by
    intro m
    rw [incr, getD_tAdd hlen, getD_unitVec]
    simp [m.isLt]
  simp only [monoEval, h, pow_add, Finset.prod_mul_distrib]
  rw [mul_comm]
  congr 1
  rw [Finset.prod_eq_single ⟨l, hl⟩]
  · simp
  · intro m _ hm
    have : (m : ℕ) ≠ l := fun h ↦ hm (Fin.ext h)
    simp [this]
  · simp

variable {D : List ℕ} {W : List (List (ℕ × ℚ))} {P : ℤ[X]} (βs : Fin d → ℚ)

theorem map_pPoly (hP : IsRealizingM D P) :
    (pPoly ℚ d D).map (evalPt βs P).toRingHom = P.map (Int.castRingHom ℚ) := by
  ext n
  rw [pPoly, Polynomial.map_sum, finsetSum_coeff, coeff_map]
  simp only [map_monomial, coeff_monomial_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, pVar,
    evalPt, MvPolynomial.aeval_X, Sum.elim_inr]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · have : P.coeff n = 0 := by
      by_contra h
      exact hn (mem_candSet_of_coeff_ne_zeroM hP h)
    simp [this]

theorem map_qPoly (hP : IsRealizingM D P) :
    (qPoly ℚ d D).map (evalPt βs P).toRingHom = P.reverse.map (Int.castRingHom ℚ) := by
  ext n
  rw [qPoly, Polynomial.map_sum, finsetSum_coeff, coeff_map, coeff_reverse, hP.2.2.1]
  simp only [map_monomial, coeff_monomial_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, pVar,
    evalPt, MvPolynomial.aeval_X, Sum.elim_inr]
  by_cases hn : n ≤ diam D
  · rw [revAt_le hn]
    have hcongr : ∀ j ∈ candSet D, (if diam D - j = n then (P.coeff j : ℚ) else 0) =
        if j = diam D - n then (P.coeff j : ℚ) else 0 := by
      intro j hj
      have := le_diam_of_mem_candSet hj
      by_cases h : j = diam D - n
      · rw [ite_eq_left (by omega), ite_eq_left h]
      · rw [ite_eq_right (by omega), ite_eq_right h]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · have : P.coeff (diam D - n) = 0 := by
        by_contra h
        exact hm (mem_candSet_of_coeff_ne_zeroM hP h)
      simp [this]
  · rw [revAt_eq_self_of_lt (by omega),
      coeff_eq_zero_of_natDegree_lt (by rw [hP.2.2.1]; omega)]
    refine (Finset.sum_eq_zero fun j hj ↦ ?_).trans (by simp)
    have := le_diam_of_mem_candSet hj
    exact ite_eq_right (by omega)

theorem map_hPolyA :
    (hPolyA ℚ d D).map (evalPt βs P).toRingHom = (hPoly D).map (Int.castRingHom ℚ) := by
  rw [hPolyA, Polynomial.map_map]
  congr 1
  exact RingHom.ext_int _ _

theorem map_bPolyA (hb : (bPoly P).map (Int.castRingHom ℚ) =
      ∑ l : Fin d, βs l • sparsePoly (W.getD l [])) :
    (bPolyA ℚ d W).map (evalPt βs P).toRingHom = (bPoly P).map (Int.castRingHom ℚ) := by
  rw [hb, bPolyA, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Polynomial.map_mul, map_C, Polynomial.map_map, smul_eq_C_mul]
  congr 1
  · simp [tVar, evalPt]
  · have : (evalPt βs P).toRingHom.comp (algebraMap ℚ (MvPolynomial (Fin d ⊕ ℕ) ℚ)) =
        RingHom.id ℚ := RingHom.ext_rat _ _
    rw [this, Polynomial.map_id]

/-- `F` vanishes at a realization. -/
theorem map_fPolyA (hP : IsRealizingM D P) (hb : (bPoly P).map (Int.castRingHom ℚ) =
      ∑ l : Fin d, βs l • sparsePoly (W.getD l [])) :
    (fPolyA ℚ d D W).map (evalPt βs P).toRingHom = 0 := by
  have h1 := congrArg (Polynomial.map (Int.castRingHom ℚ)) (bPoly_add_dOp_hPolyM hP)
  have h2 := congrArg (Polynomial.map (Int.castRingHom ℚ)) hP.2.2.2.2
  simp only [Polynomial.map_add, Polynomial.map_mul, dOp_map', Polynomial.map_ofNat] at h1 h2
  have hc : (C (MvPolynomial.C (1 / 2 : ℚ))).map (evalPt βs P).toRingHom = C (1 / 2 : ℚ) := by
    simp [evalPt]
  have h3 : (C (1 / 2 : ℚ) : ℚ[X]) * 2 = 1 := by
    rw [← C_ofNat, ← C_mul]
    norm_num
  rw [fPolyA, aPolyA, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_mul, Polynomial.map_add, dOp_map', dOp_map', map_pPoly βs hP,
    map_hPolyA, map_bPolyA βs hb, hc, add_comm (dOp _), h1, ← h2]
  linear_combination (-(dOp (P.map (Int.castRingHom ℚ)) * P.reverse.map (Int.castRingHom ℚ) *
    P.map (Int.castRingHom ℚ))) * h3

/-- `G` vanishes at a realization. -/
theorem map_gPolyA (hP : IsRealizingM D P) :
    (gPolyA ℚ d D).map (evalPt βs P).toRingHom = 0 := by
  rw [gPolyA, Polynomial.map_sub, Polynomial.map_mul, map_pPoly βs hP, map_qPoly βs hP,
    map_hPolyA, ← Polynomial.map_mul, hP.2.2.2.2, sub_self]

end Turnpike.Decode.Impl
