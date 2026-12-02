module

public import Turnpike.Decode.Reduce
public import Turnpike.Decode.Recover

/-!
# Completeness of the decoder

For a realizing polynomial `P` with `b_P` in the span of `W`, under good roots and the cap
`|W| ≤ sBound D`, the decoder lists the sites of `P` (`sitesOf_mem_decode`):

1. write `b_P = ∑_l βs_l W_l`;
2. by Lemma 7.3 (`monomial_mem_colSpan`) every reduction system is solvable, and its solution is
   exact at `βs` (`sum_red`);
3. so `λ(βs)` is a root of the characteristic polynomial of the multiplication matrix
   (`eval_charpoly_lam`), and it is the natural number `r < β₀^{|E|}` whose digits are the
   coefficients of `b_P` shifted by `H` (`lamAt_eq_ofDigits`, `ofDigits_lt`), hence listed by
   `intRoots`;
4. the digits of `r` give back `b_P` (`digitsOf_ofDigits`), and the system for the sites returns
   the multiplicities of `P` (`decodeRoot_eq`).

The theorem is restated as `mem_decode` in `Turnpike/Decode/Main.lean`.
-/

@[expose] public section

open Background

namespace Turnpike.Decode.Impl

open Turnpike Polynomial

theorem sparseCoeff_zip_map {E : List ℕ} (hE : E.Nodup) (f : ℕ → ℚ) (e : ℕ) :
    sparseCoeff (E.zip (E.map f)) e = if e ∈ E then f e else 0 := by
  rw [zip_map_self]
  induction E with
  | nil => simp [sparseCoeff]
  | cons a E ih =>
    rw [List.nodup_cons] at hE
    rw [List.map_cons, sparseCoeff_cons, ih hE.2]
    by_cases ha : a = e
    · subst ha
      simp [hE.1]
    · by_cases he : e ∈ E
      · simp [ha, he]
      · simp [ha, he, Ne.symm ha]

variable {D : List ℕ} {W : List (List (ℕ × ℚ))} {P : ℤ[X]}

theorem nodup_wExps : (wExps W).Nodup := nodup_dd _

theorem coeff_bP_eq_zero {d : ℕ} {βs : Fin d → ℚ} (hb : (bPoly P).map (Int.castRingHom ℚ) =
      ∑ l : Fin d, βs l • sparsePoly (W.getD l [])) {e : ℕ} (he : e ∉ wExps W) :
    (bPoly P).coeff e = 0 := by
  have := coeff_bP βs hb (e := e)
  rw [Finset.sum_eq_zero fun l _ ↦ ?_] at this
  · exact_mod_cast this
  · rw [sparseCoeff_eq_zero, mul_zero]
    intro h
    refine he ?_
    rw [wExps, mem_dd, List.mem_flatMap]
    refine ⟨W.getD l [], ?_, h⟩
    rw [List.getD_eq_getElem?_getD]
    cases hW : W[(l : ℕ)]? with
    | none => simp [hW] at h
    | some w => simpa [hW] using List.mem_of_getElem? hW

/-- **Completeness of the decoder.** -/
theorem sitesOf_mem_decode {D : List ℕ} {W : List (List (ℕ × ℚ))} {P : ℤ[X]} (hL : 0 < diam D)
    (hP : IsRealizingM D P) (hW : LinearIndependent ℚ fun k : Fin W.length ↦ sparsePoly W[k])
    (hres : ∀ b ∈ polySpan W,
      IsCentered D b ∧ HasSimpleRealResidues (hC D) (b.map (algebraMap ℚ ℂ)))
    (hcap : W.length ≤ sBound D) (hgood : GoodRoots D W)
    (hb : (bPoly P).map (Int.castRingHom ℚ) ∈ polySpan W) :
    sitesOf D P ∈ decode D W := by
  -- the independence of `W` is not needed: good roots imply it
  have _ := hW
  have hdim : dim D W = W.length := min_eq_left hcap
  rw [decode, ite_eq_left hcap, hdim]
  set s := sBound D
  -- the coordinates of `b_P`
  obtain ⟨βs, hβs⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hb
  have hb' : (bPoly P).map (Int.castRingHom ℚ) =
      ∑ l : Fin W.length, βs l • sparsePoly (W.getD l []) := by
    rw [← hβs]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [List.getD_eq_getElem _ _ l.isLt]; rfl
  -- the reductions are exact at `βs`
  have hR : RedExact W.length s D W βs := fun μ hμ ↦
    sum_red βs hP hb' hμ (chart_isSome hμ (monomial_mem_colSpan hP hres hgood hμ))
  -- the root
  set r := Nat.ofDigits (base D) (digitList D W P)
  have hroot : hornerEval (charCoefs (monos W.length s).length (mMat W.length s D W)) r = 0 := by
    rw [hornerEval_charCoefs, ← lamAt_eq_ofDigits βs hP hb']
    exact eval_charpoly_lam βs hR
  have hr : r ∈ intRoots (charCoefs (monos W.length s).length (mMat W.length s D W))
      (base D ^ (wExps W).length) :=
    mem_intRoots (exists_ne_zero_charCoefs _ _) (ofDigits_lt hL hP) hroot
  -- the decoded site list
  have hbr : ∀ e ∈ (bOf D W r).map Prod.fst, e ∈ wExps W := by
    intro e he
    simp only [bOf, List.mem_map] at he
    obtain ⟨p, hp, rfl⟩ := he
    exact (List.of_mem_zip hp).1
  have hbP : sparsePoly (bOf D W r) = (bPoly P).map (Int.castRingHom ℚ) := by
    ext e
    rw [coeff_sparsePoly, bOf, digitsOf_ofDigits hP, sparseCoeff_zip_map nodup_wExps,
      coeff_map, eq_intCast]
    split_ifs with he
    · rfl
    · rw [coeff_bP_eq_zero hb' he, Int.cast_zero]
  exact List.mem_filterMap.2 ⟨r, hr, decodeRoot_eq hP hbr hbP⟩

end Turnpike.Decode.Impl
