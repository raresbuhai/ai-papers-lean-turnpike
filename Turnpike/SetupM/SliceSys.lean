module

public import Turnpike.DefsM
public import Turnpike.Setup.System

/-!
# The system `InSliceM` as sparse equations

The system of `Turnpike/Setup/SliceSys.lean`, with the identity for `J_G` scaled by `c_L`: the
matrix `G` of the algorithm is `|C|² × |C|²` with natural-number indices numbered by `idxEquiv`,
`E` lists the exponents `u + t` (`u, t ∈ C`) and the exponents of `h` (`Setup.Impl.expList`), and
`sysOfM c L hs` consists of the equations

* `[z^a w^b] N_G = h_a h_b` for `a, b ∈ E`;
* `c_L [z^a w^b] J_G = [z^a] b_G · h_b` for `a, b ∈ E`, with `c_L = h_0` read off the sparse list
  `hs` of `h` (`jgCoefM`);
* `[z^a] b_G = 0` for `a ∈ E` with `h_a = 0`;
* `[z^a] b_G = [z^{2L - a}] b_G` for `a ∈ E` with `a ≤ 2L`;
* `[z^0] b_G = [z^{2L}] b_G = 0`.

Symmetry and the trace `sZero²` are imposed by `InAff` itself. `inAff_sliceSysM` shows that
these equations cut out exactly `InSliceM` over any field of characteristic zero, since all
coefficients of `N_G`, `J_G`, `b_G` and `h` outside `E` vanish (`inSliceM_iff_exps`).
-/

@[expose] public section

open Background

namespace Turnpike.SetupM

open Polynomial Finset Matrix Setup Setup.Impl

namespace Impl

/-- The coefficient of `G_{ij}` in `c [z^a w^b] J_G - hb · [z^a] b_G`. -/
def jgCoefM (cl hb : ℚ) (a b u v s t : ℕ) : ℚ :=
  cl * (if u + t = a ∧ v + s = b then (u : ℚ) - t else 0) - hb * bCoef a u v s t

/-- The system `InSliceM` on `|c|² × |c|²` matrices, for sites `c`, diameter `L` and the sparse
list `hs` of `h`. -/
def sysOfM (c : List ℕ) (L : ℕ) (hs : List (ℕ × ℤ)) : MatSys :=
  ((expList c hs).flatMap fun a ↦ (expList c hs).map fun b ↦
    eqOf c (ngCoef a b) (((sparseCoeff hs a : ℤ) : ℚ) * ((sparseCoeff hs b : ℤ) : ℚ))) ++
  ((expList c hs).flatMap fun a ↦ (expList c hs).map fun b ↦
    eqOf c (jgCoefM ((sparseCoeff hs 0 : ℤ) : ℚ) ((sparseCoeff hs b : ℤ) : ℚ) a b) 0) ++
  ((expList c hs).map fun a ↦
    eqOf c (fun u v s t ↦ if sparseCoeff hs a = 0 then bCoef a u v s t else 0) 0) ++
  ((expList c hs).map fun a ↦
    eqOf c (fun u v s t ↦ if a ≤ 2 * L then bCoef a u v s t - bCoef (2 * L - a) u v s t
      else 0) 0) ++
  [eqOf c (bCoef 0) 0, eqOf c (bCoef (2 * L)) 0]

/-- The system `InSliceM` as sparse equations on `|C|² × |C|²` matrices, numbered by
`idxEquiv`. -/
def sliceSysM (D : List ℕ) : MatSys := sysOfM (candL D) (diam D) (hSparse D)

end Impl

open Impl

variable {D : List ℕ} {K : Type*} [Field K] [CharZero K]

theorem sum_jgCoefM (G : Matrix (Idx D) (Idx D) K) (cl hb : ℚ) (a b : ℕ) :
    ∑ i : Idx D, ∑ j : Idx D, (jgCoefM cl hb a b i.1 i.2 j.1 j.2 : K) * G i j =
      (cl : K) * JG D G a b - (hb : K) * (bGPoly D G).coeff a := by
  rw [← sum_bCoef, JG, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  unfold jgCoefM
  split_ifs <;> push_cast <;> ring

omit [CharZero K] in
/-- `InSliceM` is cut out by comparing coefficients on the exponent list only. -/
theorem inSliceM_iff_exps (G : Matrix (Idx D) (Idx D) K) :
    InSliceM D G ↔ G.IsSymm ∧
      (∀ a ∈ expList (candList D) (hSparse D), ∀ b ∈ expList (candList D) (hSparse D),
        NG D G a b = ((hPoly D).coeff a : K) * ((hPoly D).coeff b : K)) ∧
      (∀ a ∈ expList (candList D) (hSparse D), ∀ b ∈ expList (candList D) (hSparse D),
        ((cL D : ℤ) : K) * JG D G a b = (bGPoly D G).coeff a * ((hPoly D).coeff b : K)) ∧
      G.trace = (sZero D : K) ^ 2 ∧
      (∀ a ∈ expList (candList D) (hSparse D), (hPoly D).coeff a = 0 →
        (bGPoly D G).coeff a = 0) ∧
      (∀ a ∈ expList (candList D) (hSparse D), a ≤ 2 * diam D →
        (bGPoly D G).coeff a = (bGPoly D G).coeff (2 * diam D - a)) ∧
      (bGPoly D G).coeff 0 = 0 ∧ (bGPoly D G).coeff (2 * diam D) = 0 := by
  constructor
  · rintro ⟨hS, hN, hJ, hT, hsupp, hsym, h0, hL⟩
    refine ⟨hS, fun a _ b _ ↦ hN a b, fun a _ b _ ↦ hJ a b, hT, fun a _ ha ↦ ?_,
      fun a _ ↦ hsym a, h0, hL⟩
    by_contra hne
    exact hsupp a hne ha
  · rintro ⟨hS, hN, hJ, hT, hsupp, hsym, h0, hL⟩
    refine ⟨hS, fun a b ↦ ?_, fun a b ↦ ?_, hT, fun a ha ↦ ?_, fun a ha ↦ ?_, h0, hL⟩
    · by_cases hab : a ∈ expList (candList D) (hSparse D) ∧ b ∈ expList (candList D) (hSparse D)
      · exact hN a hab.1 b hab.2
      · rw [NG_eq_zero_of_not_mem G (not_and_or.1 hab)]
        rcases not_and_or.1 hab with h | h
        · rw [coeff_hPoly_eq_zero_of_not_mem h]; simp
        · rw [coeff_hPoly_eq_zero_of_not_mem h]; simp
    · by_cases hab : a ∈ expList (candList D) (hSparse D) ∧ b ∈ expList (candList D) (hSparse D)
      · exact hJ a hab.1 b hab.2
      · rw [JG_eq_zero_of_not_mem G (not_and_or.1 hab), mul_zero]
        rcases not_and_or.1 hab with h | h
        · rw [coeff_bGPoly_eq_zero_of_not_mem G h]; simp
        · rw [coeff_hPoly_eq_zero_of_not_mem h]; simp
    · have haE : a ∈ expList (candList D) (hSparse D) := by
        by_contra h
        exact ha (coeff_bGPoly_eq_zero_of_not_mem G h)
      exact fun h ↦ ha (hsupp a haE h)
    · by_cases haE : a ∈ expList (candList D) (hSparse D)
      · exact hsym a haE ha
      by_cases haE' : 2 * diam D - a ∈ expList (candList D) (hSparse D)
      · have := hsym _ haE' (Nat.sub_le _ _)
        rw [Nat.sub_sub_self ha] at this
        exact this.symm
      · rw [coeff_bGPoly_eq_zero_of_not_mem G haE, coeff_bGPoly_eq_zero_of_not_mem G haE']

/-- The equations `sysOfM` cut out `InSliceM`. -/
theorem inAff_sysOfM_iff
    (G : Matrix (Fin ((candSet D).card * (candSet D).card))
      (Fin ((candSet D).card * (candSet D).card)) K) :
    InAff ((candSet D).card * (candSet D).card) (sZero D ^ 2)
        (sysOfM (candList D) (diam D) (hSparse D)) G ↔
      InSliceM D (G.submatrix (idxEquiv D) (idxEquiv D)) := by
  have hN : ∀ a b, (eqOf (candList D) (ngCoef a b) (((sparseCoeff (hSparse D) a : ℤ) : ℚ) *
      ((sparseCoeff (hSparse D) b : ℤ) : ℚ))).Holds G ↔
      NG D (G.submatrix (idxEquiv D) (idxEquiv D)) a b =
        ((hPoly D).coeff a : K) * ((hPoly D).coeff b : K) := by
    intro a b
    rw [holds_eqOf, sum_ngCoef, sparseCoeff_hSparse_eq, sparseCoeff_hSparse_eq]
    push_cast
    rfl
  have hJ : ∀ a b, (eqOf (candList D) (jgCoefM ((sparseCoeff (hSparse D) 0 : ℤ) : ℚ)
      ((sparseCoeff (hSparse D) b : ℤ) : ℚ) a b) 0).Holds G ↔
      ((cL D : ℤ) : K) * JG D (G.submatrix (idxEquiv D) (idxEquiv D)) a b =
        (bGPoly D (G.submatrix (idxEquiv D) (idxEquiv D))).coeff a * ((hPoly D).coeff b : K) := by
    intro a b
    rw [holds_eqOf, sum_jgCoefM, sparseCoeff_hSparse_eq, sparseCoeff_hSparse_eq, cL]
    push_cast
    rw [sub_eq_zero, mul_comm ((hPoly D).coeff b : K)]
  have hB : ∀ a, (eqOf (candList D) (bCoef a) 0).Holds G ↔
      (bGPoly D (G.submatrix (idxEquiv D) (idxEquiv D))).coeff a = 0 := by
    intro a
    rw [holds_eqOf, sum_bCoef]
    push_cast
    rfl
  have hS : ∀ a, (eqOf (candList D) (fun u v s t ↦ if sparseCoeff (hSparse D) a = 0 then
      bCoef a u v s t else 0) 0).Holds G ↔
      ((hPoly D).coeff a = 0 → (bGPoly D (G.submatrix (idxEquiv D) (idxEquiv D))).coeff a = 0) := by
    intro a
    rw [sparseCoeff_hSparse_eq]
    by_cases h : (hPoly D).coeff a = 0
    · simp only [h, ite_true, true_implies]
      exact hB a
    · rw [holds_eqOf]
      simp [h]
  have hY : ∀ a, (eqOf (candList D) (fun u v s t ↦ if a ≤ 2 * diam D then
      bCoef a u v s t - bCoef (2 * diam D - a) u v s t else 0) 0).Holds G ↔
      (a ≤ 2 * diam D → (bGPoly D (G.submatrix (idxEquiv D) (idxEquiv D))).coeff a =
        (bGPoly D (G.submatrix (idxEquiv D) (idxEquiv D))).coeff (2 * diam D - a)) := by
    intro a
    rw [holds_eqOf]
    by_cases h : a ≤ 2 * diam D
    · simp only [h, ite_true, true_implies]
      push_cast
      simp only [sub_mul, sum_sub_distrib, sum_bCoef]
      exact sub_eq_zero
    · simp [h]
  unfold InAff
  rw [inSliceM_iff_exps, isSymm_submatrix_iff, trace_submatrix_equiv]
  simp only [sysOfM, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map,
    List.forall_mem_cons, hN, hJ, hS, hY, hB, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true, Nat.cast_pow]
  constructor
  · rintro ⟨hS, hT, ⟨⟨⟨hN, hJ⟩, hsupp⟩, hsym⟩, h0, hL⟩
    exact ⟨hS, hN, hJ, hT, hsupp, hsym, h0, hL⟩
  · rintro ⟨hS, hN, hJ, hT, hsupp, hsym, h0, hL⟩
    exact ⟨hS, hT, ⟨⟨⟨hN, hJ⟩, hsupp⟩, hsym⟩, h0, hL⟩

/-- The equations `sliceSysM D` cut out `InSliceM`. -/
theorem inAff_sliceSysM (D : List ℕ) (K : Type) [Field K] [CharZero K]
    (G : Matrix (Fin ((candSet D).card * (candSet D).card))
      (Fin ((candSet D).card * (candSet D).card)) K) :
    InAff ((candSet D).card * (candSet D).card) (sZero D ^ 2) (sliceSysM D) G ↔
      InSliceM D (G.submatrix (idxEquiv D) (idxEquiv D)) := by
  rw [sliceSysM, candL_eq]
  exact inAff_sysOfM_iff G

end Turnpike.SetupM
