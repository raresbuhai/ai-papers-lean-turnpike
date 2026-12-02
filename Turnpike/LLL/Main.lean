module

public import Turnpike.LLL.Spec
public import Turnpike.LLL.PolyRun

/-!
# LLL reduction for a rational inner product (Lemma A.2)

The statements of `Turnpike/LLL/API.lean`, for the implementation
`Turnpike.LLL.Impl.lll` (`Turnpike/LLL/Algorithm.lean`):

* `Impl.lll_spec` (API `lll_spec`): for positive definite `G`, the returned integer matrix `T` is
  unimodular, the returned squared Gram–Schmidt lengths `g` of its columns in the inner product
  `G` are positive with `g_i ≤ 2 g_{i+1}`, a vector whose last nonzero coordinate is the `j`-th
  has squared length at least `z_j² g_j`, and `H_ii ≤ g_i + (1/4) ∑_{j<i} g_j`.
* `Impl.lll_polytime` (API `lll_polytime`): polynomial time on every input.

The algorithm clears denominators (`H = s G`), and runs a bounded number of passes from the
standard basis, each a full size reduction followed by at most one swap of a pair violating the
Lovász condition. All Gram–Schmidt data are exact ratios of integer minors of the current Gram
matrix (`Turnpike/LLL/Minors.lean`). For positive definite input the potential `∏ Δ_t` (a positive
integer) drops by `3/4` per swap (`Turnpike/LLL/Swap.lean`), so the fuel, computed from `d` and the
encoded length of `H`, suffices (`Impl.run_spec`); the entries of every basis stay below the bound
`bmax` that the passes enforce (`Impl.entries_reduced_le`). For polynomial time on every input the
passes keep each stored basis below `bmax` by construction, and the size-reduction coefficients
are bounded by a fold invariant (`Turnpike/LLL/PolyLoop.lean`, `Turnpike/LLL/PolyRun.lean`).
-/

@[expose] public section

open Background

namespace Turnpike.LLL.Impl

open Finset Matrix Turing.MultiTapeTM

/-- **The specification of `Impl.lll`** (the API's `lll_spec`): for positive definite `G` the
returned basis is unimodular, and its squared Gram–Schmidt lengths are positive, satisfy
`g_i ≤ 2 g_{i+1}`, bound the projections from below and bound the diagonal of the new Gram matrix
`H = Tᵀ G T` (size reduction). -/
theorem lll_spec {d : ℕ} {G : QMat} (hG : (matOf d d G).PosDef) :
    let T := intMatOf d d (lll d G).1
    let H := (T.map (Int.cast : ℤ → ℚ))ᵀ * matOf d d G * T.map (Int.cast : ℤ → ℚ)
    let g := vecOf d (lll d G).2
    (T.det = 1 ∨ T.det = -1) ∧ (∀ i, 0 < g i) ∧
      (∀ i j : Fin d, (j : ℕ) = i + 1 → g i ≤ 2 * g j) ∧
      (∀ (z : Fin d → ℚ) (j : Fin d), (∀ i, j < i → z i = 0) → z j ^ 2 * g j ≤ z ⬝ᵥ (H *ᵥ z)) ∧
      (∀ i, H i i ≤ g i + (1 / 4) * ∑ j ∈ Finset.univ.filter (· < i), g j) := by
  intro T H g
  set s := scale d G with hs_def
  set Hz := intGram d G s with hHz
  set B := (run d Hz).1 with hB
  set A := gA d Hz B with hA_def
  have hs : (0 : ℚ) < s := by exact_mod_cast scale_pos d G
  have hPD : IsPD d (qm Hz) := isPD_intGram hG
  obtain ⟨hdet, hred⟩ := run_spec hPD
  have hApd : IsPD d A := isPD_gA hPD (ne_zero_of_unit hdet)
  have hL := hApd.ldl
  have hD := fun t (ht : t < d) ↦ hApd.gsD_pos ht
  have hTq : T.map (Int.cast : ℤ → ℚ) = toM d (qm B) := rfl
  -- the lengths
  have hg : ∀ j : Fin d, g j = gsD A j / s := by
    intro j
    change ((lengths d Hz B s).getD j 0) = _
    rw [lengths, getD_map_range _ _ _ j.isLt, cast_deltas d Hz B (by omega),
      cast_deltas d Hz B (by omega), gsD, ← hA_def]
    field_simp
  -- the Gram matrix
  have hG' : matOf d d G = (s : ℚ)⁻¹ • toM d (qm Hz) := by
    rw [toM_intGram, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  have hH : H = (s : ℚ)⁻¹ • toM d A := by
    change (T.map (Int.cast : ℤ → ℚ))ᵀ * matOf d d G * T.map (Int.cast : ℤ → ℚ) = _
    rw [hTq, hG', Matrix.mul_smul, Matrix.smul_mul, ← toM_congrM]
    congr 1
    ext a b
    exact (gA_agree d Hz B a a.isLt b b.isLt).symm
  have hHij : ∀ i j : Fin d, H i j = A i j / s := by
    intro i j
    rw [hH]
    simp [toM, div_eq_inv_mul]
  refine ⟨?_, fun i ↦ ?_, fun i j hij ↦ ?_, fun z j hz ↦ ?_, fun i ↦ ?_⟩
  · have : ((T.det : ℤ) : ℚ) = (toM d (qm B)).det := by rw [Int.cast_det, hTq]
    rcases hdet with h | h
    · left
      exact_mod_cast this.trans h
    · right
      exact_mod_cast this.trans h
  · rw [hg]
    exact div_pos (hD i i.isLt) hs
  · rw [hg, hg, hij]
    have hk : (i : ℕ) + 1 < d := hij ▸ j.isLt
    have h1 := hred.2 i hk
    have h2 := hred.1 (i + 1) hk i (by omega)
    have h3 : gsMu A (i + 1) i ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (gsMu A (i + 1) i)]
    have h4 := hD i i.isLt
    rw [div_le_iff₀ hs, mul_assoc, div_mul_cancel₀ _ hs.ne']
    nlinarith
  · rw [hg, hH, smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hq := hL.le_qf (fun t ht ↦ (hD t ht).le) j.isLt (x := ofV z) fun t ht htd ↦ by
      simp only [ofV, htd, ↓reduceDIte]
      exact hz ⟨t, htd⟩ ht
    rw [qf_eq_dot, toV_ofV] at hq
    have hzj : ofV z j = z j := by simp [ofV]
    rw [hzj] at hq
    rw [div_eq_inv_mul]
    have hinv : (0 : ℚ) < (s : ℚ)⁻¹ := inv_pos.2 hs
    nlinarith
  · have hsum : ∑ j ∈ Finset.univ.filter (· < i), g j = ∑ t ∈ range i, gsD A t / s := by
      refine (sum_filter_lt (fun t ↦ (lll d G).2.getD t 0) i).trans ?_
      refine sum_congr rfl fun t ht ↦ ?_
      exact hg ⟨t, by simp at ht; omega⟩
    rw [hsum, hHij, hg, hL.diag_eq i.isLt, ← sum_div]
    have h1 : ∑ t ∈ range i, gsMu A i t ^ 2 * gsD A t ≤ ∑ t ∈ range i, 1 / 4 * gsD A t := by
      refine sum_le_sum fun t ht ↦ ?_
      have h2 := hred.1 i i.isLt t (mem_range.1 ht)
      have h3 : gsMu A i t ^ 2 ≤ 1 / 4 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (gsMu A i t)]
      have h4 := hD t (by simp at ht; omega)
      nlinarith
    rw [← mul_sum] at h1
    calc (gsD A i + ∑ t ∈ range i, gsMu A i t ^ 2 * gsD A t) / s
        ≤ (gsD A i + 1 / 4 * ∑ t ∈ range i, gsD A t) / s := by gcongr
      _ = gsD A i / s + 1 / 4 * ((∑ t ∈ range i, gsD A t) / s) := by ring

/-- **`Impl.lll` runs in polynomial time on every input** (the API's `lll_polytime`), with the
dimension in unary and the rationals in lowest terms. -/
theorem lll_polytime :
    ComputableInPolyTime (fun p : ℕ × QMat ↦ lll p.1 p.2) (encPair encUnary encQMat)
      (encPair encZMat encQVec) := by
  have hs := scale_polytime
  have hfst := ComputableInPolyTime.fst encUnary encQMat
  have hsnd := ComputableInPolyTime.snd encUnary encQMat
  have hH : ComputableInPolyTime (fun p : ℕ × QMat ↦ intGram p.1 p.2 (scale p.1 p.2))
      (encPair encUnary encQMat) encZMat :=
    intGram_polytime.comp (g := fun p : ℕ × QMat ↦ (p.1, p.2, scale p.1 p.2))
      (hfst.prod (hsnd.prod hs))
  have hrun : ComputableInPolyTime (fun p : ℕ × QMat ↦ run p.1 (intGram p.1 p.2 (scale p.1 p.2)))
      (encPair encUnary encQMat) (encPair encZMat encBool) :=
    run_polytime.comp (g := fun p : ℕ × QMat ↦ (p.1, intGram p.1 p.2 (scale p.1 p.2)))
      (hfst.prod hH)
  have hB := hrun.fst'
  have hlen : ComputableInPolyTime (fun p : ℕ × QMat ↦ lengths p.1
      (intGram p.1 p.2 (scale p.1 p.2)) (run p.1 (intGram p.1 p.2 (scale p.1 p.2))).1
      (scale p.1 p.2)) (encPair encUnary encQMat) encQVec :=
    lengths_polytime.comp (g := fun p : ℕ × QMat ↦ (p.1, intGram p.1 p.2 (scale p.1 p.2),
      (run p.1 (intGram p.1 p.2 (scale p.1 p.2))).1, scale p.1 p.2))
      (hfst.prod (hH.prod (hB.prod hs)))
  exact hB.prod hlen

end Turnpike.LLL.Impl
