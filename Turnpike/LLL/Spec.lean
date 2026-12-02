module

public import Turnpike.LLL.Correct
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The input of `lll`

The input `G` (positive definite) becomes the integer matrix `H = s G`, `s` the product of the
denominators of its entries (`qm_intGram`), and `H` is positive definite (`isPD_intGram`).
`sum_filter_lt` converts the sums over `Fin d` of the specification to sums over ranges.

With these, `Impl.lll_spec` (`Turnpike/LLL/Main.lean`) follows from `run_spec`: the final basis
`T` is unimodular and `3/4`-LLL-reduced, its Gram matrix for `G` is `A / s` with `A = Tᵀ H T`, and
the Gram–Schmidt factorization `A = L D Lᵀ` (`IsPD.ldl`) gives the stated consequences.
-/

@[expose] public section

open Background

namespace Turnpike.LLL.Impl

open Finset Matrix

variable {d : ℕ} {G : QMat}

theorem num_mul_of_den_dvd {q : ℚ} {s : ℤ} (h : (q.den : ℤ) ∣ s) :
    ((((s : ℚ) * q).num : ℤ) : ℚ) = s * q := by
  obtain ⟨m, rfl⟩ := h
  have : ((q.den * m : ℤ) : ℚ) * q = ((m * q.num : ℤ) : ℚ) := by
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  rw [this, Rat.num_intCast]

theorem den_dvd_scale {a b : ℕ} (ha : a < d) (hb : b < d) :
    ((entQ G a b).den : ℤ) ∣ scale d G := by
  unfold scale
  refine dvd_trans (List.dvd_prod (List.mem_map.2 ⟨b, List.mem_range.2 hb, rfl⟩))
    (List.dvd_prod (List.mem_map.2 ⟨a, List.mem_range.2 ha, rfl⟩))

theorem scale_pos (d : ℕ) (G : QMat) : 0 < scale d G := by
  unfold scale
  refine List.prod_pos fun x hx ↦ ?_
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
  refine List.prod_pos fun y hy ↦ ?_
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
  exact_mod_cast (entQ G a b).den_pos

theorem qm_intGram {a b : ℕ} (ha : a < d) (hb : b < d) :
    qm (intGram d G (scale d G)) a b = scale d G * entQ G a b := by
  simp only [qm, intGram, ent_tab _ ha hb]
  exact num_mul_of_den_dvd (den_dvd_scale ha hb)

theorem toM_intGram (d : ℕ) (G : QMat) :
    toM d (qm (intGram d G (scale d G))) = (scale d G : ℚ) • matOf d d G := by
  ext a b
  simp only [toM, Matrix.of_apply, qm_intGram a.isLt b.isLt, Matrix.smul_apply, smul_eq_mul]
  rfl

theorem isPD_intGram (hG : (matOf d d G).PosDef) : IsPD d (qm (intGram d G (scale d G))) := by
  have hs : (0 : ℚ) < scale d G := by exact_mod_cast scale_pos d G
  refine ⟨fun a ha b hb ↦ ?_, fun x ⟨a, ha, hx⟩ ↦ ?_⟩
  · rw [qm_intGram ha hb, qm_intGram hb ha]
    have := hG.isHermitian.apply ⟨a, ha⟩ ⟨b, hb⟩
    simp only [star_trivial] at this
    change _ * matOf d d G ⟨a, ha⟩ ⟨b, hb⟩ = _ * matOf d d G ⟨b, hb⟩ ⟨a, ha⟩
    rw [this]
  · rw [qf_eq_dot, toM_intGram, smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hx' : toV d x ≠ 0 := fun h ↦ hx (by simpa [toV] using congrFun h ⟨a, ha⟩)
    have := hG.dotProduct_mulVec_pos hx'
    simp only [star_trivial] at this
    positivity

theorem sum_filter_lt (f : ℕ → ℚ) (i : Fin d) :
    ∑ j ∈ univ.filter (· < i), f j = ∑ t ∈ range i, f t := by
  rw [sum_filter]
  simp_rw [Fin.lt_def]
  rw [Fin.sum_univ_eq_sum_range (fun t ↦ if t < (i : ℕ) then f t else 0), ← sum_filter]
  congr 1
  ext t
  simp only [mem_filter, mem_range]
  omega

end Turnpike.LLL.Impl
