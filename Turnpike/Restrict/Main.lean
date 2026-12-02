module

public import Turnpike.Restrict.Loop
public import Turnpike.Restrict.PolyTime

/-!
# Proposition 5.1: restricting a matrix system while preserving integral vectors

The statements of `Turnpike/Restrict/API.lean`, for the implementation `Impl.restrict`
(`Turnpike/Restrict/Algorithm.lean`):

* `Impl.restrict_none`: `none` only if no integral `v` has `v vᵀ ∈ 𝒜`;
* `Impl.restrict_some`: an answer `(B, G_*)` has every such `v` in the span of `B`, `G_* ∈ 𝒜`,
  `G_*` supported on that span and positive definite on it;
* `Impl.restrict_polytime`: polynomial time on every input.

`Impl.spanOf` is the interface's `Restrict.spanOf`, with the same definition.

The loop ends after `m + 1` rounds in a stopping round with the invariant
(`Turnpike.Restrict.restrict_eq_result`), whose answer is correct (`Turnpike.Restrict.next_none`).
The cost is `Turnpike.Restrict.loop_polytime` followed by the final round.
-/

@[expose] public section

open Background

namespace Turnpike.Restrict.Impl

open Turing.MultiTapeTM Matrix

/-- The span of the integer vectors `B` (of length `m`), in `ℚ^m`. -/
def spanOf (m : ℕ) (B : ZMat) : Submodule ℚ (Fin m → ℚ) :=
  Submodule.span ℚ (Set.range fun w : Fin B.length ↦ fun i ↦ ((intVecOf m B[w] i : ℤ) : ℚ))

end Turnpike.Restrict.Impl

end

public section

open Background

namespace Turnpike.Restrict.Impl

open Turing.MultiTapeTM Matrix

/-- `none` only if no integral `v` has `v vᵀ ∈ 𝒜`. -/
theorem restrict_none {m T₀ : ℕ} {eqs : MatSys} (hT₀ : 0 < T₀) (h : restrict m T₀ eqs = none)
    (v : Fin m → ℤ) :
    ¬ InAff m T₀ eqs (vecMulVec (fun i ↦ (v i : ℚ)) (fun i ↦ (v i : ℚ))) := by
  obtain ⟨hinv, hnext, heq⟩ := restrict_eq_result (m := m) (T₀ := T₀) (eqs := eqs)
  rw [heq] at h
  exact (next_none hT₀ hinv hnext).1 h v

/-- The two conclusions of Proposition 5.1. -/
theorem restrict_some {m T₀ : ℕ} {eqs : MatSys} {B : ZMat} {Gs : QMat} (hT₀ : 0 < T₀)
    (h : restrict m T₀ eqs = some (B, Gs)) :
    (∀ v : Fin m → ℤ, InAff m T₀ eqs (vecMulVec (fun i ↦ (v i : ℚ)) (fun i ↦ (v i : ℚ))) →
        (fun i ↦ (v i : ℚ)) ∈ spanOf m B) ∧
      InAff m T₀ eqs (matOf m m Gs) ∧
      (∀ x : Fin m → ℚ, (∀ w ∈ B, ∑ i, ((intVecOf m w i : ℤ) : ℚ) * x i = 0) →
        matOf m m Gs *ᵥ x = 0) ∧
      (∀ x ∈ spanOf m B, x ≠ 0 → 0 < x ⬝ᵥ (matOf m m Gs *ᵥ x)) := by
  obtain ⟨hinv, hnext, heq⟩ := restrict_eq_result (m := m) (T₀ := T₀) (eqs := eqs)
  rw [heq] at h
  obtain ⟨rfl, h1, h2, h3⟩ := (next_none hT₀ hinv hnext).2 B Gs h
  refine ⟨fun v hv ↦ ?_, h1, h2, h3⟩
  obtain ⟨z, hz⟩ := hinv.cover v hv
  rw [hz, bmat_mulVec]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Polynomial time on every input. -/
theorem restrict_polytime :
    ComputableInPolyTime (fun p : ℕ × ℕ × MatSys ↦ restrict p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary encMatSys)) (encOption (encPair encZMat encQMat)) := by
  have h := result_polytime.comp (ComputableInPolyTime.id'.prod loop_polytime)
  exact h

end Turnpike.Restrict.Impl
