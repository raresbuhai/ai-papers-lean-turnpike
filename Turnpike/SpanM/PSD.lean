module

public import Turnpike.SpanM.Flat
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Perturbing a positive definite matrix on its support

Let `G` be a symmetric rational matrix supported on `U = span B` and positive definite on `U`,
and `H` a symmetric rational matrix supported on `U`. Then `G + t H` is positive semidefinite (as a
real matrix) for a small rational `t > 0` (`exists_posSemidef_add_smul`).

* Every `x` decomposes as `u + r` with `u ∈ U` and `r ⊥ U` (`exists_decomp`, from Mathlib's
  orthogonal complements for the dot product, which is anisotropic over `ℚ`). For `M` symmetric
  and supported on `U`, `xᵀ M x = uᵀ M u` (`quad_eq_of_supported`).
* In a `G`-orthogonal basis `v` of `U` (`LinearMap.BilinForm.exists_orthogonal_basis`), with
  `u = ∑ cᵢ vᵢ` and `γᵢ = vᵢᵀ G vᵢ > 0`: `uᵀ G u = ∑ cᵢ² γᵢ` and
  `|uᵀ H u| ≤ 2 (∑ cᵢ²) ∑ᵢⱼ |vᵢᵀ H vⱼ|`, so `|uᵀ H u| ≤ C uᵀ G u` (`exists_bound`), and
  `t = 1/(C + 1)` works over `ℚ`.
* A rational matrix that is positive semidefinite on rational vectors is positive semidefinite on
  real vectors, by density of `ℚ^m` in `ℝ^m` (`posSemidef_map_of_rat`).
-/

@[expose] public section

open Background

namespace Turnpike.SpanM.Impl

open Matrix

/-- Orthogonal decomposition along a subspace of `ℚ^m`. -/
theorem exists_decomp {m : ℕ} (U : Submodule ℚ (Fin m → ℚ)) (x : Fin m → ℚ) :
    ∃ u ∈ U, ∀ n ∈ U, n ⬝ᵥ (x - u) = 0 := by
  let β : LinearMap.BilinForm ℚ (Fin m → ℚ) := Matrix.toBilin' 1
  have hβ : ∀ x y, β x y = x ⬝ᵥ y := fun x y ↦ by simp [β, Matrix.toBilin'_apply']
  have hrefl : β.IsRefl := fun x y h ↦ by rw [hβ] at h ⊢; rwa [dotProduct_comm]
  have hnd : (β.restrict U).Nondegenerate := by
    refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · have := hu u
      simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, hβ] at this
      exact Subtype.ext (dotProduct_self_eq_zero.1 this)
    · have := hu u
      simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, hβ] at this
      exact Subtype.ext (dotProduct_self_eq_zero.1 this)
  have hc := LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hrefl hnd
  have hx : x ∈ U ⊔ β.orthogonal U := hc.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨u, hu, r, hr, rfl⟩ := Submodule.mem_sup.1 hx
  refine ⟨u, hu, fun n hn ↦ ?_⟩
  rw [add_sub_cancel_left, ← hβ]
  exact LinearMap.BilinForm.mem_orthogonal_iff.1 hr n hn

/-- A bound of the quadratic form of `H` by that of `G` on `U`. -/
theorem exists_bound {m : ℕ} (U : Submodule ℚ (Fin m → ℚ)) (G H : Matrix (Fin m) (Fin m) ℚ)
    (hG : G.IsSymm) (hpd : ∀ x ∈ U, x ≠ 0 → 0 < x ⬝ᵥ (G *ᵥ x)) :
    ∃ C : ℚ, 0 ≤ C ∧ ∀ u ∈ U, |u ⬝ᵥ (H *ᵥ u)| ≤ C * (u ⬝ᵥ (G *ᵥ u)) := by
  let g : LinearMap.BilinForm ℚ U := (Matrix.toBilin' G).restrict U
  let h' : LinearMap.BilinForm ℚ U := (Matrix.toBilin' H).restrict U
  have hg : ∀ x y : U, g x y = (x : Fin m → ℚ) ⬝ᵥ (G *ᵥ y) := fun x y ↦ by
    simp [g, Matrix.toBilin'_apply']
  have hh : ∀ x y : U, h' x y = (x : Fin m → ℚ) ⬝ᵥ (H *ᵥ y) := fun x y ↦ by
    simp [h', Matrix.toBilin'_apply']
  have hsymm : g.IsSymm := ⟨fun x y ↦ by
    rw [hg, hg, dotProduct_mulVec, ← mulVec_transpose, hG.eq, dotProduct_comm]⟩
  obtain ⟨v, hv⟩ :=
    LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.1 hsymm)
  have hγ : ∀ i, 0 < g (v i) (v i) := fun i ↦ by
    rw [hg]
    exact hpd _ (v i).property (fun h0 ↦ v.ne_zero i (Subtype.ext h0))
  have hexp : ∀ (b : LinearMap.BilinForm ℚ U) (c : Fin (Module.finrank ℚ U) → ℚ),
      b (∑ i, c i • v i) (∑ j, c j • v j) = ∑ i, ∑ j, c i * c j * b (v i) (v j) := by
    intro b c
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  refine ⟨2 * (∑ i, ∑ j, |h' (v i) (v j)|) * ∑ k, (g (v k) (v k))⁻¹, ?_, fun u hu ↦ ?_⟩
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ inv_nonneg.2 (hγ k).le)
  set c := v.repr ⟨u, hu⟩
  have hu' : (⟨u, hu⟩ : U) = ∑ i, c i • v i := (v.sum_repr _).symm
  have hgu : u ⬝ᵥ G *ᵥ u = ∑ i, c i ^ 2 * g (v i) (v i) := by
    rw [show u ⬝ᵥ G *ᵥ u = g ⟨u, hu⟩ ⟨u, hu⟩ from (hg ⟨u, hu⟩ ⟨u, hu⟩).symm, hu', hexp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [hv hj.symm]; ring) (by simp)]
    ring
  have hhu : u ⬝ᵥ H *ᵥ u = ∑ i, ∑ j, c i * c j * h' (v i) (v j) := by
    rw [show u ⬝ᵥ H *ᵥ u = h' ⟨u, hu⟩ ⟨u, hu⟩ from (hh ⟨u, hu⟩ ⟨u, hu⟩).symm, hu', hexp]
  set N := ∑ i, c i ^ 2
  have hcN : ∀ i, c i ^ 2 ≤ N := fun i ↦
    Finset.single_le_sum (f := fun j ↦ c j ^ 2) (fun j _ ↦ sq_nonneg (c j)) (Finset.mem_univ i)
  have h1 : |u ⬝ᵥ H *ᵥ u| ≤ 2 * N * ∑ i, ∑ j, |h' (v i) (v j)| := by
    rw [hhu, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have := hcN i
    have := hcN j
    nlinarith [sq_abs (c i), sq_abs (c j), sq_nonneg (|c i| - |c j|)]
  have h2 : N ≤ (u ⬝ᵥ G *ᵥ u) * ∑ k, (g (v k) (v k))⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← div_eq_mul_inv, le_div_iff₀ (hγ k), hgu]
    exact Finset.single_le_sum (f := fun i ↦ c i ^ 2 * g (v i) (v i))
      (fun i _ ↦ mul_nonneg (sq_nonneg _) (hγ i).le) (Finset.mem_univ k)
  have hη : 0 ≤ ∑ i, ∑ j, |h' (v i) (v j)| := by positivity
  calc |u ⬝ᵥ H *ᵥ u| ≤ 2 * N * ∑ i, ∑ j, |h' (v i) (v j)| := h1
    _ ≤ 2 * ((u ⬝ᵥ G *ᵥ u) * ∑ k, (g (v k) (v k))⁻¹) * ∑ i, ∑ j, |h' (v i) (v j)| := by gcongr
    _ = _ := by ring

/-- Positive semidefiniteness passes from rational to real vectors. -/
theorem posSemidef_map_of_rat {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ} (hM : M.IsSymm)
    (h : ∀ x, 0 ≤ x ⬝ᵥ (M *ᵥ x)) : (M.map (fun q : ℚ ↦ (q : ℝ))).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [conjTranspose_apply, map_apply, star_trivial]
    exact congrArg _ (congrFun (congrFun hM i) j)
  rw [star_trivial]
  have hd : DenseRange (fun q : Fin m → ℚ ↦ fun i ↦ (q i : ℝ)) :=
    DenseRange.piMap fun _ ↦ Rat.denseRange_cast
  have hcont : Continuous fun x : Fin m → ℝ ↦ x ⬝ᵥ ((M.map fun q : ℚ ↦ (q : ℝ)) *ᵥ x) := by
    unfold dotProduct mulVec dotProduct
    fun_prop
  refine hd.induction_on x (isClosed_le continuous_const hcont) fun q ↦ ?_
  have : (fun i ↦ (q i : ℝ)) ⬝ᵥ ((M.map fun q : ℚ ↦ (q : ℝ)) *ᵥ fun i ↦ (q i : ℝ)) =
      ((q ⬝ᵥ (M *ᵥ q) : ℚ) : ℝ) := by
    simp [dotProduct, mulVec, Rat.cast_sum, Rat.cast_mul]
  rw [this]
  exact_mod_cast h q

/-- For `M` symmetric and supported on `U`, the quadratic form only sees the component in `U`. -/
theorem quad_eq_of_supported {m : ℕ} {B : ZMat} {M : Matrix (Fin m) (Fin m) ℚ} (hM : M.IsSymm)
    (hMU : SupportedOn B M) {x u : Fin m → ℚ}
    (hr : ∀ w ∈ B, ∑ i, ((intVecOf m w i : ℤ) : ℚ) * (x - u) i = 0) :
    x ⬝ᵥ (M *ᵥ x) = u ⬝ᵥ (M *ᵥ u) := by
  have h0 : M *ᵥ (x - u) = 0 := hMU _ hr
  have h1 : (x - u) ⬝ᵥ (M *ᵥ u) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, h0, zero_dotProduct]
  have hx : x = u + (x - u) := by abel
  rw [hx, mulVec_add, h0, add_zero, add_dotProduct, h1, add_zero]

/-- **Perturbation**: `G + t H` is positive semidefinite for some rational `t > 0`. -/
theorem exists_posSemidef_add_smul {m : ℕ} {B : ZMat} {G H : Matrix (Fin m) (Fin m) ℚ}
    (hG : G.IsSymm) (hGU : SupportedOn B G)
    (hGpd : ∀ x ∈ Restrict.spanOf m B, x ≠ 0 → 0 < x ⬝ᵥ (G *ᵥ x))
    (hH : H.IsSymm) (hHU : SupportedOn B H) :
    ∃ t : ℚ, 0 < t ∧ ((G + t • H).map (fun q : ℚ ↦ (q : ℝ))).PosSemidef := by
  obtain ⟨C, hC0, hC⟩ := exists_bound (Restrict.spanOf m B) G H hG hGpd
  set t := (C + 1)⁻¹ with ht
  have ht0 : 0 < t := by positivity
  have htC : t * C ≤ 1 := by
    rw [ht, inv_mul_le_iff₀ (by positivity)]
    linarith
  have hM : (G + t • H).IsSymm := hG.add (hH.smul t)
  refine ⟨t, ht0, posSemidef_map_of_rat hM fun x ↦ ?_⟩
  obtain ⟨u, hu, hperp⟩ := exists_decomp (Restrict.spanOf m B) x
  have hr : ∀ w ∈ B, ∑ i, ((intVecOf m w i : ℤ) : ℚ) * (x - u) i = 0 := fun w hw ↦ by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
    exact hperp _ (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩)
  have hMU : SupportedOn B (G + t • H) := fun y hy ↦ by
    rw [add_mulVec, smul_mulVec, hGU y hy, hHU y hy, smul_zero, add_zero]
  rw [quad_eq_of_supported hM hMU hr, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul,
    smul_eq_mul]
  have hg0 : 0 ≤ u ⬝ᵥ (G *ᵥ u) := by
    by_cases h : u = 0
    · simp [h]
    · exact (hGpd u hu h).le
  have hb := hC u hu
  have e1 : 0 ≤ t * (u ⬝ᵥ (H *ᵥ u) + |u ⬝ᵥ (H *ᵥ u)|) :=
    mul_nonneg ht0.le (by linarith [neg_abs_le (u ⬝ᵥ (H *ᵥ u))])
  have e2 : 0 ≤ t * (C * (u ⬝ᵥ (G *ᵥ u)) - |u ⬝ᵥ (H *ᵥ u)|) :=
    mul_nonneg ht0.le (by linarith)
  have e3 : 0 ≤ (1 - t * C) * (u ⬝ᵥ (G *ᵥ u)) := mul_nonneg (by linarith) hg0
  nlinarith

/-- `G` itself is positive semidefinite. -/
theorem posSemidef_of_posDef_on {m : ℕ} {B : ZMat} {G : Matrix (Fin m) (Fin m) ℚ}
    (hG : G.IsSymm) (hGU : SupportedOn B G)
    (hGpd : ∀ x ∈ Restrict.spanOf m B, x ≠ 0 → 0 < x ⬝ᵥ (G *ᵥ x)) :
    (G.map (fun q : ℚ ↦ (q : ℝ))).PosSemidef := by
  obtain ⟨t, -, h⟩ := exists_posSemidef_add_smul (H := 0) hG hGU hGpd (Matrix.isSymm_zero)
    (fun x _ ↦ by simp)
  simpa using h

end Turnpike.SpanM.Impl
