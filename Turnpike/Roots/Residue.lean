module

public import Turnpike.Defs
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Residues of `b / (x h) dx` as polynomial congruences

Over an arbitrary field `F`, let `α ≠ 0` be a root of `h` of multiplicity `e`. We say that
`b / (x h) dx` **has residue `ρ` at `α`** (`HasRes h b α ρ`) if
`(x - α)^e ∣ b - ρ x h / (x - α)`.
Since `x h / (x - α)` vanishes to order exactly `e - 1` at `α`, this says that `b / (x h)` has at
most a simple pole at `α` with residue `ρ`, without differentials or Laurent series.

* `resF` is the residue formula of `Turnpike.residue` over any field, and `map_resF` shows that it
  commutes with field homomorphisms (the residue of the image differential at the image point is
  the image of the residue). This is the Galois equivariance of residues.
* `hasRes_resF`: if `(x - α)^(e - 1) ∣ b`, the residue `resF h b α` satisfies `HasRes`;
  `HasRes.unique`: the residue is unique. `HasRes` is linear in `(b, ρ)` (`HasRes.add`,
  `HasRes.const_mul`, `HasRes.sum`, …), and `hasRes_zero_iff`: residue `0` means `(x - α)^e ∣ b`.
* **Inversion** (`HasRes.inv`). If `x^N h(1/x) = h(x)` and `x^N b(1/x) = b(x)`, then residue `ρ`
  at `α` gives residue `-ρ` at `1/α`, and the multiplicities of `α` and `1/α` agree
  (`rootMultiplicity_inv`). Proof: apply the reflection `p ↦ x^N p(1/x)` to the congruence; it
  sends `(x - α)^e` to a unit times `(x - 1/α)^e` (`dvd_reflect_of_dvd`) and `x h / (x - α)` to
  `-(1/α) h / (x - 1/α)`.
-/

@[expose] public section

namespace Turnpike.Roots

open Polynomial

theorem mul_divByMonic_of_dvd {R : Type*} [CommRing R] {p q : R[X]} (hq : q.Monic)
    (h : q ∣ p) : q * (p /ₘ q) = p := by
  have := modByMonic_add_div p q
  rwa [(modByMonic_eq_zero_iff_dvd hq).mpr h, zero_add] at this

variable {F : Type*} [Field F]

/-- The residue formula of `Turnpike.residue`, over an arbitrary field. -/
noncomputable def resF (h b : F[X]) (α : F) : F :=
  (b /ₘ (X - C α) ^ (h.rootMultiplicity α - 1)).eval α /
    (α * (h /ₘ (X - C α) ^ h.rootMultiplicity α).eval α)

theorem residue_eq_resF (h b : ℂ[X]) (α : ℂ) : residue h b α = resF h b α := rfl

/-- `b / (x h) dx` has at most a simple pole with residue `ρ` at the root `α` of `h`. -/
def HasRes (h b : F[X]) (α ρ : F) : Prop :=
  (X - C α) ^ h.rootMultiplicity α ∣ b - C ρ * (X * (h /ₘ (X - C α)))

/-- Residues commute with field homomorphisms. -/
theorem map_resF {E : Type*} [Field E] (ψ : F →+* E) (h b : F[X]) (α : F) :
    ψ (resF h b α) = resF (h.map ψ) (b.map ψ) (ψ α) := by
  have hm : (h.map ψ).rootMultiplicity (ψ α) = h.rootMultiplicity α :=
    (eq_rootMultiplicity_map ψ.injective α).symm
  have hq : ∀ n, (X - C (ψ α)) ^ n = ((X - C α) ^ n).map ψ := fun n ↦ by simp
  have hmon : ∀ n, ((X - C α) ^ n).Monic := fun n ↦ (monic_X_sub_C α).pow n
  simp only [resF, hm, map_div₀, map_mul]
  rw [hq, hq, ← map_divByMonic ψ (hmon _), ← map_divByMonic ψ (hmon _), eval_map, eval_map,
    eval₂_at_apply, eval₂_at_apply]

theorem one_le_rootMultiplicity {h : F[X]} {α : F} (hh : h ≠ 0) (hroot : h.IsRoot α) :
    1 ≤ h.rootMultiplicity α :=
  (rootMultiplicity_pos hh).mpr hroot

/-- `h / (x - α) = (x - α)^(e - 1) h₁` with `h = (x - α)^e h₁`. -/
theorem divByMonic_X_sub_C_eq {h : F[X]} {α : F} (hh : h ≠ 0) (hroot : h.IsRoot α) :
    h /ₘ (X - C α) =
      (X - C α) ^ (h.rootMultiplicity α - 1) * (h /ₘ (X - C α) ^ h.rootMultiplicity α) := by
  have he := one_le_rootMultiplicity hh hroot
  apply mul_left_cancel₀ (X_sub_C_ne_zero α)
  rw [mul_divByMonic_eq_iff_isRoot.mpr hroot, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel he,
    pow_mul_divByMonic_rootMultiplicity_eq]

/-- The residue formula gives a residue, when `(x - α)^(e - 1)` divides `b`. -/
theorem hasRes_resF {h b : F[X]} {α : F} (hh : h ≠ 0) (hα : α ≠ 0) (hroot : h.IsRoot α)
    (hdvd : (X - C α) ^ (h.rootMultiplicity α - 1) ∣ b) : HasRes h b α (resF h b α) := by
  have he := one_le_rootMultiplicity hh hroot
  have hb : (X - C α) ^ (h.rootMultiplicity α - 1) * (b /ₘ (X - C α) ^ (h.rootMultiplicity α - 1))
      = b := mul_divByMonic_of_dvd ((monic_X_sub_C α).pow _) hdvd
  have hh₁ : (h /ₘ (X - C α) ^ h.rootMultiplicity α).eval α ≠ 0 :=
    eval_divByMonic_pow_rootMultiplicity_ne_zero α hh
  unfold HasRes
  rw [divByMonic_X_sub_C_eq hh hroot]
  set b₁ := b /ₘ (X - C α) ^ (h.rootMultiplicity α - 1)
  set h₁ := h /ₘ (X - C α) ^ h.rootMultiplicity α
  have hρ : resF h b α = b₁.eval α / (α * h₁.eval α) := rfl
  have hroot₁ : (X - C α) ∣ b₁ - C (resF h b α) * (X * h₁) := by
    rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_mul, eval_C, eval_mul, eval_X, hρ]
    field_simp
    ring
  calc (X - C α) ^ h.rootMultiplicity α
        = (X - C α) ^ (h.rootMultiplicity α - 1) * (X - C α) := by
          rw [← pow_succ, Nat.sub_add_cancel he]
    _ ∣ (X - C α) ^ (h.rootMultiplicity α - 1) * (b₁ - C (resF h b α) * (X * h₁)) :=
          mul_dvd_mul_left _ hroot₁
    _ = b - C (resF h b α) * (X * ((X - C α) ^ (h.rootMultiplicity α - 1) * h₁)) := by
          rw [← hb]
          ring

theorem rootMultiplicity_X_mul_divByMonic {h : F[X]} {α : F} (hh : h ≠ 0) (hα : α ≠ 0)
    (hroot : h.IsRoot α) :
    (X * (h /ₘ (X - C α))).rootMultiplicity α = h.rootMultiplicity α - 1 := by
  have h1 : (X - C α) * (h /ₘ (X - C α)) = h := mul_divByMonic_eq_iff_isRoot.mpr hroot
  have hq : h /ₘ (X - C α) ≠ 0 := by
    rintro hq
    rw [hq, mul_zero] at h1
    exact hh h1.symm
  have hX : rootMultiplicity α (X : F[X]) = 0 :=
    rootMultiplicity_eq_zero (by simpa [IsRoot] using hα)
  have h2 := congrArg (rootMultiplicity α) h1
  rw [rootMultiplicity_mul (by rw [h1]; exact hh), rootMultiplicity_X_sub_C_self] at h2
  rw [rootMultiplicity_mul (mul_ne_zero X_ne_zero hq), hX]
  omega

/-- Residues are unique. -/
theorem HasRes.unique {h b : F[X]} {α ρ ρ' : F} (hh : h ≠ 0) (hα : α ≠ 0) (hroot : h.IsRoot α)
    (h1 : HasRes h b α ρ) (h2 : HasRes h b α ρ') : ρ = ρ' := by
  by_contra hne
  have hd := dvd_sub h2 h1
  rw [show b - C ρ' * (X * (h /ₘ (X - C α))) - (b - C ρ * (X * (h /ₘ (X - C α)))) =
      C (ρ - ρ') * (X * (h /ₘ (X - C α))) by rw [C_sub]; ring] at hd
  rw [(isUnit_C.mpr (sub_ne_zero.mpr hne).isUnit).dvd_mul_left] at hd
  have hY : X * (h /ₘ (X - C α)) ≠ 0 := by
    intro hY
    have := rootMultiplicity_X_mul_divByMonic hh hα hroot
    have h1 : (X - C α) * (h /ₘ (X - C α)) = h := mul_divByMonic_eq_iff_isRoot.mpr hroot
    rcases mul_eq_zero.mp hY with hX | hq
    · exact X_ne_zero hX
    · rw [hq, mul_zero] at h1
      exact hh h1.symm
  rw [← le_rootMultiplicity_iff hY, rootMultiplicity_X_mul_divByMonic hh hα hroot] at hd
  have := one_le_rootMultiplicity hh hroot
  omega

theorem hasRes_zero_iff {h b : F[X]} {α : F} :
    HasRes h b α 0 ↔ (X - C α) ^ h.rootMultiplicity α ∣ b := by
  simp [HasRes]

theorem hasRes_zero_left (h : F[X]) (α : F) : HasRes h 0 α 0 :=
  hasRes_zero_iff.mpr (dvd_zero _)

theorem HasRes.add {h b c : F[X]} {α ρ τ : F} (h1 : HasRes h b α ρ) (h2 : HasRes h c α τ) :
    HasRes h (b + c) α (ρ + τ) := by
  unfold HasRes at *
  convert dvd_add h1 h2 using 1
  rw [C_add]
  ring

theorem HasRes.const_mul {h b : F[X]} {α ρ : F} (c : F) (h1 : HasRes h b α ρ) :
    HasRes h (C c * b) α (c * ρ) := by
  unfold HasRes at *
  convert dvd_mul_of_dvd_right h1 (C c) using 1
  rw [C_mul]
  ring

theorem HasRes.neg {h b : F[X]} {α ρ : F} (h1 : HasRes h b α ρ) : HasRes h (-b) α (-ρ) := by
  have := h1.const_mul (-1)
  simpa using this

theorem HasRes.sub {h b c : F[X]} {α ρ τ : F} (h1 : HasRes h b α ρ) (h2 : HasRes h c α τ) :
    HasRes h (b - c) α (ρ - τ) := by
  simpa [sub_eq_add_neg] using h1.add h2.neg

theorem HasRes.sum {ι : Type*} {h : F[X]} {α : F} (s : Finset ι) (c : ι → F) (v : ι → F[X])
    (ρ : ι → F) (H : ∀ i ∈ s, HasRes h (v i) α (ρ i)) :
    HasRes h (∑ i ∈ s, C (c i) * v i) α (∑ i ∈ s, c i * ρ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasRes_zero_left h α
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ((H a (Finset.mem_insert_self a s)).const_mul (c a)).add
      (ih fun i hi ↦ H i (Finset.mem_insert_of_mem hi))

/-! ### Inversion -/

theorem reflect_X_sub_C_pow {α : F} (hα : α ≠ 0) (n : ℕ) :
    ((X - C α) ^ n).reflect n = (C (-α) * (X - C α⁻¹)) ^ n := by
  induction n with
  | zero => simp [reflect_one]
  | succ n ih =>
    have hdeg : ((X - C α) ^ n).natDegree ≤ n := by
      rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    rw [pow_succ, reflect_mul _ _ hdeg (natDegree_X_sub_C_le α), ih, reflect_sub, reflect_one_X,
      reflect_C, pow_succ (C (-α) * (X - C α⁻¹))]
    congr 1
    rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ hα, pow_one]
    simp only [C_neg, C_1]
    ring

/-- The reflection `p ↦ x^N p(1/x)` maps multiples of `(x - α)^e` to multiples of
`(x - 1/α)^e`. -/
theorem dvd_reflect_of_dvd {N e : ℕ} {α : F} (hα : α ≠ 0) {p : F[X]} (hp : p.natDegree ≤ N)
    (hdvd : (X - C α) ^ e ∣ p) : (X - C α⁻¹) ^ e ∣ p.reflect N := by
  obtain ⟨q, rfl⟩ := hdvd
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  have hdeg : ((X - C α) ^ e).natDegree = e := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero α)) hq, hdeg] at hp
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right e _) hp)
  rw [reflect_mul _ _ hdeg.le (by omega : q.natDegree ≤ M), reflect_X_sub_C_pow hα, mul_pow,
    mul_assoc]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem le_rootMultiplicity_inv {N : ℕ} {h : F[X]} (hh : h ≠ 0) (hN : h.natDegree ≤ N)
    (hrefl : h.reflect N = h) {α : F} (hα : α ≠ 0) :
    h.rootMultiplicity α ≤ h.rootMultiplicity α⁻¹ := by
  rw [le_rootMultiplicity_iff hh]
  have := dvd_reflect_of_dvd hα hN (pow_rootMultiplicity_dvd h α)
  rwa [hrefl] at this

/-- A self-reciprocal `h` has the same multiplicity at `α` and `1/α`. -/
theorem rootMultiplicity_inv {N : ℕ} {h : F[X]} (hh : h ≠ 0) (hN : h.natDegree ≤ N)
    (hrefl : h.reflect N = h) {α : F} (hα : α ≠ 0) :
    h.rootMultiplicity α⁻¹ = h.rootMultiplicity α := by
  refine le_antisymm ?_ (le_rootMultiplicity_inv hh hN hrefl hα)
  simpa using le_rootMultiplicity_inv hh hN hrefl (inv_ne_zero hα)

theorem isRoot_inv {N : ℕ} {h : F[X]} (hh : h ≠ 0) (hN : h.natDegree ≤ N)
    (hrefl : h.reflect N = h) {α : F} (hα : α ≠ 0) (hroot : h.IsRoot α) : h.IsRoot α⁻¹ := by
  rw [← rootMultiplicity_pos hh, rootMultiplicity_inv hh hN hrefl hα]
  exact rootMultiplicity_pos hh |>.mpr hroot

/-- **Inversion**: for self-reciprocal `h` and `b`, residue `ρ` at `α` gives residue `-ρ` at
`1/α`. -/
theorem HasRes.inv {N : ℕ} {h b : F[X]} (hh : h ≠ 0) (hN : h.natDegree ≤ N)
    (hrefl : h.reflect N = h) (hbN : b.natDegree ≤ N) (hbrefl : b.reflect N = b) {α ρ : F}
    (hα : α ≠ 0) (hroot : h.IsRoot α) (H : HasRes h b α ρ) : HasRes h b α⁻¹ (-ρ) := by
  unfold HasRes at *
  rw [rootMultiplicity_inv hh hN hrefl hα]
  have hroot' : h.IsRoot α⁻¹ := isRoot_inv hh hN hrefl hα hroot
  set q := h /ₘ (X - C α) with hq_def
  set qi := h /ₘ (X - C α⁻¹) with hqi_def
  have h1 : (X - C α) * q = h := mul_divByMonic_eq_iff_isRoot.mpr hroot
  have h2 : (X - C α⁻¹) * qi = h := mul_divByMonic_eq_iff_isRoot.mpr hroot'
  have hdegh : 1 ≤ h.natDegree :=
    natDegree_pos_iff_degree_pos.mpr (degree_pos_of_root hh hroot)
  have hdegq : q.natDegree ≤ N - 1 := by
    rw [hq_def, natDegree_divByMonic _ (monic_X_sub_C α), natDegree_X_sub_C]
    omega
  obtain ⟨M, rfl⟩ : ∃ M, N = 1 + M := ⟨N - 1, by omega⟩
  rw [show 1 + M - 1 = M by omega] at hdegq
  have hrefl_h : h.reflect (1 + M) = C (-α) * (X - C α⁻¹) * q.reflect M := by
    conv_lhs => rw [← h1]
    rw [reflect_mul _ _ (natDegree_X_sub_C_le α) hdegq, reflect_sub, reflect_one_X, reflect_C,
      pow_one]
    congr 1
    rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ hα]
    simp only [C_neg, C_1]
    ring
  have h3 : qi = C (-α) * q.reflect M := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero α⁻¹)
    rw [h2]
    conv_lhs => rw [← hrefl, hrefl_h]
    ring
  have h4 : (X * q).reflect (1 + M) = q.reflect M := by
    rw [reflect_mul _ _ natDegree_X_le hdegq, reflect_one_X, one_mul]
  have hdegY : (b - C ρ * (X * q)).natDegree ≤ 1 + M := by
    refine (natDegree_sub_le _ _).trans (max_le hbN ?_)
    refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le).trans ?_)
    have := natDegree_X_le (R := F)
    omega
  have H' := dvd_reflect_of_dvd hα hdegY H
  rw [reflect_sub, reflect_C_mul, h4, hbrefl] at H'
  have hdvdh : (X - C α⁻¹) ^ h.rootMultiplicity α ∣ h := by
    rw [← rootMultiplicity_inv hh hN hrefl hα]
    exact pow_rootMultiplicity_dvd h α⁻¹
  have hc : C α⁻¹ * C (-α) = (-1 : F[X]) := by
    rw [← C_mul, mul_neg, inv_mul_cancel₀ hα, C_neg, C_1]
  have key : b - C (-ρ) * (X * qi) = (b - C ρ * q.reflect M) + C ρ * h := by
    rw [← h2, h3, C_neg]
    linear_combination (C ρ * q.reflect M) * hc
  rw [key]
  exact dvd_add H' (dvd_mul_of_dvd_right hdvdh _)

end Turnpike.Roots
