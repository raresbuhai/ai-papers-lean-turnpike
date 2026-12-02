module

public import Turnpike.Roots.Residue
public import Turnpike.Roots.HPoly
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Galois conjugation of the residues, and the totally real residue field

Let `b_j`, `j ∈ ι` (finite), be rational polynomials such that each `ω_j = b_j / (x h) dx` has at
most simple poles and real residues (`HasSimpleRealResidues`). Write `res_j α` for the residue of
`ω_j` at a root `α` of `h`.

* **Equivariance.** The residue can be computed over any field containing `α` (`resOver`), and
  field homomorphisms carry residues to residues (`map_resOver`), because `h` and `b_j` have
  rational coefficients. In particular `res_j α ∈ ℚ(α)` is algebraic.
* **The residue field** `K = resField D b = ℚ(res_j α : j ∈ ι, h(α) = 0) ⊆ ℂ` is a number field
  (`numberField_resField`). It is **totally real** (`isTotallyReal_resField`): an embedding
  `φ : K → ℂ` extends to `ψ : K(α) → ℂ` (`exists_extend`), and `φ (res_j α) = res_j (ψ α)` is
  real by hypothesis.
* **Conjugacy over `K`** (`residue_eq_of_minpoly_eq`): if `α, α'` have the same minimal
  polynomial over a field `K ⊆ ℂ` containing `res α`, a `K`-embedding of `K(α)` sends `α` to `α'`
  and fixes `res α`, so `res α' = res α`.
* **Inversion** (`residue_inv`): `res (1/α) = -res α` for centered `b`, since `h` and `b` are
  self-reciprocal.
* **Reciprocal factors** (`residue_eq_zero_of_reverse_eq`): if the minimal polynomial `g` of `α`
  over `K` is proportional to its reversal, then `1/α` is a root of `g`, so
  `res (1/α) = res α = -res α`, and the residue vanishes.
-/

@[expose] public section

namespace Turnpike.Roots

open Polynomial IntermediateField

variable {D : List ℕ} {P : ℤ[X]} {b : ℚ[X]}

/-! ### Residues over subfields -/

section Over

variable (D : List ℕ) (b : ℚ[X]) (F : Type*) [Field F] [CharZero F]

/-- `h` over `F`. -/
noncomputable def hOver : F[X] := (hPoly D).map (Int.castRingHom F)

/-- `b` over `F`. -/
noncomputable def bOver : F[X] := b.map (Rat.castHom F)

/-- The residue of `b / (x h) dx` at `a`, computed over `F`. -/
noncomputable def resOver (a : F) : F := resF (hOver D F) (bOver b F) a

variable {F} {E : Type*} [Field E] [CharZero E]

omit [CharZero F] [CharZero E] in
theorem map_hOver (ψ : F →+* E) : (hOver D F).map ψ = hOver D E := by
  rw [hOver, hOver, Polynomial.map_map]
  congr 1
  exact RingHom.ext_int _ _

theorem map_bOver (ψ : F →+* E) : (bOver b F).map ψ = bOver b E := by
  rw [bOver, bOver, Polynomial.map_map]
  congr 1
  exact RingHom.ext_rat _ _

/-- Field homomorphisms carry residues to residues. -/
theorem map_resOver (ψ : F →+* E) (a : F) : ψ (resOver D b F a) = resOver D b E (ψ a) := by
  rw [resOver, map_resF, map_hOver, map_bOver, resOver]

omit [CharZero F] [CharZero E] in
theorem isRoot_hOver_map (ψ : F →+* E) {a : F} :
    (hOver D E).IsRoot (ψ a) ↔ (hOver D F).IsRoot a := by
  rw [← map_hOver D ψ, isRoot_map_iff ψ.injective]

end Over

/-- Over `ℂ`, `resOver` is `Turnpike.residue`. -/
theorem resOver_complex (α : ℂ) :
    resOver D b ℂ α = residue (hC D) (b.map (algebraMap ℚ ℂ)) α := by
  rw [resOver, residue_eq_resF, bOver]
  congr 2

/-- The residue at the image of `a` is the image of the residue over `F`. -/
theorem residue_map {F : Type*} [Field F] [CharZero F] (ψ : F →+* ℂ) (a : F) :
    residue (hC D) (b.map (algebraMap ℚ ℂ)) (ψ a) = ψ (resOver D b F a) := by
  rw [map_resOver, resOver_complex]

/-- Residues are algebraic: `res α ∈ ℚ(α)`. -/
theorem isIntegral_residue (hP : IsRealizingM D P) {α : ℂ} (h : (hC D).IsRoot α) :
    IsIntegral ℚ (residue (hC D) (b.map (algebraMap ℚ ℂ)) α) := by
  have hα := isIntegral_of_isRoot hP h
  have : FiniteDimensional ℚ ℚ⟮α⟯ := adjoin.finiteDimensional hα
  rw [← AdjoinSimple.algebraMap_gen ℚ α, residue_map]
  exact (IsIntegral.of_finite ℚ _).algebraMap

/-! ### Extending embeddings -/

/-- An embedding `φ` of `K` into `ℂ` extends to `K(α)`, sending `α` to any root `β` of the image
of the minimal polynomial. -/
theorem exists_extend {K : IntermediateField ℚ ℂ} {α : ℂ} (hα : IsIntegral K α) (φ : K →+* ℂ)
    {β : ℂ} (hβ : ((minpoly K α).map φ).IsRoot β) :
    ∃ ψ : K⟮α⟯ →+* ℂ, (∀ k : K, ψ (algebraMap K K⟮α⟯ k) = φ k) ∧
      ψ (AdjoinSimple.gen K α) = β := by
  have hβ' : (minpoly K α).eval₂ φ β = 0 := by rwa [IsRoot, eval_map] at hβ
  refine ⟨(AdjoinRoot.lift φ β hβ').comp (adjoinRootEquivAdjoin K hα).symm.toAlgHom.toRingHom,
    fun k ↦ ?_, ?_⟩
  · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgEquiv.toAlgHom_toRingHom, RingHom.coe_coe, AlgEquiv.commutes, AdjoinRoot.algebraMap_eq,
      AdjoinRoot.lift_of]
  · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgEquiv.toAlgHom_toRingHom, RingHom.coe_coe, adjoinRootEquivAdjoin_symm_apply_gen,
      AdjoinRoot.lift_root]

/-- In `K(α)`, the residue at `α` is the element `res α` of `K`. -/
theorem algebraMap_residue {K : IntermediateField ℚ ℂ} {α : ℂ}
    (hz : residue (hC D) (b.map (algebraMap ℚ ℂ)) α ∈ K) :
    algebraMap K K⟮α⟯ ⟨_, hz⟩ = resOver D b K⟮α⟯ (AdjoinSimple.gen K α) := by
  apply (algebraMap K⟮α⟯ ℂ).injective
  rw [← IsScalarTower.algebraMap_apply, ← residue_map, AdjoinSimple.algebraMap_gen]
  rfl

/-- If `φ : K → ℂ` extends to `ψ : K(α) → ℂ`, then `φ (res α) = res (ψ α)`. -/
theorem residue_eq_of_extend {K : IntermediateField ℚ ℂ} {α : ℂ}
    (hz : residue (hC D) (b.map (algebraMap ℚ ℂ)) α ∈ K) (φ : K →+* ℂ) (ψ : K⟮α⟯ →+* ℂ)
    (hψ : ∀ k : K, ψ (algebraMap K K⟮α⟯ k) = φ k) :
    φ ⟨_, hz⟩ = residue (hC D) (b.map (algebraMap ℚ ℂ)) (ψ (AdjoinSimple.gen K α)) := by
  rw [← hψ, algebraMap_residue, residue_map]

theorem isRoot_gen {K : IntermediateField ℚ ℂ} {α : ℂ} (h : (hC D).IsRoot α) :
    (hOver D K⟮α⟯).IsRoot (AdjoinSimple.gen K α) := by
  rw [← isRoot_hOver_map D (algebraMap K⟮α⟯ ℂ), AdjoinSimple.algebraMap_gen]
  exact h

/-! ### The residue field of a finite family -/

section Family

variable {ι : Type*} (D) (B : ι → ℚ[X])

/-- The residues of the differentials `B j / (x h) dx` at the roots of `h`. -/
noncomputable def resSet : Set ℂ :=
  ⋃ j, (fun α ↦ residue (hC D) ((B j).map (algebraMap ℚ ℂ)) α) '' {α | (hC D).IsRoot α}

/-- The field `K ⊆ ℂ` generated over `ℚ` by the residues. -/
noncomputable def resField : IntermediateField ℚ ℂ :=
  adjoin ℚ (resSet D B)

variable {D B}

theorem residue_mem_resField (j : ι) {α : ℂ} (h : (hC D).IsRoot α) :
    residue (hC D) ((B j).map (algebraMap ℚ ℂ)) α ∈ resField D B :=
  subset_adjoin ℚ _ (Set.mem_iUnion.mpr ⟨j, α, h, rfl⟩)

/-- The residue field is a number field. -/
theorem numberField_resField [Finite ι] (hP : IsRealizingM D P) : NumberField (resField D B) := by
  have : Finite (resSet D B) := by
    refine Set.Finite.to_subtype (Set.finite_iUnion fun j ↦ ?_)
    exact (finite_setOfPred_isRoot (hC_ne_zero hP)).image _
  have : FiniteDimensional ℚ (resField D B) := finiteDimensional_adjoin (by
    intro z hz
    obtain ⟨j, α, hα, rfl⟩ := Set.mem_iUnion.mp hz
    exact isIntegral_residue hP hα)
  exact ⟨⟩

theorem star_embedding_residue (hP : IsRealizingM D P)
    (hres : ∀ j, HasSimpleRealResidues (hC D) ((B j).map (algebraMap ℚ ℂ)))
    (φ : resField D B →+* ℂ) (j : ι) {α : ℂ} (h : (hC D).IsRoot α) :
    star (φ ⟨_, residue_mem_resField j h⟩) = φ ⟨_, residue_mem_resField j h⟩ := by
  have hαK : IsIntegral (resField D B) α := (isIntegral_of_isRoot hP h).tower_top
  have hdeg : ((minpoly (resField D B) α).map φ).degree ≠ 0 := by
    rw [degree_map]
    exact (minpoly.degree_pos hαK).ne'
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root _ hdeg
  obtain ⟨ψ, hψ, -⟩ := exists_extend hαK φ hβ
  rw [residue_eq_of_extend _ φ ψ hψ]
  have hroot : (hC D).IsRoot (ψ (AdjoinSimple.gen _ α)) :=
    (isRoot_hOver_map D ψ).mpr (isRoot_gen h)
  exact Complex.conj_eq_iff_im.mpr (hres j _ hroot).2

/-- **The residue field is totally real.** -/
theorem isTotallyReal_resField (hP : IsRealizingM D P)
    (hres : ∀ j, HasSimpleRealResidues (hC D) ((B j).map (algebraMap ℚ ℂ))) :
    NumberField.IsTotallyReal (resField D B) := by
  refine ⟨fun v ↦ ?_⟩
  rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
  ext ⟨x, hx⟩
  rw [NumberField.ComplexEmbedding.conjugate_coe_eq]
  set φ := v.embedding
  induction hx using adjoin_induction with
  | mem z hz =>
    obtain ⟨j, α, hα, rfl⟩ := Set.mem_iUnion.mp hz
    exact star_embedding_residue hP hres φ j hα
  | algebraMap q =>
    rw [show (⟨algebraMap ℚ ℂ q, _⟩ : resField D B) = algebraMap ℚ (resField D B) q from rfl,
      eq_ratCast, map_ratCast]
    exact star_ratCast q
  | add x y hx hy ihx ihy =>
    rw [show (⟨x + y, _⟩ : resField D B) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add, map_add, ihx,
      ihy]
  | inv x hx ih =>
    rw [show (⟨x⁻¹, _⟩ : resField D B) = (⟨x, hx⟩ : resField D B)⁻¹ from rfl, map_inv₀,
      map_inv₀, ih]
  | mul x y hx hy ihx ihy =>
    rw [show (⟨x * y, _⟩ : resField D B) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul, map_mul, ihx,
      ihy]

end Family

/-! ### Conjugacy and inversion -/

/-- Residues are constant on the roots of an irreducible polynomial over a field `K` containing
them. -/
theorem residue_eq_of_minpoly_eq {K : IntermediateField ℚ ℂ} {α α' : ℂ}
    (hz : residue (hC D) (b.map (algebraMap ℚ ℂ)) α ∈ K) (hm : minpoly K α = minpoly K α')
    (hα' : IsIntegral K α') :
    residue (hC D) (b.map (algebraMap ℚ ℂ)) α' = residue (hC D) (b.map (algebraMap ℚ ℂ)) α := by
  have hαK : IsIntegral K α := by
    by_contra hni
    rw [minpoly.eq_zero hni] at hm
    exact minpoly.ne_zero hα' hm.symm
  have hβ : ((minpoly K α).map (algebraMap K ℂ)).IsRoot α' := by
    rw [IsRoot, eval_map_algebraMap, hm, minpoly.aeval]
  obtain ⟨ψ, hψ, hgen⟩ := exists_extend hαK _ hβ
  have := residue_eq_of_extend hz _ ψ hψ
  rw [hgen] at this
  exact this.symm

/-- **Inversion**: `res (1/α) = -res α`. -/
theorem residue_inv (hP : IsRealizingM D P) (hb : IsCentered D b)
    (hres : HasSimpleRealResidues (hC D) (b.map (algebraMap ℚ ℂ))) {α : ℂ}
    (h : (hC D).IsRoot α) :
    residue (hC D) (b.map (algebraMap ℚ ℂ)) α⁻¹ = -residue (hC D) (b.map (algebraMap ℚ ℂ)) α := by
  have hne := hC_ne_zero hP
  have hα0 := ne_zero_of_isRoot hP h
  have hN := (natDegree_hC hP).le
  have hrefl := reflect_hC hP
  have hbN : (b.map (algebraMap ℚ ℂ)).natDegree ≤ 2 * diam D :=
    (natDegree_map_le).trans (natDegree_le_of_isCentered hP hb)
  have hbrefl : (b.map (algebraMap ℚ ℂ)).reflect (2 * diam D) = b.map (algebraMap ℚ ℂ) := by
    rw [reflect_map, reflect_of_isCentered hb]
  have h1 : HasRes (hC D) (b.map (algebraMap ℚ ℂ)) α (residue (hC D) _ α) :=
    hasRes_resF hne hα0 h (hres α h).1
  have hinv : (hC D).IsRoot α⁻¹ := isRoot_inv hne hN hrefl hα0 h
  have h2 : HasRes (hC D) (b.map (algebraMap ℚ ℂ)) α⁻¹ (residue (hC D) _ α⁻¹) :=
    hasRes_resF hne (inv_ne_zero hα0) hinv (hres α⁻¹ hinv).1
  exact h2.unique hne (inv_ne_zero hα0) hinv (h1.inv hne hN hrefl hbN hbrefl hα0 h)

/-- **Reciprocal factors carry no residue**: if the minimal polynomial of `α` over `K` is
proportional to its reversal, the residue at `α` vanishes. -/
theorem residue_eq_zero_of_reverse_eq {K : IntermediateField ℚ ℂ} (hP : IsRealizingM D P)
    (hb : IsCentered D b) (hres : HasSimpleRealResidues (hC D) (b.map (algebraMap ℚ ℂ)))
    {α : ℂ} (h : (hC D).IsRoot α) (hz : residue (hC D) (b.map (algebraMap ℚ ℂ)) α ∈ K)
    (hrec : ∃ c : K, (minpoly K α).reverse = C c * minpoly K α) :
    residue (hC D) (b.map (algebraMap ℚ ℂ)) α = 0 := by
  obtain ⟨c, hc⟩ := hrec
  have hne := hC_ne_zero hP
  have hα0 := ne_zero_of_isRoot hP h
  have hαK : IsIntegral K α := (isIntegral_of_isRoot hP h).tower_top
  have hroot' : (hC D).IsRoot α⁻¹ :=
    isRoot_inv hne (natDegree_hC hP).le (reflect_hC hP) hα0 h
  have hrev : aeval α (minpoly K α).reverse = 0 := by
    rw [hc, map_mul, minpoly.aeval, mul_zero]
  have hK : aeval α⁻¹ (minpoly K α) = 0 := by
    let _ : Invertible α⁻¹ := invertibleOfNonzero (inv_ne_zero hα0)
    rw [aeval_def, ← eval₂_reverse_eq_zero_iff, invOf_eq_inv, inv_inv]
    rwa [aeval_def] at hrev
  have hm : minpoly K α = minpoly K α⁻¹ :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hαK) hK (minpoly.monic hαK)
  have h1 := residue_eq_of_minpoly_eq hz hm (isIntegral_of_isRoot hP hroot').tower_top
  rw [residue_inv hP hb hres h] at h1
  exact CharZero.eq_neg_self_iff.mp h1.symm

end Turnpike.Roots
