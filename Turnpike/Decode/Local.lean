module

public import Turnpike.Defs
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# The relation at one good root (Lemma 7.2)

Fix a commutative `ℂ`-algebra `A` with a map `ι` from the polynomials in the coordinates
`t = (t_1, …, t_d)`, polynomials `P, Q ∈ A[x]` (the site polynomial and its reversal, with
indeterminate coefficients), a complex polynomial `h`, and
`a = a₀ + ∑_l t_l a_l` with `a₀, a_l ∈ ℂ[x]`. Put `F = h 𝒟P - a P` and `G = P Q - h`.

The *row space* of degree `D` is the `ℂ`-span of the products `ι(q) g` with `g` a constant linear
combination of coefficients of `G` and `deg q ≤ D`, and of the products `ι(q) y f` with `f` a
constant combination of coefficients of `F`, `y` in a fixed space `𝓛` (the linear forms in the
coefficients of `P`) and `deg q + 1 ≤ D`.

At a root `α ≠ 0` of `h` of multiplicity `e`, when `(x - α)^(e - 1)` divides `a₀` and every `a_l`,
the main result `exists_mem_rowSpace` gives an affine form `u₀(t) = c + ∑_l res_α(a_l) t_l` (the
residue of `a(t) dx / (x h)` at `α`) such that `q · ∏_{k ≤ e} (u₀ - k)` lies in the row space
whenever `deg q + e + 1 ≤ D`.

The proof is the computation of the paper in the variable `s = x - α` (the shift `taylor`):
* `h(α + s) = s^e h̃(s)` and `a(α + s) = s^(e - 1) Ã(s)`, so
  `F(α + s) = s^(e - 1) (s H(s) P'(α + s) - Ã(s) P(α + s))` with `H = (α + s) h̃` and
  `H(0) = α h̃(0) ≠ 0`;
* multiplying by a polynomial `w` with `H w ≡ 1` modulo `s^(e + 1)` (it exists since `s` and `H`
  are coprime), the coefficient of `s^(j + e - 1)` gives, for `j ≤ e`,
  `j P_j - ∑_{i ≤ j} u_{j - i} P_i ∈ 𝓕`, where `P_j` are the coefficients of `P(α + s)`,
  `u_k = [s^k] (Ã w)` is affine in `t`, and `𝓕` is the span of the coefficients of `F`
  (`sub_sum_mem_fSpan`);
* by induction, `∏_{k ≤ j} (u₀ - k) · P_j` is a combination of elements of `𝓕` with
  multipliers of degree at most `j` (`prod_mul_mem_tSpan`);
* the coefficient of `s^e` in `G(α + s)` is `∑_{j ≤ e} P_j Q_{e - j} - h̃(0)`, and `h̃(0) ≠ 0`.
-/

@[expose] public section

namespace Turnpike.Decode

open Polynomial Finset

variable {A : Type*} [CommRing A] [Algebra ℂ A] {d : ℕ}

section Defs

variable (ι : MvPolynomial (Fin d) ℂ →ₐ[ℂ] A) (h a₀ : ℂ[X]) (aL : Fin d → ℂ[X]) (P Q : A[X])

/-- `a(t) = a₀ + ∑_l t_l a_l`, a polynomial over `A`. -/
noncomputable def aPoly : A[X] :=
  a₀.map (algebraMap ℂ A) + ∑ l, C (ι (MvPolynomial.X l)) * (aL l).map (algebraMap ℂ A)

/-- `F = h 𝒟P - a(t) P`. -/
noncomputable def fPoly : A[X] := h.map (algebraMap ℂ A) * dOp P - aPoly ι a₀ aL * P

/-- `G = P Q - h`. -/
noncomputable def gPoly : A[X] := P * Q - h.map (algebraMap ℂ A)

/-- The constant linear combinations of the coefficients of a polynomial over `A`. -/
noncomputable def cSpan (f : A[X]) : Submodule ℂ A := Submodule.span ℂ (Set.range f.coeff)

/-- The combinations of elements of `S` with multipliers `ι(q)`, `deg q ≤ j`. -/
noncomputable def tSpan (S : Submodule ℂ A) (j : ℕ) : Submodule ℂ A :=
  Submodule.span ℂ {x | ∃ q : MvPolynomial (Fin d) ℂ, ∃ f ∈ S, q.totalDegree ≤ j ∧ x = ι q * f}

/-- The row space of degree `D`: the span of `ι(q) g` (`g` a combination of coefficients of `G`,
`deg q ≤ D`) and of `ι(q) y f` (`y ∈ 𝓛`, `f` a combination of coefficients of `F`,
`deg q + 1 ≤ D`). -/
noncomputable def rowSpace (𝓛 : Submodule ℂ A) (D : ℕ) : Submodule ℂ A :=
  Submodule.span ℂ
    ({x | ∃ q : MvPolynomial (Fin d) ℂ, ∃ g ∈ cSpan (gPoly h P Q), q.totalDegree ≤ D ∧
        x = ι q * g} ∪
      {x | ∃ q : MvPolynomial (Fin d) ℂ, ∃ y ∈ 𝓛, ∃ f ∈ cSpan (fPoly ι h a₀ aL P),
        q.totalDegree + 1 ≤ D ∧ x = ι q * y * f})

end Defs

/-! ### Generalities -/

theorem coeff_dOp' {R : Type*} [CommSemiring R] (p : R[X]) (n : ℕ) :
    (dOp p).coeff n = (n : R) * p.coeff n := by
  rcases n with _ | n
  · simp [dOp]
  · rw [dOp, coeff_X_mul, coeff_derivative]
    push_cast
    ring

/-- The coefficients of `f(x + α)` are constant combinations of those of `f`. -/
theorem taylor_coeff_mem_cSpan (α : ℂ) (f : A[X]) (i : ℕ) :
    (taylor (algebraMap ℂ A α) f).coeff i ∈ cSpan f := by
  rw [taylor_coeff, hasseDeriv_apply, Polynomial.sum, eval_finsetSum]
  refine Submodule.sum_mem _ fun n _ ↦ ?_
  have : eval (algebraMap ℂ A α) (monomial (n - i) ((n.choose i : A) * f.coeff n)) =
      ((n.choose i : ℂ) * α ^ (n - i)) • f.coeff n := by
    rw [eval_monomial, Algebra.smul_def, map_mul, map_pow, map_natCast]
    ring
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

/-- Multiplying by a complex polynomial keeps coefficients in a subspace. -/
theorem coeff_mul_map_mem (S : Submodule ℂ A) {f : A[X]} (hf : ∀ i, f.coeff i ∈ S) (w : ℂ[X])
    (m : ℕ) : (f * w.map (algebraMap ℂ A)).coeff m ∈ S := by
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun x _ ↦ ?_
  rw [coeff_map, mul_comm, ← Algebra.smul_def]
  exact S.smul_mem _ (hf _)

theorem taylor_map_algebraMap (α : ℂ) (p : ℂ[X]) :
    taylor (algebraMap ℂ A α) (p.map (algebraMap ℂ A)) = (taylor α p).map (algebraMap ℂ A) := by
  rw [taylor_apply, taylor_apply, Polynomial.map_comp]
  simp

theorem taylor_dOp {R : Type*} [CommRing R] (r : R) (P : R[X]) :
    taylor r (dOp P) = (X + C r) * derivative (taylor r P) := by
  rw [dOp, taylor_mul, taylor_X, taylor_apply, taylor_apply, derivative_comp]
  simp

theorem taylor_C_mul {R : Type*} [CommRing R] (r c : R) (f : R[X]) :
    taylor r (C c * f) = C c * taylor r f := by
  rw [taylor_mul, taylor_C]

theorem taylor_X_sub_C_pow (α : ℂ) (m : ℕ) : taylor α ((X - C α) ^ m) = X ^ m := by
  rw [taylor_apply, pow_comp, sub_comp, X_comp, C_comp]
  simp

theorem mul_divByMonic_of_dvd {α : ℂ} {m : ℕ} {b : ℂ[X]} (hb : (X - C α) ^ m ∣ b) :
    (X - C α) ^ m * (b /ₘ (X - C α) ^ m) = b := by
  have hmon : ((X - C α) ^ m).Monic := (monic_X_sub_C α).pow m
  have := modByMonic_add_div b ((X - C α) ^ m)
  rwa [(modByMonic_eq_zero_iff_dvd hmon).2 hb, zero_add] at this

/-- If `(x - α)^m ∣ b` then `b(α + s) = s^m b̃(α + s)` with `b̃ = b / (x - α)^m`. -/
theorem taylor_of_dvd {α : ℂ} {m : ℕ} {b : ℂ[X]} (hb : (X - C α) ^ m ∣ b) :
    taylor α b = X ^ m * taylor α (b /ₘ (X - C α) ^ m) := by
  conv_lhs => rw [← mul_divByMonic_of_dvd hb]
  rw [taylor_mul, taylor_X_sub_C_pow]

/-- A polynomial `w` with `H w ≡ 1` modulo `s^(e + 1)`, when `H(0) ≠ 0`. -/
theorem exists_trunc_inv {H : ℂ[X]} (hH : H.coeff 0 ≠ 0) (e : ℕ) :
    ∃ w : ℂ[X], ∀ k ≤ e, (H * w).coeff k = if k = 0 then 1 else 0 := by
  have hX : IsCoprime (X : ℂ[X]) H :=
    (irreducible_X.coprime_iff_not_dvd).2 (by rwa [X_dvd_iff])
  obtain ⟨u, v, huv⟩ := (hX.pow_left (m := e + 1)).symm
  refine ⟨u, fun k hk ↦ ?_⟩
  have h1 : H * u = 1 - X ^ (e + 1) * v := by linear_combination huv
  rw [h1, coeff_sub, coeff_X_pow_mul', ite_eq_right (by omega), sub_zero, coeff_one]

/-- Multiplying by a series `≡ 1` modulo `s^(e + 1)` does not change the coefficients up to
`s^e`. -/
theorem coeff_mul_of_trunc_one {R : Type*} [CommRing R] (f g : R[X]) {e : ℕ}
    (hg : ∀ k ≤ e, g.coeff k = if k = 0 then 1 else 0) {j : ℕ} (hj : j ≤ e) :
    (f * g).coeff j = f.coeff j := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ f.coeff a * g.coeff b)]
  rw [Finset.sum_eq_single j]
  · rw [Nat.sub_self, hg 0 (Nat.zero_le _), ite_eq_left rfl, mul_one]
  · intro k hk hkj
    rw [hg (j - k) (by omega), ite_eq_right (by have := Finset.mem_range.1 hk; omega), mul_zero]
  · intro hj'
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_self j)) hj'

/-! ### Degrees -/

theorem totalDegree_affine_le (c : ℂ) (r : Fin d → ℂ) :
    (MvPolynomial.C c + ∑ l, MvPolynomial.C (r l) * MvPolynomial.X l :
      MvPolynomial (Fin d) ℂ).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [MvPolynomial.totalDegree_C]
    exact Nat.zero_le _
  · refine MvPolynomial.totalDegree_finsetSum_le fun l _ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_X _).le

theorem totalDegree_sub_natCast_le {p : MvPolynomial (Fin d) ℂ} (k : ℕ) :
    (p - (k : MvPolynomial (Fin d) ℂ)).totalDegree ≤ p.totalDegree := by
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le le_rfl ?_)
  rw [← map_natCast MvPolynomial.C, MvPolynomial.totalDegree_C]
  exact Nat.zero_le _

theorem totalDegree_prod_le {p : MvPolynomial (Fin d) ℂ} (hp : p.totalDegree ≤ 1) (s : Finset ℕ) :
    (∏ k ∈ s, (p - (k : MvPolynomial (Fin d) ℂ))).totalDegree ≤ s.card := by
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ k ∈ s, (p - (k : MvPolynomial (Fin d) ℂ)).totalDegree ≤ ∑ _k ∈ s, 1 :=
        Finset.sum_le_sum fun k _ ↦ (totalDegree_sub_natCast_le k).trans hp
    _ = s.card := by simp

/-! ### The spaces -/

section Spaces

variable (ι : MvPolynomial (Fin d) ℂ →ₐ[ℂ] A)

theorem mem_tSpan_of {S : Submodule ℂ A} {j : ℕ} {q : MvPolynomial (Fin d) ℂ}
    (hq : q.totalDegree ≤ j) {f : A} (hf : f ∈ S) : ι q * f ∈ tSpan ι S j :=
  Submodule.subset_span ⟨q, f, hf, hq, rfl⟩

theorem mul_mem_tSpan {S : Submodule ℂ A} {i k : ℕ} {q : MvPolynomial (Fin d) ℂ}
    (hq : q.totalDegree ≤ k) {x : A} (hx : x ∈ tSpan ι S i) : ι q * x ∈ tSpan ι S (i + k) := by
  have hle : tSpan ι S i ≤ (tSpan ι S (i + k)).comap (LinearMap.mulLeft ℂ (ι q)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨q', f, hf, hq', rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
    rw [← mul_assoc, ← map_mul]
    exact mem_tSpan_of ι ((MvPolynomial.totalDegree_mul _ _).trans (by omega)) hf
  exact hle hx

theorem tSpan_mono (S : Submodule ℂ A) {i j : ℕ} (hij : i ≤ j) : tSpan ι S i ≤ tSpan ι S j := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨q, f, hf, hq, rfl⟩
  exact mem_tSpan_of ι (hq.trans hij) hf

end Spaces

/-! ### The computation at a root -/

section Root

variable (ι : MvPolynomial (Fin d) ℂ →ₐ[ℂ] A) (h a₀ : ℂ[X]) (aL : Fin d → ℂ[X]) (P Q : A[X])

theorem mem_rowSpace_G (𝓛 : Submodule ℂ A) {D : ℕ} {q : MvPolynomial (Fin d) ℂ}
    (hq : q.totalDegree ≤ D) {g : A} (hg : g ∈ cSpan (gPoly h P Q)) :
    ι q * g ∈ rowSpace ι h a₀ aL P Q 𝓛 D :=
  Submodule.subset_span (Or.inl ⟨q, g, hg, hq, rfl⟩)

theorem mul_mem_rowSpace (𝓛 : Submodule ℂ A) {D m : ℕ} (hm : m + 1 ≤ D) {y : A} (hy : y ∈ 𝓛)
    {x : A} (hx : x ∈ tSpan ι (cSpan (fPoly ι h a₀ aL P)) m) :
    y * x ∈ rowSpace ι h a₀ aL P Q 𝓛 D := by
  have hle : tSpan ι (cSpan (fPoly ι h a₀ aL P)) m ≤
      (rowSpace ι h a₀ aL P Q 𝓛 D).comap (LinearMap.mulLeft ℂ y) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨q, f, hf, hq, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
    have : y * (ι q * f) = ι q * y * f := by ring
    rw [this]
    exact Submodule.subset_span (Or.inr ⟨q, y, hy, f, hf, by omega, rfl⟩)
  exact hle hx

variable (α : ℂ) {w : ℂ[X]}

/-- `h̃ = h / (x - α)^e`. -/
noncomputable def hTilde : ℂ[X] := h /ₘ (X - C α) ^ h.rootMultiplicity α

/-- `H(s) = (α + s) h̃(α + s)`, so that `(α + s) h(α + s) = s^e H(s)`. -/
noncomputable def bigH : ℂ[X] := (X + C α) * taylor α (hTilde h α)

/-- `b̃(s) = (b / (x - α)^(e - 1))(α + s)`, so that `b(α + s) = s^(e - 1) b̃(s)`. -/
noncomputable def tl (b : ℂ[X]) : ℂ[X] := taylor α (b /ₘ (X - C α) ^ (h.rootMultiplicity α - 1))

/-- `Ã(s) = ã₀(s) + ∑_l t_l ã_l(s)`, so that `a(α + s) = s^(e - 1) Ã(s)`. -/
noncomputable def aTilde : A[X] :=
  (tl h α a₀).map (algebraMap ℂ A) +
    ∑ l, C (ι (MvPolynomial.X l)) * (tl h α (aL l)).map (algebraMap ℂ A)

/-- The coefficients `u_k = [s^k] (Ã w)` of `u(s, t)`, as affine forms in `t`. -/
noncomputable def uHat (w : ℂ[X]) (k : ℕ) : MvPolynomial (Fin d) ℂ :=
  MvPolynomial.C ((tl h α a₀ * w).coeff k) +
    ∑ l, MvPolynomial.C ((tl h α (aL l) * w).coeff k) * MvPolynomial.X l

theorem totalDegree_uHat (k : ℕ) : (uHat h a₀ aL α w k).totalDegree ≤ 1 :=
  totalDegree_affine_le _ _

/-- `∏_{k < m} (u₀ - k)`. -/
noncomputable def uProd (w : ℂ[X]) (m : ℕ) : MvPolynomial (Fin d) ℂ :=
  ∏ k ∈ range m, (uHat h a₀ aL α w 0 - (k : MvPolynomial (Fin d) ℂ))

theorem totalDegree_uProd (m : ℕ) : (uProd h a₀ aL α w m).totalDegree ≤ m := by
  simpa [uProd] using totalDegree_prod_le (totalDegree_uHat h a₀ aL α (w := w) 0) (range m)

theorem totalDegree_uProd_Ico (i j : ℕ) :
    (∏ k ∈ Ico i j, (uHat h a₀ aL α w 0 - (k : MvPolynomial (Fin d) ℂ))).totalDegree ≤ j - i := by
  simpa using totalDegree_prod_le (totalDegree_uHat h a₀ aL α (w := w) 0) (Ico i j)

theorem uProd_split {i m : ℕ} (him : i ≤ m) :
    uProd h a₀ aL α w m = uProd h a₀ aL α w i *
      ∏ k ∈ Ico i m, (uHat h a₀ aL α w 0 - (k : MvPolynomial (Fin d) ℂ)) := by
  rw [uProd, uProd, Finset.prod_range_mul_prod_Ico _ him]

/-- The shifted `a(α + s) = s^(e - 1) Ã(s)`. -/
theorem taylor_aPoly (ha₀ : (X - C α) ^ (h.rootMultiplicity α - 1) ∣ a₀)
    (haL : ∀ l, (X - C α) ^ (h.rootMultiplicity α - 1) ∣ aL l) :
    taylor (algebraMap ℂ A α) (aPoly ι a₀ aL) =
      X ^ (h.rootMultiplicity α - 1) * aTilde ι h a₀ aL α := by
  rw [aPoly, map_add, map_sum, taylor_map_algebraMap, taylor_of_dvd ha₀, aTilde, mul_add,
    Finset.mul_sum]
  simp only [taylor_C_mul, taylor_map_algebraMap, taylor_of_dvd (haL _), Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, tl]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- The coefficients of `Ã w` are the `u_k`. -/
theorem coeff_aTilde_mul (k : ℕ) :
    (aTilde ι h a₀ aL α * w.map (algebraMap ℂ A)).coeff k = ι (uHat h a₀ aL α w k) := by
  rw [aTilde, add_mul, Finset.sum_mul, coeff_add, finsetSum_coeff, ← Polynomial.map_mul,
    coeff_map, uHat, map_add, map_sum, MvPolynomial.algHom_C]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [mul_assoc, ← Polynomial.map_mul, coeff_C_mul, coeff_map, map_mul, MvPolynomial.algHom_C,
    mul_comm]

/-- The shifted `F(α + s) = s^(e - 1) (s H P'(α + s) - Ã P(α + s))`. -/
theorem taylor_fPoly (hh : h ≠ 0) (hroot : h.IsRoot α)
    (ha₀ : (X - C α) ^ (h.rootMultiplicity α - 1) ∣ a₀)
    (haL : ∀ l, (X - C α) ^ (h.rootMultiplicity α - 1) ∣ aL l) :
    taylor (algebraMap ℂ A α) (fPoly ι h a₀ aL P) = X ^ (h.rootMultiplicity α - 1) *
      (dOp (taylor (algebraMap ℂ A α) P) * (bigH h α).map (algebraMap ℂ A) -
        aTilde ι h a₀ aL α * taylor (algebraMap ℂ A α) P) := by
  have he1 : 1 ≤ h.rootMultiplicity α := (rootMultiplicity_pos hh).2 hroot
  rw [fPoly, map_sub, taylor_mul, taylor_mul, taylor_map_algebraMap,
    taylor_of_dvd (pow_rootMultiplicity_dvd h α), taylor_dOp, taylor_aPoly ι h a₀ aL α ha₀ haL]
  have hpow : (X : A[X]) ^ h.rootMultiplicity α = X ^ (h.rootMultiplicity α - 1) * X := by
    rw [← pow_succ]
    congr 1
    omega
  simp only [bigH, hTilde, dOp, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_add, Polynomial.map_C, hpow]
  ring

/-- The key identity: for `j ≤ e`, `j P_j - ∑_{i ≤ j} u_{j - i} P_i` is a constant combination of
the coefficients of `F`. -/
theorem sub_sum_mem_fSpan (hh : h ≠ 0) (hroot : h.IsRoot α)
    (ha₀ : (X - C α) ^ (h.rootMultiplicity α - 1) ∣ a₀)
    (haL : ∀ l, (X - C α) ^ (h.rootMultiplicity α - 1) ∣ aL l)
    (hw : ∀ k ≤ h.rootMultiplicity α, (bigH h α * w).coeff k = if k = 0 then 1 else 0)
    {j : ℕ} (hj : j ≤ h.rootMultiplicity α) :
    (j : A) * (taylor (algebraMap ℂ A α) P).coeff j -
        ∑ i ∈ range (j + 1), ι (uHat h a₀ aL α w (j - i)) *
          (taylor (algebraMap ℂ A α) P).coeff i ∈ cSpan (fPoly ι h a₀ aL P) := by
  have hmem : (taylor (algebraMap ℂ A α) (fPoly ι h a₀ aL P) * w.map (algebraMap ℂ A)).coeff
      (j + (h.rootMultiplicity α - 1)) ∈ cSpan (fPoly ι h a₀ aL P) :=
    coeff_mul_map_mem _ (fun i ↦ taylor_coeff_mem_cSpan α _ i) w _
  rw [taylor_fPoly ι h a₀ aL P α hh hroot ha₀ haL, mul_assoc, coeff_X_pow_mul, sub_mul,
    coeff_sub, mul_assoc, ← Polynomial.map_mul, mul_comm (aTilde ι h a₀ aL α), mul_assoc]
    at hmem
  have hw' : ∀ k ≤ h.rootMultiplicity α,
      ((bigH h α * w).map (algebraMap ℂ A)).coeff k = if k = 0 then 1 else 0 := by
    intro k hk
    rw [coeff_map, hw k hk]
    split_ifs <;> simp
  rw [coeff_mul_of_trunc_one _ _ hw' hj, coeff_dOp', coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (taylor (algebraMap ℂ A α) P).coeff a *
        (aTilde ι h a₀ aL α * w.map (algebraMap ℂ A)).coeff b)] at hmem
  convert hmem using 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_aTilde_mul ι h a₀ aL α, mul_comm]

/-- By induction: `∏_{k ≤ j} (u₀ - k) · P_j` is a combination of coefficients of `F` with
multipliers of degree at most `j`. -/
theorem prod_mul_mem_tSpan (hh : h ≠ 0) (hroot : h.IsRoot α)
    (ha₀ : (X - C α) ^ (h.rootMultiplicity α - 1) ∣ a₀)
    (haL : ∀ l, (X - C α) ^ (h.rootMultiplicity α - 1) ∣ aL l)
    (hw : ∀ k ≤ h.rootMultiplicity α, (bigH h α * w).coeff k = if k = 0 then 1 else 0) :
    ∀ j ≤ h.rootMultiplicity α, ι (uProd h a₀ aL α w (j + 1)) *
      (taylor (algebraMap ℂ A α) P).coeff j ∈ tSpan ι (cSpan (fPoly ι h a₀ aL P)) j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  have hE := sub_sum_mem_fSpan ι h a₀ aL P α hh hroot ha₀ haL hw hj
  rw [Finset.sum_range_succ, Nat.sub_self] at hE
  have hkey : ι (uProd h a₀ aL α w (j + 1)) * (taylor (algebraMap ℂ A α) P).coeff j =
      -(ι (uProd h a₀ aL α w j) * ((j : A) * (taylor (algebraMap ℂ A α) P).coeff j -
        (∑ i ∈ range j, ι (uHat h a₀ aL α w (j - i)) * (taylor (algebraMap ℂ A α) P).coeff i +
          ι (uHat h a₀ aL α w 0) * (taylor (algebraMap ℂ A α) P).coeff j))) -
        ι (uProd h a₀ aL α w j) * ∑ i ∈ range j,
          ι (uHat h a₀ aL α w (j - i)) * (taylor (algebraMap ℂ A α) P).coeff i := by
    simp only [uProd, Finset.prod_range_succ, map_mul, map_sub, map_natCast]
    ring
  rw [hkey, Finset.mul_sum]
  refine Submodule.sub_mem _ (Submodule.neg_mem _ (mem_tSpan_of ι (totalDegree_uProd _ _ _ _ _)
    hE)) (Submodule.sum_mem _ fun i hi ↦ ?_)
  have hij : i < j := Finset.mem_range.1 hi
  have hz : ι (uProd h a₀ aL α w j) * (ι (uHat h a₀ aL α w (j - i)) *
      (taylor (algebraMap ℂ A α) P).coeff i) =
      ι (uHat h a₀ aL α w (j - i) * ∏ k ∈ Ico (i + 1) j,
        (uHat h a₀ aL α w 0 - (k : MvPolynomial (Fin d) ℂ))) *
          (ι (uProd h a₀ aL α w (i + 1)) * (taylor (algebraMap ℂ A α) P).coeff i) := by
    rw [uProd_split h a₀ aL α (by omega : i + 1 ≤ j)]
    simp only [map_mul]
    ring
  have hdeg : (uHat h a₀ aL α w (j - i) * ∏ k ∈ Ico (i + 1) j,
      (uHat h a₀ aL α w 0 - (k : MvPolynomial (Fin d) ℂ))).totalDegree ≤ j - i := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 := totalDegree_uHat h a₀ aL α (w := w) (j - i)
    have h2 := totalDegree_uProd_Ico h a₀ aL α (w := w) (i + 1) j
    omega
  have := mul_mem_tSpan ι hdeg (ih i hij (by omega))
  rw [hz]
  rwa [show i + (j - i) = j by omega] at this

/-- **Lemma 7.2** (at one root): there is `c` such that, with `u₀(t) = c + ∑_l res_α(a_l) t_l`,
`q · ∏_{k ≤ e} (u₀ - k)` lies in the row space of degree `D` whenever `deg q + e + 1 ≤ D`. -/
theorem exists_mem_rowSpace (hα : α ≠ 0) (hh : h ≠ 0) (hroot : h.IsRoot α)
    (ha₀ : (X - C α) ^ (h.rootMultiplicity α - 1) ∣ a₀)
    (haL : ∀ l, (X - C α) ^ (h.rootMultiplicity α - 1) ∣ aL l)
    (𝓛 : Submodule ℂ A) (hQ : ∀ i, (taylor (algebraMap ℂ A α) Q).coeff i ∈ 𝓛) :
    ∃ c : ℂ, ∀ (q : MvPolynomial (Fin d) ℂ) (D : ℕ),
      q.totalDegree + h.rootMultiplicity α + 1 ≤ D →
      ι (q * ∏ k ∈ range (h.rootMultiplicity α + 1),
        (MvPolynomial.C c + ∑ l, MvPolynomial.C (residue h (aL l) α) * MvPolynomial.X l -
          (k : MvPolynomial (Fin d) ℂ))) ∈ rowSpace ι h a₀ aL P Q 𝓛 D := by
  have hht : (hTilde h α).eval α ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero α hh
  have hH0 : (bigH h α).coeff 0 = α * (hTilde h α).eval α := by
    rw [bigH, mul_coeff_zero, taylor_coeff_zero]
    simp
  have hH : (bigH h α).coeff 0 ≠ 0 := by rw [hH0]; exact mul_ne_zero hα hht
  obtain ⟨w, hw⟩ := exists_trunc_inv hH (h.rootMultiplicity α)
  have hw0 : w.coeff 0 = ((bigH h α).coeff 0)⁻¹ := by
    have := hw 0 (Nat.zero_le _)
    rw [ite_eq_left rfl, mul_coeff_zero] at this
    exact eq_inv_of_mul_eq_one_right this
  -- the affine form `u₀`
  have hu0 : uHat h a₀ aL α w 0 = MvPolynomial.C ((tl h α a₀ * w).coeff 0) +
      ∑ l, MvPolynomial.C (residue h (aL l) α) * MvPolynomial.X l := by
    rw [uHat]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_coeff_zero, tl, taylor_coeff_zero, hw0, hH0, residue, div_eq_mul_inv, hTilde]
  refine ⟨(tl h α a₀ * w).coeff 0, fun q D hD ↦ ?_⟩
  have hprod : (∏ k ∈ range (h.rootMultiplicity α + 1),
      (MvPolynomial.C ((tl h α a₀ * w).coeff 0) +
        ∑ l, MvPolynomial.C (residue h (aL l) α) * MvPolynomial.X l -
          (k : MvPolynomial (Fin d) ℂ))) = uProd h a₀ aL α w (h.rootMultiplicity α + 1) := by
    rw [uProd, hu0]
  rw [hprod]
  -- the coefficient of `s^e` in `G(α + s)`
  have hG : (taylor (algebraMap ℂ A α) (gPoly h P Q)).coeff (h.rootMultiplicity α) =
      ∑ i ∈ range (h.rootMultiplicity α + 1), (taylor (algebraMap ℂ A α) P).coeff i *
        (taylor (algebraMap ℂ A α) Q).coeff (h.rootMultiplicity α - i) -
          algebraMap ℂ A ((hTilde h α).eval α) := by
    rw [gPoly, map_sub, taylor_mul, taylor_map_algebraMap,
      taylor_of_dvd (pow_rootMultiplicity_dvd h α), coeff_sub, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ (taylor (algebraMap ℂ A α) P).coeff a * (taylor (algebraMap ℂ A α) Q).coeff b),
      coeff_map, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, taylor_coeff_zero, hTilde]
  have hkey : algebraMap ℂ A ((hTilde h α).eval α) *
      ι (q * uProd h a₀ aL α w (h.rootMultiplicity α + 1)) =
      ∑ i ∈ range (h.rootMultiplicity α + 1), (taylor (algebraMap ℂ A α) Q).coeff
          (h.rootMultiplicity α - i) * (ι (q * uProd h a₀ aL α w (h.rootMultiplicity α + 1)) *
            (taylor (algebraMap ℂ A α) P).coeff i) -
        ι (q * uProd h a₀ aL α w (h.rootMultiplicity α + 1)) *
          (taylor (algebraMap ℂ A α) (gPoly h P Q)).coeff (h.rootMultiplicity α) := by
    rw [hG, mul_sub, Finset.mul_sum]
    have : ∀ i ∈ range (h.rootMultiplicity α + 1),
        ι (q * uProd h a₀ aL α w (h.rootMultiplicity α + 1)) *
          ((taylor (algebraMap ℂ A α) P).coeff i *
            (taylor (algebraMap ℂ A α) Q).coeff (h.rootMultiplicity α - i)) =
        (taylor (algebraMap ℂ A α) Q).coeff (h.rootMultiplicity α - i) *
          (ι (q * uProd h a₀ aL α w (h.rootMultiplicity α + 1)) *
            (taylor (algebraMap ℂ A α) P).coeff i) := fun i _ ↦ by ring
    rw [Finset.sum_congr rfl this]
    ring
  have hmem : algebraMap ℂ A ((hTilde h α).eval α) *
      ι (q * uProd h a₀ aL α w (h.rootMultiplicity α + 1)) ∈ rowSpace ι h a₀ aL P Q 𝓛 D := by
    rw [hkey]
    refine Submodule.sub_mem _ (Submodule.sum_mem _ fun i hi ↦ ?_) ?_
    · have hi' : i ≤ h.rootMultiplicity α := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hz : ι (q * uProd h a₀ aL α w (h.rootMultiplicity α + 1)) *
          (taylor (algebraMap ℂ A α) P).coeff i =
          ι (q * ∏ k ∈ Ico (i + 1) (h.rootMultiplicity α + 1),
            (uHat h a₀ aL α w 0 - (k : MvPolynomial (Fin d) ℂ))) *
              (ι (uProd h a₀ aL α w (i + 1)) * (taylor (algebraMap ℂ A α) P).coeff i) := by
        rw [uProd_split h a₀ aL α (by omega : i + 1 ≤ h.rootMultiplicity α + 1)]
        simp only [map_mul]
        ring
      have hdeg : (q * ∏ k ∈ Ico (i + 1) (h.rootMultiplicity α + 1),
          (uHat h a₀ aL α w 0 - (k : MvPolynomial (Fin d) ℂ))).totalDegree ≤
            q.totalDegree + (h.rootMultiplicity α - i) := by
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h2 := totalDegree_uProd_Ico h a₀ aL α (w := w) (i + 1) (h.rootMultiplicity α + 1)
        omega
      have hin := mul_mem_tSpan ι hdeg
        (prod_mul_mem_tSpan ι h a₀ aL P α hh hroot ha₀ haL hw i hi')
      rw [hz]
      exact mul_mem_rowSpace ι h a₀ aL P Q 𝓛 (by omega) (hQ _) hin
    · refine mem_rowSpace_G ι h a₀ aL P Q 𝓛 ?_ (taylor_coeff_mem_cSpan α _ _)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have := totalDegree_uProd h a₀ aL α (w := w) (h.rootMultiplicity α + 1)
      omega
  have hz : ι (q * uProd h a₀ aL α w (h.rootMultiplicity α + 1)) =
      ((hTilde h α).eval α)⁻¹ • (algebraMap ℂ A ((hTilde h α).eval α) *
        ι (q * uProd h a₀ aL α w (h.rootMultiplicity α + 1))) := by
    rw [← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hht, one_smul]
  rw [hz]
  exact Submodule.smul_mem _ _ hmem

end Root

end Turnpike.Decode
