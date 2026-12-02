module

public import Turnpike.Defs
public import Turnpike.LiftM.Local
public import Mathlib.Algebra.Polynomial.Taylor

/-!
# The identities of the semidefinite system at a shifted point

Let `G ∈ 𝒜` be a real matrix written as `G = Bᵀ B`, so `G_{ij} = ∑_ℓ B_{ℓi} B_{ℓj}`, and put
`R_ℓ = ∑_i B_{ℓi} q_i` with `q_{(u, v)} = z^u w^v`. Fix `α ∈ ℂ` and expand around `(α, ᾱ)`: with
`s = z - α` and `t = w - ᾱ`, the coefficient of `s^a t^b` in `R_ℓ(α + s, ᾱ + t)` is
`cc D B α ℓ a b = ∑_i B_{ℓi} [s^a] (α + s)^u [t^b] (ᾱ + t)^v`, where `sh α u a` denotes
`[s^a] (α + s)^u`.

The two identities `N_G = h(z) h(w)` and `J_G = b_G(z) h(w)`, read at the shifted point, become
(`normCoeff_cc`, `derivCoeff_cc`; for the identity `c_L J_G = b_G(z) h(w)` of `InSliceM`,
`Turnpike/LiftM/Main.lean` proves the scaled version `derivCoeff_cc_mul` from
`derivCoeff_cc_eq_sum`)

* `normCoeff (cc D B α) A B = [s^A] h(α + s) · [t^B] h(ᾱ + t)`,
* `derivCoeff (cc D B α) α A B = [s^A] b_G(α + s) · [t^B] h(ᾱ + t)`,

in the notation of `Turnpike.LiftM.Local`. The proof expands both sides as sums over the pairs
`(i, j)`: a pair `i = (u, v)`, `j = (u', v')` contributes `G_{ij} (α + s)^{u + v'} (ᾱ + t)^{v + u'}`
to the first and `(u - v') G_{ij} (α + s)^{u + v'} (ᾱ + t)^{v + u'}` to the second (using
`u (α + s)^u = (α + s) ∂_s (α + s)^u`), and the coefficient formulas `NG`, `JG` group these
contributions by exponents.
-/

@[expose] public section

namespace Turnpike.Lift

open Finset Polynomial ComplexConjugate

/-! ### Coefficients of shifted powers -/

/-- `sh α u a = [s^a] (α + s)^u`. -/
noncomputable def sh (α : ℂ) (u a : ℕ) : ℂ := ((X + C α) ^ u).coeff a

/-- `(α + s)^{u + t} = (α + s)^u (α + s)^t`, coefficientwise. -/
theorem sh_add (α : ℂ) (u t A : ℕ) :
    sh α (u + t) A = ∑ x ∈ antidiagonal A, sh α u x.1 * sh α t x.2 := by
  simp [sh, pow_add, coeff_mul]

/-- The coefficients of `(ᾱ + s)^u` are the conjugates of those of `(α + s)^u`. -/
theorem conj_sh (α : ℂ) (u a : ℕ) : conj (sh α u a) = sh (conj α) u a := by
  simp [sh, coeff_X_add_C_pow]

/-- `u (α + s)^u = (α + s) ∂_s (α + s)^u`, coefficientwise. -/
theorem natCast_mul_sh (α : ℂ) (u a : ℕ) :
    (u : ℂ) * sh α u a = α * (a + 1) * sh α u (a + 1) + a * sh α u a := by
  have hpoly : C (u : ℂ) * (X + C α) ^ u = (X + C α) * derivative ((X + C α) ^ u) := by
    rw [derivative_X_add_C_pow]
    rcases u with _ | u
    · simp
    · simp only [Nat.add_sub_cancel]
      ring
  have := congrArg (fun p ↦ p.coeff a) hpoly
  simp only [coeff_C_mul, add_mul, coeff_add] at this
  simp only [sh]
  rw [this]
  rcases a with _ | a
  · simp [coeff_derivative]
  · rw [coeff_X_mul, coeff_derivative, coeff_derivative]
    push_cast
    ring

/-- The coefficient of `s^A` in the Taylor expansion `p(α + s)`. -/
theorem coeff_taylor_eq_sum {p : ℂ[X]} {K : ℕ} (hK : p.natDegree < K) (α : ℂ) (A : ℕ) :
    (taylor α p).coeff A = ∑ a ∈ range K, p.coeff a * sh α a A := by
  rw [taylor_apply, comp, eval₂_eq_sum_range' C hK, finsetSum_coeff]
  simp [sh, coeff_C_mul]

/-- For a polynomial with real coefficients, the expansion at `ᾱ` is the conjugate of the
expansion at `α`. -/
theorem coeff_taylor_conj {p : ℂ[X]} (hp : ∀ a, conj (p.coeff a) = p.coeff a) (α : ℂ) (A : ℕ) :
    (taylor (conj α) p).coeff A = conj ((taylor α p).coeff A) := by
  rw [coeff_taylor_eq_sum (Nat.lt_succ_self _), coeff_taylor_eq_sum (Nat.lt_succ_self _), map_sum]
  simp [conj_sh, hp]

/-! ### The local coefficients of the `R_ℓ` -/

variable (D : List ℕ)

/-- The coefficient of `s^a t^b` in `R_ℓ(α + s, ᾱ + t)`, where `R_ℓ = ∑_i B_{ℓi} q_i`. -/
noncomputable def cc {κ : Type*} (B : Matrix κ (Idx D) ℝ) (α : ℂ) (l : κ) (a b : ℕ) : ℂ :=
  ∑ i, (B l i : ℂ) * (sh α i.1 a * sh (conj α) i.2 b)

variable {D} {κ : Type*} [Fintype κ] {G : Matrix (Idx D) (Idx D) ℝ} {B : Matrix κ (Idx D) ℝ}

/-- Moving two inner sums outside two outer ones. -/
theorem sum_comm₄ {ι₁ ι₂ ι₃ ι₄ M : Type*} [AddCommMonoid M] (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (s₃ : Finset ι₃) (s₄ : Finset ι₄) (f : ι₁ → ι₂ → ι₃ → ι₄ → M) :
    ∑ x ∈ s₁, ∑ y ∈ s₂, ∑ i ∈ s₃, ∑ j ∈ s₄, f x y i j =
      ∑ i ∈ s₃, ∑ j ∈ s₄, ∑ x ∈ s₁, ∑ y ∈ s₂, f x y i j := by
  calc _ = ∑ x ∈ s₁, ∑ i ∈ s₃, ∑ j ∈ s₄, ∑ y ∈ s₂, f x y i j :=
        sum_congr rfl fun x _ ↦ by
          rw [sum_comm]
          exact sum_congr rfl fun i _ ↦ sum_comm
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ ↦ sum_comm

/-- The Gram coefficients of the `R_ℓ` in terms of `G = Bᵀ B`. -/
theorem gram_cc (hB : ∀ i j, G i j = ∑ l, B l i * B l j) (α : ℂ) (a b a' b' : ℕ) :
    gram (cc D B α) a b a' b' = ∑ i, ∑ j, (G i j : ℂ) * ((sh α i.1 a * sh α j.2 b') *
      (sh (conj α) i.2 b * sh (conj α) j.1 a')) := by
  simp only [gram, cc, map_sum, map_mul, Complex.conj_ofReal, conj_sh, Complex.conj_conj, hB,
    Complex.ofReal_sum, Complex.ofReal_mul]
  simp only [sum_mul_sum]
  simp only [sum_mul]
  rw [Finset.sum_comm (s := (univ : Finset κ))]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm (s := (univ : Finset κ))]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun l _ ↦ ?_
  ring

/-- Collecting the double antidiagonal sums of products of shifted powers. -/
theorem sum_antidiagonal_sh (w : Idx D → Idx D → ℂ) (α : ℂ) (A B' : ℕ) :
    ∑ x ∈ antidiagonal A, ∑ y ∈ antidiagonal B', ∑ i, ∑ j,
        w i j * ((sh α i.1 x.1 * sh α j.2 x.2) * (sh (conj α) i.2 y.1 * sh (conj α) j.1 y.2)) =
      ∑ i, ∑ j, w i j * (sh α (i.1 + j.2) A * sh (conj α) (i.2 + j.1) B') := by
  rw [sum_comm₄]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [sh_add, sh_add, sum_mul_sum, mul_sum]
  exact sum_congr rfl fun x _ ↦ (mul_sum ..).symm

/-- The coefficients of `∑_ℓ R_ℓ R_ℓ^*` at the shifted point, as a sum over pairs. -/
theorem normCoeff_cc_eq_sum (hB : ∀ i j, G i j = ∑ l, B l i * B l j) (α : ℂ) (A B' : ℕ) :
    normCoeff (cc D B α) A B' =
      ∑ i, ∑ j, (G i j : ℂ) * (sh α (i.1 + j.2) A * sh (conj α) (i.2 + j.1) B') := by
  rw [← sum_antidiagonal_sh]
  simp only [normCoeff, gram_cc hB]

/-- The coefficients of the derivative expression at the shifted point, as a sum over pairs. -/
theorem derivCoeff_cc_eq_sum (hB : ∀ i j, G i j = ∑ l, B l i * B l j) (α : ℂ) (A B' : ℕ) :
    derivCoeff (cc D B α) α A B' = ∑ i, ∑ j, (((i.1 : ℕ) : ℂ) - ((j.2 : ℕ) : ℂ)) * G i j *
      (sh α (i.1 + j.2) A * sh (conj α) (i.2 + j.1) B') := by
  rw [← sum_antidiagonal_sh]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  rw [gram_cc hB, gram_cc hB, gram_cc hB, mul_sum, mul_sum, mul_sum, ← sum_add_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  have h1 := natCast_mul_sh α i.1 x.1
  have h2 := natCast_mul_sh α j.2 x.2
  linear_combination
    (-((G i j : ℂ) * sh α j.2 x.2 * (sh (conj α) i.2 y.1 * sh (conj α) j.1 y.2))) * h1 +
      ((G i j : ℂ) * sh α i.1 x.1 * (sh (conj α) i.2 y.1 * sh (conj α) j.1 y.2)) * h2

/-! ### Grouping by exponents -/

/-- Every candidate site is at most the diameter. -/
theorem le_diam_of_mem_candSet {x : ℕ} (hx : x ∈ candSet D) : x ≤ diam D := by
  simp only [candSet, mem_union, mem_insert, mem_singleton, mem_filter, mem_range] at hx
  omega

/-- A sum over pairs `(i, j)` of a function of the exponent `(u + t, v + s)`, grouped by that
exponent. -/
theorem sum_pairs_eq_sum_range (w : Idx D → Idx D → ℂ) (α : ℂ) (A B' : ℕ) {K : ℕ}
    (hK : 2 * diam D < K) :
    ∑ i, ∑ j, w i j * (sh α (i.1 + j.2) A * sh (conj α) (i.2 + j.1) B') =
      ∑ a ∈ range K, ∑ b ∈ range K,
        (∑ i, ∑ j, if (i.1 : ℕ) + (j.2 : ℕ) = a ∧ (i.2 : ℕ) + (j.1 : ℕ) = b then w i j else 0) *
          (sh α a A * sh (conj α) b B') := by
  have hlt : ∀ i j : ↥(candSet D), (i : ℕ) + (j : ℕ) < K := fun i j ↦ by
    have := le_diam_of_mem_candSet i.property
    have := le_diam_of_mem_candSet j.property
    omega
  simp_rw [sum_mul, ite_mul, zero_mul]
  rw [sum_comm₄]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  simp only [ite_and, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_range, hlt, ite_true]

/-- The identity `N_G = h(z) h(w)` at the shifted point. -/
theorem normCoeff_cc (hB : ∀ i j, G i j = ∑ l, B l i * B l j)
    (hN : ∀ a b, NG D G a b = ((hPoly D).coeff a : ℝ) * ((hPoly D).coeff b : ℝ)) (α : ℂ)
    (A B' : ℕ) :
    normCoeff (cc D B α) A B' = (taylor α (hC D)).coeff A * (taylor (conj α) (hC D)).coeff B' := by
  set K := 2 * diam D + (hC D).natDegree + 1
  have hK : (hC D).natDegree < K := by omega
  rw [normCoeff_cc_eq_sum hB, sum_pairs_eq_sum_range _ α A B' (by omega : 2 * diam D < K),
    coeff_taylor_eq_sum hK, coeff_taylor_eq_sum hK, sum_mul_sum]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  have := congrArg (fun x : ℝ ↦ (x : ℂ)) (hN a b)
  simp only [NG, Complex.ofReal_sum, apply_ite (fun x : ℝ ↦ (x : ℂ)), Complex.ofReal_zero,
    Complex.ofReal_mul, Complex.ofReal_intCast] at this
  rw [this, hC, coeff_map, coeff_map]
  simp only [eq_intCast]
  ring

/-- The identity `J_G = b_G(z) h(w)` at the shifted point. -/
theorem derivCoeff_cc (hB : ∀ i j, G i j = ∑ l, B l i * B l j)
    (hJ : ∀ a b, JG D G a b = (bGPoly D G).coeff a * ((hPoly D).coeff b : ℝ)) (α : ℂ)
    (A B' : ℕ) :
    derivCoeff (cc D B α) α A B' =
      (taylor α ((bGPoly D G).map (algebraMap ℝ ℂ))).coeff A *
        (taylor (conj α) (hC D)).coeff B' := by
  set K := 2 * diam D + (hC D).natDegree + ((bGPoly D G).map (algebraMap ℝ ℂ)).natDegree + 1
  have hK : (hC D).natDegree < K := by omega
  have hK' : ((bGPoly D G).map (algebraMap ℝ ℂ)).natDegree < K := by omega
  rw [derivCoeff_cc_eq_sum hB, sum_pairs_eq_sum_range _ α A B' (by omega : 2 * diam D < K),
    coeff_taylor_eq_sum hK', coeff_taylor_eq_sum hK, sum_mul_sum]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  have := congrArg (fun x : ℝ ↦ (x : ℂ)) (hJ a b)
  simp only [JG, Complex.ofReal_sum, apply_ite (fun x : ℝ ↦ (x : ℂ)), Complex.ofReal_zero,
    Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_sub, Complex.ofReal_natCast] at this
  rw [this, hC, coeff_map, coeff_map]
  simp only [eq_intCast, Complex.coe_algebraMap]
  ring

end Turnpike.Lift
