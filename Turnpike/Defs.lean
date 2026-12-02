module

public import Turnpike.Model
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Shared definitions for the proof

The objects of the paper that several parts of the proof talk about, fixed here once so that the
parts can be developed independently. Nothing here is needed to read the main results; the
statements live in `Turnpike/Model.lean` and `Turnpike/Challenge.lean`. The objects specific to
multisets of points (realizing polynomials with multiplicities, the system `InSliceM`, the
constants `c_L`, `s₀` and the bound on the dimension) are in `Turnpike/DefsM.lean`.

Section, statement and equation numbers refer to the paper
*The exact turnpike problem in polynomial time*
(`Turnpike/paper/main.pdf`).

* **Instance data** (§3): the number of points `numPoints`, the diameter `diam`, the candidate
  sites `candSet` (the set `C`), the polynomial `hPoly` (`h`, equation (3.1)).
* **Polynomials** (§3): the operator `dOp` (`𝒟 = x d/dx`), `bPoly` (`b_P`, equation (3.3)),
  centered polynomials `IsCentered`, and `IsRealizing`, the realizing polynomials with
  coefficients in `{0, 1}` (an intermediate notion of some proofs; the statements use
  `IsRealizingM`).
* **Residues** (§3): `residue` and `HasSimpleRealResidues`, for the differential
  `b(x) / (x h(x)) dx`.
* **The semidefinite system** (§4, equation (4.1)): the index set `Idx` (`C × C`), the coefficient
  maps `NG`, `JG`, the polynomial `bGPoly` (`b_G`), the vector `liftVec` (`v_P`), and `InSlice`, the
  system for coefficients in `{0, 1}` (`InSliceM` in `Turnpike/DefsM.lean` is the one used by the
  algorithm).
* **Matrix systems for the algorithm** (§5): `MatSys`, sparse affine equations on matrices with
  natural-number indices, and `InAff`, the set they cut out; `candList` and `idxEquiv` number the
  index set `C × C`.
-/

@[expose] public section

namespace Turnpike

open Polynomial

/-! ### Instance data -/

/-- The number `n` of points: `n (n - 1) / 2 = D.length` whenever `D.length` is of this form,
since `⌊√(n (n - 1))⌋ = n - 1` for `n ≥ 1`. -/
def numPoints (D : List ℕ) : ℕ := Nat.sqrt (2 * D.length) + 1

/-- The diameter `L`: the largest entry of `D`, or `0` for the empty list. -/
def diam (D : List ℕ) : ℕ := D.foldr max 0

/-- The candidate sites `C = {0, L} ∪ {d : 0 < d < L, d ∈ D, L - d ∈ D}` (equation (3.2)). Every
site of a normalized realization is in `C`, by its distances to the two endpoints. -/
def candSet (D : List ℕ) : Finset ℕ :=
  {0, diam D} ∪ (Finset.range (diam D)).filter fun d ↦ 0 < d ∧ d ∈ D ∧ diam D - d ∈ D

/-- The polynomial `h(x) = x^L (n + ∑_{d ∈ D} (x^d + x^{-d}))` of equation (3.1), with the sum
over `D` with multiplicity. -/
noncomputable def hPoly (D : List ℕ) : ℤ[X] :=
  C (numPoints D : ℤ) * X ^ diam D + (D.map fun d ↦ X ^ (diam D + d) + X ^ (diam D - d)).sum

/-- `h` with rational coefficients. -/
noncomputable def hQ (D : List ℕ) : ℚ[X] := (hPoly D).map (Int.castRingHom ℚ)

/-- `h` with complex coefficients. -/
noncomputable def hC (D : List ℕ) : ℂ[X] := (hPoly D).map (Int.castRingHom ℂ)

/-! ### Polynomials -/

/-- The operator `𝒟 = x d/dx`. -/
noncomputable def dOp {R : Type*} [CommSemiring R] (p : R[X]) : R[X] := X * derivative p

/-- `b_P = (𝒟P) P^# - P (𝒟P^#)` (equation (3.3)), with `P^# = Polynomial.reverse P`. -/
noncomputable def bPoly {R : Type*} [CommRing R] (P : R[X]) : R[X] :=
  dOp P * P.reverse - P * dOp P.reverse

/-- `P` is a realizing polynomial of `D` **with coefficients in `{0, 1}`**: its constant term is
`1`, its degree is the diameter, and `P P^# = h`. These are the site polynomials of the normalized
realizations of `D` without coincident points; the general notion is `IsRealizingM`. -/
def IsRealizing (D : List ℕ) (P : ℤ[X]) : Prop :=
  (∀ k, P.coeff k = 0 ∨ P.coeff k = 1) ∧ P.coeff 0 = 1 ∧ P.natDegree = diam D ∧
    P * P.reverse = hPoly D

/-- `b` is **centered**: supported on the support `T` of `h`, symmetric under
`x^{2L} b(1/x) = b(x)`, and with coefficients zero at `0` and `2L`. -/
def IsCentered {R : Type*} [Semiring R] (D : List ℕ) (b : R[X]) : Prop :=
  (∀ a, b.coeff a ≠ 0 → (hPoly D).coeff a ≠ 0) ∧
    (∀ a ≤ 2 * diam D, b.coeff a = b.coeff (2 * diam D - a)) ∧
    b.coeff 0 = 0 ∧ b.coeff (2 * diam D) = 0

/-! ### Residues -/

/-- The residue of `b(x) / (x h(x)) dx` at a root `α ≠ 0` of `h` of multiplicity `e`, when
`(x - α)^(e - 1)` divides `b`: writing `b = (x - α)^(e - 1) b₁` and `h = (x - α)^e h₁`, it is
`b₁(α) / (α h₁(α))`. -/
noncomputable def residue (h b : ℂ[X]) (α : ℂ) : ℂ :=
  (b /ₘ (X - C α) ^ (h.rootMultiplicity α - 1)).eval α /
    (α * (h /ₘ (X - C α) ^ h.rootMultiplicity α).eval α)

/-- The differential `b(x) / (x h(x)) dx` has **at most simple poles and real residues** at the
roots of `h`. (For centered `b` it is regular at `0` and at infinity.) -/
def HasSimpleRealResidues (h b : ℂ[X]) : Prop :=
  ∀ α : ℂ, h.IsRoot α →
    (X - C α) ^ (h.rootMultiplicity α - 1) ∣ b ∧ (residue h b α).im = 0

/-! ### The semidefinite system (§4) -/

/-- The index set `I = C × C`; `i = (u, v)` stands for the monomial `q_i = z^u w^v`. -/
abbrev Idx (D : List ℕ) : Type := ↥(candSet D) × ↥(candSet D)

variable {R : Type*} [CommRing R]

/-- The coefficient of `z^a w^b` in `N_G = ∑_{i,j} G_{ij} q_i q_j^*`: the pair `i = (u, v)`,
`j = (s, t)` contributes `G_{ij}` at `(u + t, v + s)`. -/
def NG (D : List ℕ) (G : Matrix (Idx D) (Idx D) R) (a b : ℕ) : R :=
  ∑ i, ∑ j, if (i.1 : ℕ) + (j.2 : ℕ) = a ∧ (i.2 : ℕ) + (j.1 : ℕ) = b then G i j else 0

/-- The coefficient of `z^a w^b` in `J_G = ∑_{i,j} G_{ij} ((D_z q_i) q_j^* - q_i (D_z q_j^*))`:
the pair `i = (u, v)`, `j = (s, t)` contributes `(u - t) G_{ij}` at `(u + t, v + s)`. -/
def JG (D : List ℕ) (G : Matrix (Idx D) (Idx D) R) (a b : ℕ) : R :=
  ∑ i, ∑ j, if (i.1 : ℕ) + (j.2 : ℕ) = a ∧ (i.2 : ℕ) + (j.1 : ℕ) = b then
    (((i.1 : ℕ) : R) - ((j.2 : ℕ) : R)) * G i j else 0

/-- `b_G(z) = J_G(z, 0)`: the terms with `v = s = 0`. -/
noncomputable def bGPoly (D : List ℕ) (G : Matrix (Idx D) (Idx D) R) : R[X] :=
  ∑ i, ∑ j, if (i.2 : ℕ) = 0 ∧ (j.1 : ℕ) = 0 then
    C ((((i.1 : ℕ) : R) - ((j.2 : ℕ) : R)) * G i j) * X ^ ((i.1 : ℕ) + (j.2 : ℕ)) else 0

/-- The vector `v_P` of Lemma 4.1: the coefficient vector of `P(z) P^#(w)`, so
`(v_P)_{(u, v)} = [x^u] P · [x^v] P^#`. -/
noncomputable def liftVec (D : List ℕ) (P : ℤ[X]) : Idx D → R :=
  fun i ↦ ((P.coeff (i.1 : ℕ) * P.reverse.coeff (i.2 : ℕ) : ℤ) : R)

/-- The affine set of equation (4.1) for coefficients in `{0, 1}`: symmetric `G` with
`N_G = h(z) h(w)`, `J_G = b_G(z) h(w)`, `tr G = n²` and `b_G` centered. The algorithm uses its
version for multisets, `InSliceM`. -/
def InSlice (D : List ℕ) (G : Matrix (Idx D) (Idx D) R) : Prop :=
  G.IsSymm ∧
    (∀ a b, NG D G a b = ((hPoly D).coeff a : R) * ((hPoly D).coeff b : R)) ∧
    (∀ a b, JG D G a b = (bGPoly D G).coeff a * ((hPoly D).coeff b : R)) ∧
    G.trace = ((numPoints D : R)) ^ 2 ∧
    IsCentered D (bGPoly D G)

/-! ### Matrix systems for the algorithm (§5) -/

/-- A sparse affine equation `∑_{((i, j), c)} c · G_{ij} = r` on a matrix with natural-number
indices. -/
abbrev MatEq : Type := List ((ℕ × ℕ) × ℚ) × ℚ

/-- A list of sparse affine equations. -/
abbrev MatSys : Type := List MatEq

/-- The entry `(i, j)` of an `m × m` matrix, `0` out of range. -/
def entryD {m : ℕ} {K : Type*} [Zero K] (G : Matrix (Fin m) (Fin m) K) (i j : ℕ) : K :=
  if h : i < m ∧ j < m then G ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- `G` satisfies the equation `e`. -/
def MatEq.Holds {m : ℕ} {K : Type*} [Field K] (e : MatEq) (G : Matrix (Fin m) (Fin m) K) : Prop :=
  (e.1.map fun p ↦ (p.2 : K) * entryD G p.1.1 p.1.2).sum = (e.2 : K)

/-- The affine set of symmetric `m × m` matrices with trace `T₀` satisfying the equations
`eqs`. -/
def InAff {K : Type*} [Field K] (m T₀ : ℕ) (eqs : MatSys) (G : Matrix (Fin m) (Fin m) K) :
    Prop :=
  G.IsSymm ∧ G.trace = (T₀ : K) ∧ ∀ e ∈ eqs, e.Holds G

/-- The candidate sites in increasing order. -/
def candList (D : List ℕ) : List ℕ := (candSet D).sort (· ≤ ·)

/-- Numbering `C × C` by `Fin (|C|²)`: `(C[k], C[l]) ↦ k |C| + l`, with `C` in increasing
order. -/
def idxEquiv (D : List ℕ) : Idx D ≃ Fin ((candSet D).card * (candSet D).card) :=
  (((candSet D).orderIsoOfFin rfl).toEquiv.symm.prodCongr
    ((candSet D).orderIsoOfFin rfl).toEquiv.symm).trans finProdFinEquiv

end Turnpike
