module

public import Background.Arith.Data
public import Background.LinAlg.Main
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Exact rational linear algebra: interface

Exact linear algebra over `ℚ`, with specifications and polynomial-time certificates:
determinants, inverses, affine charts of solution sets (`chart`), greedy bases of spans
(`indepIdx`) and a positive-semidefiniteness test that returns a negative direction (`psdTest`,
which serves as a separation oracle for the ellipsoid method).

The implementations and proofs are in `Background/LinAlg/` (namespace `Background.LinAlg.Impl`,
collected in `Background/LinAlg/Main.lean`).

Dimensions and indices are in unary (`encUnary`), rationals in lowest terms (`encQ`).
-/

@[expose] public section

namespace Background.LinAlg

open Turing.MultiTapeTM Matrix

/-! ### Determinants and inverses -/

/-- The determinant of the `n × n` matrix read off `A`. -/
noncomputable def det (n : ℕ) (A : QMat) : ℚ := (matOf n n A).det

/-- The inverse of the `n × n` matrix read off `A` (Mathlib's convention: `0` if singular). -/
noncomputable def inv (n : ℕ) (A : QMat) : QMat := listOfMat (matOf n n A)⁻¹

theorem det_polytime :
    ComputableInPolyTime (fun p : ℕ × QMat ↦ det p.1 p.2) (encPair encUnary encQMat) encQ :=
  Impl.det_polytime

theorem inv_polytime :
    ComputableInPolyTime (fun p : ℕ × QMat ↦ inv p.1 p.2) (encPair encUnary encQMat) encQMat :=
  Impl.inv_polytime

/-! ### Affine charts -/

/-- An affine chart `(x₀, dirs, free)` of a solution set: the solutions are
`x₀ + ∑ⱼ tⱼ dirs[j]`, and the coordinates at the indices `free[l]` are the parameters `t_l`. -/
abbrev ChartData : Type := QVec × List QVec × List ℕ

/-- `x` solves `A x = b` (`A` read as an `r × c` matrix, `b` as a vector of length `r`), over a
field `K` of characteristic zero. -/
def Solves {K : Type*} [Field K] [CharZero K] (r c : ℕ) (A : QMat) (b : QVec) (x : Fin c → K) :
    Prop :=
  (matOf r c A).map (fun q : ℚ ↦ (q : K)) *ᵥ x = fun i ↦ ((vecOf r b i : ℚ) : K)

/-- An affine chart of the solutions of `A x = b`, or `none` if there are none (Gaussian
elimination; the free coordinates are the non-pivot columns). -/
def chart (r c : ℕ) (A : QMat) (b : QVec) : Option ChartData := Impl.chart r c A b

theorem chart_none {r c : ℕ} {A : QMat} {b : QVec} (h : chart r c A b = none)
    (K : Type) [Field K] [CharZero K] (x : Fin c → K) : ¬ Solves r c A b x :=
  Impl.chart_none h K x

theorem chart_some {r c : ℕ} {A : QMat} {b : QVec} {x₀ : QVec} {dirs : List QVec}
    {free : List ℕ} (h : chart r c A b = some (x₀, dirs, free)) :
    x₀.length = c ∧ (∀ v ∈ dirs, v.length = c) ∧
      free.length = dirs.length ∧ free.Nodup ∧ (∀ f ∈ free, f < c) ∧
      (∀ l ∈ free, x₀.getD l 0 = 0) ∧
      (∀ (j l : ℕ) (hj : j < dirs.length) (hl : l < free.length),
        dirs[j].getD free[l] 0 = if j = l then 1 else 0) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x : Fin c → K),
        Solves r c A b x ↔ ∃ t : Fin dirs.length → K,
          x = fun i ↦ ((vecOf c x₀ i : ℚ) : K) + ∑ j, t j * ((vecOf c dirs[j] i : ℚ) : K) :=
  Impl.chart_some h

theorem chart_polytime :
    ComputableInPolyTime (fun p : ℕ × ℕ × QMat × QVec ↦ chart p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encUnary (encPair encUnary (encPair encQMat encQVec)))
      (encOption (encPair encQVec (encPair (encList encQVec) (encList encUnary)))) :=
  Impl.chart_polytime

/-! ### Greedy bases of spans -/

open Classical in
/-- The greedy basis of the span of `vs` (vectors of length `c`): the indices `i` such that
`vs[i]` is not in the span of the earlier vectors, in increasing order. -/
noncomputable def indepIdx (c : ℕ) (vs : List QVec) : List ℕ :=
  (List.range vs.length).filter fun i ↦
    vecOf c (vs.getD i []) ∉ Submodule.span ℚ (Set.range fun k : Fin i ↦ vecOf c (vs.getD k []))

theorem linearIndependent_indepIdx (c : ℕ) (vs : List QVec) :
    LinearIndependent ℚ fun k : Fin (indepIdx c vs).length ↦
      vecOf c (vs.getD (indepIdx c vs)[k] []) :=
  Impl.linearIndependent_indepIdx c vs

theorem span_indepIdx (c : ℕ) (vs : List QVec) :
    Submodule.span ℚ (Set.range fun k : Fin (indepIdx c vs).length ↦
        vecOf c (vs.getD (indepIdx c vs)[k] [])) =
      Submodule.span ℚ (Set.range fun i : Fin vs.length ↦ vecOf c vs[i]) :=
  Impl.span_indepIdx c vs

theorem indepIdx_polytime :
    ComputableInPolyTime (fun p : ℕ × List QVec ↦ indepIdx p.1 p.2)
      (encPair encUnary (encList encQVec)) (encList encUnary) :=
  Impl.indepIdx_polytime

/-! ### Positive-semidefiniteness test -/

/-- For a symmetric `n × n` matrix `M`: `none` if `M` is positive semidefinite, otherwise
`some u` with `uᵀ M u < 0` (symmetric elimination). -/
def psdTest (n : ℕ) (M : QMat) : Option QVec := Impl.psdTest n M

theorem psdTest_none {n : ℕ} {M : QMat} (hM : (matOf n n M).IsSymm) (h : psdTest n M = none) :
    (matOf n n M).PosSemidef :=
  Impl.psdTest_none hM h

theorem psdTest_some {n : ℕ} {M : QMat} {u : QVec} (hM : (matOf n n M).IsSymm)
    (h : psdTest n M = some u) : vecOf n u ⬝ᵥ (matOf n n M *ᵥ vecOf n u) < 0 :=
  Impl.psdTest_some hM h

theorem psdTest_polytime :
    ComputableInPolyTime (fun p : ℕ × QMat ↦ psdTest p.1 p.2) (encPair encUnary encQMat)
      (encOption encQVec) :=
  Impl.psdTest_polytime

end Background.LinAlg
