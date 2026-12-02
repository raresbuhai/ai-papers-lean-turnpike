module

public import Turnpike.DefsM
public import Background.Arith.Data
public import Turnpike.Setup.API
public import Background.LinAlg.API
public import Turnpike.Restrict.API

/-!
# Computing the span `W`: the algorithm

The computation of a basis of `W = span_ℚ b(𝒜_U ∩ Sym(ℚ))` from the output `(B, G_*)` of
`Restrict.restrict`, as a computable function on lists, for an arbitrary list `eqs` of sparse
affine equations on `m × m` matrices, `m = |C|²` (the system `𝒜` is `InAff m T₀ eqs`; the trace
`T₀` plays no role in the computation). It is used for `eqs = sliceSysM D` in
`Turnpike/SpanM/Main.lean`.

* The directions `𝓛` of the affine set `𝒜_U = {G ∈ 𝒜 : G supported on U}` are the solutions of a
  homogeneous linear system on the `m²` entries of a matrix (`dirRows`): symmetry, trace zero, the
  homogeneous parts of the equations `eqs`, and `G d = 0` for a spanning set of `U^⊥`
  (`nullVecs`, from a chart of `B x = 0`). A chart of this system (`dirVecs`) gives a spanning set
  of `𝓛`.
* The polynomials `b(G_*)` and `b(H)` for the spanning directions `H` (`gens`) span `W`; written
  as dense vectors on the list of all their exponents (`denseOf`, `expList`), a greedy basis of
  them (`greedyIdx`, by charts: a vector is kept when it is not a combination of the earlier ones)
  gives `basisWOf`.
-/

@[expose] public section

open Background

namespace Turnpike.SpanM.Impl

open Polynomial Matrix

/-! ### The notions of the interface -/

/-- `m = |C|²`. -/
abbrev dimM (D : List ℕ) : ℕ := (candSet D).card * (candSet D).card

/-- The matrix `G` on `Fin m`, read on `C × C`. -/
abbrev onIdx {D : List ℕ} {K : Type*} (G : Matrix (Fin (dimM D)) (Fin (dimM D)) K) :
    Matrix (Idx D) (Idx D) K :=
  G.submatrix (idxEquiv D) (idxEquiv D)

/-- `G` is supported on the span of the rows of `B`: it kills every vector orthogonal to them. -/
def SupportedOn {m : ℕ} (B : ZMat) (G : Matrix (Fin m) (Fin m) ℚ) : Prop :=
  ∀ x : Fin m → ℚ, (∀ w ∈ B, ∑ i, ((intVecOf m w i : ℤ) : ℚ) * x i = 0) → G *ᵥ x = 0

/-! ### Linear algebra by charts -/

/-- The base point and the directions of a chart, which span the solutions of a homogeneous
system (`[]` if there is no chart). -/
def chartVecs (c : Option LinAlg.ChartData) : List QVec :=
  c.elim [] fun d ↦ d.1 :: d.2.1

/-- The zero vector of length `r`. -/
def zeroVec (r : ℕ) : QVec := List.replicate r 0

/-- The `c × i` matrix whose columns are the first `i` vectors of `vs`. -/
def colMat (c i : ℕ) (vs : List QVec) : QMat :=
  (List.range c).map fun r ↦ (List.range i).map fun k ↦ (vs.getD k []).getD r 0

/-- The greedy basis of the span of `vs` (vectors of length `c`): the indices `i` such that
`vs[i]` is not a combination of the earlier vectors, decided by a chart. -/
def greedyIdx (c : ℕ) (vs : List QVec) : List ℕ :=
  (List.range vs.length).filter fun i ↦
    (LinAlg.chart c i (colMat c i vs) (vs.getD i [])).isNone

/-! ### The span `W` -/

/-- A row on the `m²` entries of an `m × m` matrix, the entry `(i, j)` at `j + m i` (as in
`finProdFinEquiv`), with coefficients `f i j`. -/
def matRow (m : ℕ) (f : ℕ → ℕ → ℚ) : QVec :=
  (List.range (m * m)).map fun c ↦ f (c / m) (c % m)

/-- The `m × m` matrix (as rows) of a vector on the `m²` entries. -/
def unflat (m : ℕ) (v : QVec) : QMat :=
  (List.range m).map fun i ↦ (List.range m).map fun j ↦ v.getD (j + m * i) 0

/-- A spanning set of `U^⊥ = {x : B x = 0}`. -/
def nullVecs (m : ℕ) (B : ZMat) : List QVec :=
  chartVecs (LinAlg.chart B.length m (B.map (List.map fun z : ℤ ↦ (z : ℚ))) (zeroVec B.length))

/-- Symmetry: `G_ab - G_ba = 0`. -/
def symRows (m : ℕ) : QMat :=
  (List.range m).flatMap fun a ↦ (List.range m).map fun b ↦
    matRow m fun i j ↦ (if i = a ∧ j = b then 1 else 0) - (if i = b ∧ j = a then 1 else 0)

/-- Trace zero. -/
def traceRow (m : ℕ) : QVec :=
  matRow m fun i j ↦ if i = j then 1 else 0

/-- The coefficient of `G_ij` in a sparse equation. -/
def eqCoeff (e : MatEq) (i j : ℕ) : ℚ :=
  ((e.1.filter fun q ↦ q.1 = (i, j)).map Prod.snd).sum

/-- The homogeneous part of a sparse equation. -/
def eqRow (m : ℕ) (e : MatEq) : QVec :=
  matRow m (eqCoeff e)

/-- Support: `(G d)_a = 0` for the vectors `d` of `nulls`. -/
def suppRows (m : ℕ) (nulls : List QVec) : QMat :=
  nulls.flatMap fun d ↦ (List.range m).map fun a ↦
    matRow m fun i j ↦ if i = a then d.getD j 0 else 0

/-- The homogeneous system whose solutions are the directions `𝓛` of `𝒜_U`, for `𝒜` cut out by
`eqs` on `m × m` matrices. -/
def dirRows (m : ℕ) (eqs : MatSys) (B : ZMat) : QMat :=
  symRows m ++ traceRow m :: (eqs.map (eqRow m) ++ suppRows m (nullVecs m B))

/-- A spanning set of `𝓛`, as vectors on the `m²` entries. -/
def dirVecs (m : ℕ) (eqs : MatSys) (B : ZMat) : List QVec :=
  chartVecs (LinAlg.chart (dirRows m eqs B).length (m * m) (dirRows m eqs B)
    (zeroVec (dirRows m eqs B).length))

/-- The generators `b(G_*)` and `b(H)`, `H` in the spanning set of `𝓛`, of `W`. -/
def gens (D : List ℕ) (eqs : MatSys) (B : ZMat) (Gs : QMat) : List (List (ℕ × ℚ)) :=
  bGFlat D Gs :: (dirVecs (dimM D) eqs B).map fun v ↦ bGFlat D (unflat (dimM D) v)

/-- All exponents listed in a list of sparse polynomials. -/
def expList (L : List (List (ℕ × ℚ))) : List ℕ :=
  L.flatMap (List.map Prod.fst)

/-- The coefficients of a sparse polynomial at the exponents `E`. -/
def denseOf (E : List ℕ) (l : List (ℕ × ℚ)) : QVec :=
  E.map (sparseCoeff l)

/-- **A basis of `W`** for the system `eqs`: a greedy basis of the generators `gens`. -/
def basisWOf (D : List ℕ) (eqs : MatSys) (B : ZMat) (Gs : QMat) : List (List (ℕ × ℚ)) :=
  (greedyIdx (expList (gens D eqs B Gs)).length
      ((gens D eqs B Gs).map (denseOf (expList (gens D eqs B Gs))))).map
    fun i ↦ (gens D eqs B Gs).getD i []

end Turnpike.SpanM.Impl
