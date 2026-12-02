module

public import CslibFrontier.Computability.Circuit.Rational.Runtime.Determinant
public import Background.Arith.Data
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Floor

/-!
# LLL reduction on lists

The algorithm of Lemma A.2 as a program on integer tables (`ZMat`, lists of rows read through
`Cslib.rowEntry`, missing entries `0`). The basis is an integer `d × d` table `B` whose columns are
the basis vectors; `H` is the integer Gram matrix of the inner product.

* `intGram d G s`: the input Gram matrix times the product `s = scale d G` of the denominators of
  its entries, an integer matrix.
* `gram d H B = Bᵀ H B`, its leading minors `deltas d A` (`Δ₀, …, Δ_d`) and the minors `lams d A`
  (`λ_ij` on the rows `0..j` and the columns `0..j-1, i`), all by cslib-frontier's division-free
  integer determinant. The Gram–Schmidt data are `g_j = Δ_{j+1} / Δ_j` and `μ_ij = λ_ij / Δ_{j+1}`.
* `coeffs Δ Λ i`: the size-reduction coefficients of column `i`, by the rounding recursion
  `c_j = round ((λ_ij - ∑_{j<t<i} c_t λ_tj) / Δ_{j+1})` for `j = i-1, …, 0`; `reduce` subtracts
  `∑_j c_ij b_j` from every column `b_i` at once (against the unreduced columns, which is
  legitimate since the Gram–Schmidt coefficients transform by `Uᵀ L`).
* `violation`: the first `k` with `g_{k+1} < (3/4 - μ_{k+1,k}²) g_k`, tested on integers as
  `4 Δ_{k+2} Δ_k + 4 λ_{k+1,k}² < 3 Δ_{k+1}²`; `swapCols` swaps the columns `k, k+1`.
* `step`: one pass (size reduction, then the first swap, or stop). A pass whose reduced basis has an
  entry above `bmax` stops instead; this never happens for positive definite input, and it keeps
  every state small on every input.
* `lll d G`: `fuel d e` passes from the identity, then the squared Gram–Schmidt lengths of the
  final basis for `G` (divided by `s`).
-/

@[expose] public section

open Background

namespace Turnpike.LLL.Impl

open Cslib Cslib.Circuits Turing.MultiTapeTM

/-- Entry `(i, j)` of an integer table (missing entries read as `0`). -/
abbrev ent (A : ZMat) (i j : ℕ) : ℤ := rowEntry A i j

/-- The Gram matrix `Bᵀ H B` of the columns of `B`. -/
def gram (d : ℕ) (H B : ZMat) : ZMat :=
  tabulateTable d d fun a b ↦ ((List.range d).map fun c ↦ ((List.range d).map fun e ↦
    ent B c a * ent H c e * ent B e b).sum).sum

/-- The leading principal minors `Δ₀, …, Δ_d`. -/
def deltas (d : ℕ) (A : ZMat) : List ℤ :=
  (List.range (d + 1)).map fun k ↦ Rational.detRows (tabulateTable k k fun a b ↦ ent A a b)

/-- The minors `λ_ij` on the rows `0, …, j` and the columns `0, …, j - 1, i`. -/
def lams (d : ℕ) (A : ZMat) : ZMat :=
  tabulateTable d d fun i j ↦
    Rational.detRows (tabulateTable (j + 1) (j + 1) fun a b ↦ ent A a (if b = j then i else b))

/-- `r / q` rounded to the nearest integer. -/
def rnd (r q : ℤ) : ℤ := ⌊(r : ℚ) / q + 1 / 2⌋

/-- The rounding step at `j` for column `i`, given the coefficients `cs` found so far (zero at the
indices not yet visited). -/
def coeffAt (Δ : List ℤ) (Λ : ZMat) (i : ℕ) (cs : List ℤ) (j : ℕ) : ℤ :=
  rnd (ent Λ i j - ((List.range i).map fun t ↦ cs.getD t 0 * ent Λ t j).sum) (Δ.getD (j + 1) 0)

/-- `cs` (of length `i`) with the entry `j` replaced by `c`. -/
def setAt (i : ℕ) (cs : List ℤ) (j : ℕ) (c : ℤ) : List ℤ :=
  (List.range i).map fun t ↦ if t = j then c else cs.getD t 0

/-- The `m`-th step of the rounding recursion for column `p.2.2`: it visits `j = i - 1 - m`. -/
def coeffStep (p : List ℤ × ZMat × ℕ) (cs : List ℤ) (m : ℕ) : List ℤ :=
  setAt p.2.2 cs (p.2.2 - 1 - m) (coeffAt p.1 p.2.1 p.2.2 cs (p.2.2 - 1 - m))

/-- The size-reduction coefficients `c_i0, …, c_i(i-1)` of column `i`. -/
def coeffs (Δ : List ℤ) (Λ : ZMat) (i : ℕ) : List ℤ :=
  (List.range i).foldl (coeffStep (Δ, Λ, i)) (List.replicate i 0)

/-- The table of all size-reduction coefficients (row `i` for column `i`). -/
def coeffTable (d : ℕ) (Δ : List ℤ) (Λ : ZMat) : ZMat :=
  (List.range d).map (coeffs Δ Λ)

/-- Column `i` minus `∑_j C_ij` times column `j`. -/
def reduce (d : ℕ) (B C : ZMat) : ZMat :=
  tabulateTable d d fun k i ↦ ent B k i - ((List.range d).map fun j ↦ ent C i j * ent B k j).sum

/-- Size reduction of all columns of `B`. -/
def reduced (d : ℕ) (H B : ZMat) : ZMat :=
  reduce d B (coeffTable d (deltas d (gram d H B)) (lams d (gram d H B)))

/-- The Lovász condition fails at `k`. -/
def violates (Δ : List ℤ) (Λ : ZMat) (k : ℕ) : Bool :=
  decide (4 * Δ.getD (k + 2) 0 * Δ.getD k 0 + 4 * ent Λ (k + 1) k ^ 2 < 3 * Δ.getD (k + 1) 0 ^ 2)

/-- The first violation of the Lovász condition. -/
def violation (d : ℕ) (Δ : List ℤ) (Λ : ZMat) : Option ℕ :=
  (List.range (d - 1)).find? (violates Δ Λ)

/-- Swap the columns `k` and `k + 1`. -/
def swapCols (d : ℕ) (B : ZMat) (k : ℕ) : ZMat :=
  tabulateTable d d fun a b ↦ ent B a (if b = k then k + 1 else if b = k + 1 then k else b)

/-- Every stored entry lies in `[-M, M]`. -/
def bounded (M : ℤ) (B : ZMat) : Bool :=
  B.all fun row ↦ row.all fun z ↦ decide (z ≤ M) && decide (-M ≤ z)

/-- The rest of a pass, after size reduction gave `B1`: stop if `B1` is too large (keeping `B`),
stop if `B1` satisfies the Lovász conditions, and otherwise swap the first violation. -/
def afterReduce (d : ℕ) (H : ZMat) (M : ℤ) (B B1 : ZMat) : ZMat × Bool :=
  if bounded M B1 then
    (violation d (deltas d (gram d H B1)) (lams d (gram d H B1))).elim (B1, true)
      fun k ↦ (swapCols d B1 k, false)
  else (B, true)

/-- One pass on the state `(basis, stopped)`, with parameters `(d, H, bmax)`. -/
def step (p : ℕ × ZMat × ℤ) (s : ZMat × Bool) : ZMat × Bool :=
  if s.2 then s else afterReduce p.1 p.2.1 p.2.2 s.1 (reduced p.1 p.2.1 s.1)

/-- Entry `(a, b)` of a rational matrix (missing entries read as `0`). -/
def entQ (G : QMat) (a b : ℕ) : ℚ := (G.getD a []).getD b 0

/-- The product of the denominators of the entries of the `d × d` matrix read off `G`. -/
def scale (d : ℕ) (G : QMat) : ℤ :=
  ((List.range d).map fun a ↦ ((List.range d).map fun b ↦ ((entQ G a b).den : ℤ)).prod).prod

/-- The integer Gram matrix `s G`. -/
def intGram (d : ℕ) (G : QMat) (s : ℤ) : ZMat :=
  tabulateTable d d fun a b ↦ ((s : ℚ) * entQ G a b).num

/-- A size exponent: every entry of `H` is below `2 ^ expo d H`, and `expo d H > d`. -/
def expo (d : ℕ) (H : ZMat) : ℕ := d + (encZMat H).length + 1

/-- The number of passes. -/
def fuel (d e : ℕ) : ℕ := 3 * (d * d * e) + 1

/-- The bound on the entries of every stored basis. -/
def bmax (d e : ℕ) : ℤ := 2 ^ ((d + 1) * (d + 1) * e)

/-- The identity basis. -/
def ident (d : ℕ) : ZMat := tabulateTable d d fun a b ↦ if a = b then 1 else 0

/-- The passes, from the identity. -/
def run (d : ℕ) (H : ZMat) : ZMat × Bool :=
  (step (d, H, bmax d (expo d H)))^[fuel d (expo d H)] (ident d, false)

/-- The squared Gram–Schmidt lengths of the basis `B` for the inner product `H / s`. -/
def lengths (d : ℕ) (H B : ZMat) (s : ℤ) : QVec :=
  (List.range d).map fun j ↦
    ((deltas d (gram d H B)).getD (j + 1) 0 : ℚ) / (((deltas d (gram d H B)).getD j 0 : ℚ) * s)

/-- **LLL reduction** of `ℤ^d` in the inner product with Gram matrix `G`: the reduced basis (its
columns) and its squared Gram–Schmidt lengths. -/
def lll (d : ℕ) (G : QMat) : ZMat × QVec :=
  ((run d (intGram d G (scale d G))).1,
    lengths d (intGram d G (scale d G)) (run d (intGram d G (scale d G))).1 (scale d G))

end Turnpike.LLL.Impl
