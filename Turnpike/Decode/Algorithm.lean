module

public import Turnpike.Decode.Basic
public import Turnpike.DefsM
public import Turnpike.Setup.API
public import Turnpike.SetupM.API
public import Background.LinAlg.API
public import Turnpike.IntRoots.API

/-!
# The decoder

The algorithm of §7 of the paper (Algorithm 7.4), on an instance `D` and a list `W` of sparse
polynomials spanning the computed space. It uses `d = min |W| (sBound D)` coordinates `t_l` (the
coefficients of `b = ∑_l t_l W_l`, so `a(t) = (𝒟h + b(t)) / 2`) and the site variables `p_j`,
`j ∈ C`.

1. **Rows.** `gRow k` and `fRow k` are the coefficients of `x^k` in `G = P P^# - h` and
   `F = h 𝒟P - a(t) P`, as lists of terms; `gens` lists the products `t^β [x^k] G`
   (`|β| ≤ sBound + 1`, `k` in the support list `kG`) and `t^β p_i [x^k] F` (`|β| ≤ sBound`,
   `i ∈ C`, `k ∈ kF`). With the monomials `t^β`, `|β| ≤ sBound`, as further columns (`cols`), the
   reduction of a monomial `t^μ` of degree `sBound + 1` (Lemma 7.3) is the solution of one linear
   system (`sysMat`, `rhsOf`) over the keys of all terms; `red` keeps its part on the monomials.
2. **Multiplication matrix.** `tcol β l` is the column of multiplication by `t_l` at the monomial
   `t^β` (the monomial `t^{β + e_l}` itself, or its reduction when `|β| = sBound`), and `mMat` is
   multiplication by the packing `λ(t) = ∑_i (b_{E_i}(t) + H) β₀^i`, where `E` lists the exponents
   of `W` (`wExps`), `H = L h(1)` (`hBound`) and `β₀ = 2H + 1` (`base`).
3. **Characteristic polynomial.** Its values at `0, …, N` are determinants (`charVals`); its
   coefficients solve a Vandermonde system (`charCoefs`).
4. **Candidates.** For each integer root `r < β₀^{|E|}` (`intRoots`), the digits of `r` give the
   coefficients of `b` on `E` (`bOf`); the system `F = 0`, `P(1) = n` for the sites (`pSys`) is
   solved, and the solution gives a site list (`sitesFrom`).

Every step is a polynomial-time computation once `d ≤ sBound D`; `decode` returns `[]` unless
`|W| ≤ sBound D`.
-/

@[expose] public section

open Background

namespace Turnpike.Decode.Impl

open Turnpike

/-! ### Instance data -/

/-- The coefficient `h_k`. -/
def hCoef (D : List ℕ) (k : ℕ) : ℚ := ((sparseCoeff (hSparse D) k : ℤ) : ℚ)

/-- The number of coordinates: `|W|`, capped at `sBound D`. -/
def dim (D : List ℕ) (W : List (List (ℕ × ℚ))) : ℕ := min W.length (sBound D)

/-- The sorted pair `[min i j, max i j]`. -/
def pKey (i j : ℕ) : List ℕ := if i ≤ j then [i, j] else [j, i]

/-- The ordered pairs of candidate sites. -/
def pairs (D : List ℕ) : List (ℕ × ℕ) :=
  (candList D).flatMap fun i ↦ (candList D).map fun j ↦ (i, j)

/-- The exponents of the terms of `W`, without repetition. -/
def wExps (W : List (List (ℕ × ℚ))) : List ℕ := dd (W.flatMap fun w ↦ w.map Prod.fst)

/-- The possible exponents of `G = P P^# - h`. -/
def kG (D : List ℕ) : List ℕ :=
  dd ((pairs D).map (fun ij ↦ ij.1 + (diam D - ij.2)) ++ (hSparse D).map Prod.fst)

/-- The possible exponents of `F = h 𝒟P - a(t) P`. -/
def kF (D : List ℕ) (W : List (List (ℕ × ℚ))) : List ℕ :=
  dd (((hSparse D).map Prod.fst ++ wExps W).flatMap fun m ↦ (candList D).map (m + ·))

/-! ### Rows -/

/-- `[x^k] G`, with `G = P P^# - h` and `P^# = ∑_j p_j x^{L - j}`. -/
def gRow (d : ℕ) (D : List ℕ) (k : ℕ) : List Term :=
  ((pairs D).filter fun ij ↦ decide (ij.1 + (diam D - ij.2) = k)).map
      (fun ij ↦ ((zeroVec d, pKey ij.1 ij.2), (1 : ℚ))) ++
    [((zeroVec d, []), -hCoef D k)]

/-- `[x^k] F`, with `F = h 𝒟P - a(t) P` and `a(t) = (𝒟h + ∑_l t_l W_l) / 2`. -/
def fRow (d : ℕ) (D : List ℕ) (W : List (List (ℕ × ℚ))) (k : ℕ) : List Term :=
  (candList D).flatMap fun j ↦
    if j ≤ k then
      ((zeroVec d, [j]), ((j : ℚ) - ((k - j : ℕ) : ℚ) / 2) * hCoef D (k - j)) ::
        (List.range d).map fun l ↦ ((unitVec d l, [j]), -sparseCoeff (W.getD l []) (k - j) / 2)
    else []

/-- Multiplication by `t^β`. -/
def shiftT (β : List ℕ) (g : List Term) : List Term :=
  g.map fun t ↦ ((tAdd β t.1.1, t.1.2), t.2)

/-- Multiplication by `p_i` of terms with one site each. -/
def mulP (i : ℕ) (g : List Term) : List Term :=
  g.map fun t ↦ ((t.1.1, pKey i (t.1.2.headD 0)), t.2)

/-- The generators of the row space: `t^β [x^k] G` and `t^β p_i [x^k] F`. -/
def gens (d s : ℕ) (D : List ℕ) (W : List (List (ℕ × ℚ))) : List (List Term) :=
  ((monos d (s + 1)).flatMap fun β ↦ (kG D).map fun k ↦ shiftT β (gRow d D k)) ++
    ((monos d s).flatMap fun β ↦ (candList D).flatMap fun i ↦
      (kF D W).map fun k ↦ shiftT β (mulP i (fRow d D W k)))

/-- The monomials of degree at most `s`, as columns. -/
def monoCols (d s : ℕ) : List (List Term) := (monos d s).map fun β ↦ [((β, []), 1)]

/-- All the columns of the reduction system. -/
def cols (d s : ℕ) (D : List ℕ) (W : List (List (ℕ × ℚ))) : List (List Term) :=
  monoCols d s ++ gens d s D W

/-- The keys of the reduction system: the monomials of degree at most `s + 1` and every key of a
column. -/
def keys (d s : ℕ) (D : List ℕ) (W : List (List (ℕ × ℚ))) : List Key :=
  dd ((monos d (s + 1)).map (fun β ↦ (β, [])) ++ (cols d s D W).flatMap fun g ↦ g.map Prod.fst)

/-- The matrix of the reduction system: the coefficient of each key in each column. -/
def sysMat (d s : ℕ) (D : List ℕ) (W : List (List (ℕ × ℚ))) : QMat :=
  (keys d s D W).map fun κ ↦ (cols d s D W).map fun g ↦ coefAt g κ

/-- The right side of the reduction system for the monomial `t^μ`. -/
def rhsOf (d s : ℕ) (D : List ℕ) (W : List (List (ℕ × ℚ))) (μ : List ℕ) : QVec :=
  (keys d s D W).map fun κ ↦ if κ = (μ, []) then 1 else 0

/-- The reduction of `t^μ`: its coefficients on the monomials of degree at most `s`. -/
def red (d s : ℕ) (D : List ℕ) (W : List (List (ℕ × ℚ))) (μ : List ℕ) : QVec :=
  match LinAlg.chart (keys d s D W).length (cols d s D W).length (sysMat d s D W)
      (rhsOf d s D W μ) with
  | some c => c.1.take (monos d s).length
  | none => []

/-! ### The multiplication matrix -/

/-- `H = L h(1)`, with `h(1) = n + 2 |D|`: a bound on the coefficients of `b_P`. -/
def hBound (D : List ℕ) : ℕ := diam D * (numPoints D + 2 * D.length)

/-- `β₀ = 2H + 1`. -/
def base (D : List ℕ) : ℕ := 2 * hBound D + 1

/-- The exponent vector `β + e_l`. -/
def incr (d : ℕ) (β : List ℕ) (l : ℕ) : List ℕ := tAdd β (unitVec d l)

/-- The column of multiplication by `t_l` at the monomial `t^β`. -/
def tcol (d s : ℕ) (D : List ℕ) (W : List (List (ℕ × ℚ))) (β : List ℕ) (l : ℕ) : QVec :=
  if incr d β l ∈ monos d s then (monos d s).map fun β' ↦ if β' = incr d β l then 1 else 0
  else red d s D W (incr d β l)

/-- The coefficient of `t_l` in `λ(t) = ∑_i (b_{E_i}(t) + H) β₀^i`. -/
def lamCoef (D : List ℕ) (W : List (List (ℕ × ℚ))) (l : ℕ) : ℚ :=
  ((List.range (wExps W).length).map fun i ↦
    (base D : ℚ) ^ i * sparseCoeff (W.getD l []) ((wExps W).getD i 0)).sum

/-- The constant term of `λ(t)`. -/
def lam0 (D : List ℕ) (W : List (List (ℕ × ℚ))) : ℚ :=
  ((List.range (wExps W).length).map fun i ↦ (hBound D : ℚ) * (base D : ℚ) ^ i).sum

/-- The columns `tcol β l`, for every monomial `β` of degree at most `s` and every `l < d`. -/
def colsData (d s : ℕ) (D : List ℕ) (W : List (List (ℕ × ℚ))) : List (List QVec) :=
  (monos d s).map fun β ↦ (List.range d).map (tcol d s D W β)

/-- The matrix of multiplication by `λ(t)` from its columns. -/
def mMatOf (N d : ℕ) (c0 : ℚ) (lc : QVec) (cd : List (List QVec)) : QMat :=
  (List.range N).map fun a ↦ (List.range N).map fun b ↦
    (if a = b then c0 else 0) +
      ((List.range d).map fun l ↦ lc.getD l 0 * ((cd.getD b []).getD l []).getD a 0).sum

/-- The matrix of multiplication by `λ(t)` on the monomials of degree at most `s`. -/
def mMat (d s : ℕ) (D : List ℕ) (W : List (List (ℕ × ℚ))) : QMat :=
  mMatOf (monos d s).length d (lam0 D W) ((List.range d).map (lamCoef D W)) (colsData d s D W)

/-! ### The characteristic polynomial -/

/-- `k I - M`. -/
def shiftMat (N : ℕ) (M : QMat) (k : ℚ) : QMat :=
  (List.range N).map fun a ↦ (List.range N).map fun b ↦
    (if a = b then k else 0) - (M.getD a []).getD b 0

/-- The values of `det (x I - M)` at `x = 0, …, N`. -/
noncomputable def charVals (N : ℕ) (M : QMat) : QVec :=
  (List.range (N + 1)).map fun k : ℕ ↦ LinAlg.det N (shiftMat N M (k : ℚ))

/-- The Vandermonde matrix of the points `0, …, N`. -/
def vand (N : ℕ) : QMat :=
  (List.range (N + 1)).map fun k : ℕ ↦ (List.range (N + 1)).map fun j : ℕ ↦ (k : ℚ) ^ j

/-- The coefficients of `det (x I - M)`, constant term first. -/
noncomputable def charCoefs (N : ℕ) (M : QMat) : QVec :=
  match LinAlg.chart (N + 1) (N + 1) (vand N) (charVals N M) with
  | some c => c.1
  | none => []

/-! ### Candidates -/

/-- The digits of `r` in base `β₀`, shifted by `-H`: the coefficients of `b` on `wExps W`. -/
def digitsOf (D : List ℕ) (W : List (List (ℕ × ℚ))) (r : ℕ) : QVec :=
  (List.range (wExps W).length).map fun i ↦ ((r / base D ^ i % base D : ℕ) : ℚ) - (hBound D : ℚ)

/-- The polynomial `b` decoded from `r`. -/
def bOf (D : List ℕ) (W : List (List (ℕ × ℚ))) (r : ℕ) : List (ℕ × ℚ) :=
  (wExps W).zip (digitsOf D W r)

/-- The coefficient of `x^k` in `h 𝒟P - a P` as a linear form in the sites, for
`a = (𝒟h + b) / 2`. -/
def pRow (D : List ℕ) (b : List (ℕ × ℚ)) (k : ℕ) : QVec :=
  (candList D).map fun j ↦
    if j ≤ k then ((j : ℚ) - ((k - j : ℕ) : ℚ) / 2) * hCoef D (k - j) - sparseCoeff b (k - j) / 2
    else 0

/-- The system `F = 0`, `P(1) = n` for the sites. -/
def pSys (D : List ℕ) (W : List (List (ℕ × ℚ))) (b : List (ℕ × ℚ)) : QMat :=
  (kF D W).map (pRow D b) ++ [(candList D).map fun _ ↦ 1]

/-- The right side of `pSys`. -/
def pRhs (D : List ℕ) (W : List (List (ℕ × ℚ))) : QVec :=
  (kF D W).map (fun _ ↦ 0) ++ [(numPoints D : ℚ)]

/-- The site list of a solution: each candidate site with its multiplicity (rounded down and
capped at `n`). -/
def sitesFrom (D : List ℕ) (x : QVec) : List ℕ :=
  ((candList D).zip x).flatMap fun kq ↦ List.replicate (min ⌊kq.2⌋.toNat (numPoints D)) kq.1

/-- The site list decoded from a root `r`, if the system for the sites is solvable. -/
def decodeRoot (D : List ℕ) (W : List (List (ℕ × ℚ))) (r : ℕ) : Option (List ℕ) :=
  (LinAlg.chart ((kF D W).length + 1) (candList D).length (pSys D W (bOf D W r))
    (pRhs D W)).map fun c ↦ sitesFrom D c.1

/-- The decoder with `d` coordinates and degree bound `s`. -/
noncomputable def core (d s : ℕ) (D : List ℕ) (W : List (List (ℕ × ℚ))) : List (List ℕ) :=
  (intRoots (charCoefs (monos d s).length (mMat d s D W)) (base D ^ (wExps W).length)).filterMap
    (decodeRoot D W)

/-- **The decoder**: `[]` unless `|W| ≤ sBound D`. -/
noncomputable def decode (D : List ℕ) (W : List (List (ℕ × ℚ))) : List (List ℕ) :=
  if W.length ≤ sBound D then core (dim D W) (sBound D) D W else []

end Turnpike.Decode.Impl
