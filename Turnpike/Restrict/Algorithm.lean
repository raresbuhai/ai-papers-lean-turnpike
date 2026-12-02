module

public import Turnpike.Defs
public import Background.Arith.Data
public import Background.LinAlg.API
public import Background.Ellipsoid.API
public import Turnpike.LLL.API

/-!
# The restriction algorithm

The algorithm of Proposition 5.1, on lists. The state is an integer basis `D` (a list of vectors
of length `m`) of the current subspace `U`, initially the standard basis. One round:

1. **Projector.** The Gram matrix `A = Dᵀ D` and the orthogonal projector `Π = D A⁻¹ Dᵀ` onto
   `U`, the columns of `A⁻¹ Dᵀ` being solved with `LinAlg.chart` (`proj`).
2. **Primal system.** The affine set `𝒜_U` of symmetric `m × m` matrices `G` with `Π G = G`,
   trace `T₀` and the equations `eqs`, as linear equations on the `m²` entries (`primalSys`;
   entry `(i, j)` is the coordinate `m i + j`), and an affine chart of it (`solveSys`). No chart:
   no integral `v` with `v vᵀ ∈ 𝒜` (`none`).
3. **Primal search** (`primalPoint`): the ellipsoid method in chart coordinates for
   `G ⪰ a Π`, with the oracle `primalOracle` built from `LinAlg.psdTest`. A point gives the
   answer `(D, G_*)`.
4. **Dual search** (`dualPoint`): otherwise, the ellipsoid method on the chart of the dual system
   (`dualSys`: `Y` symmetric, `Π Y = Y`, orthogonal to the directions of `𝒜_U`, trace one) for
   `Y ⪰ 0` and `⟨Y, G₀⟩ ≤ δ`, with the oracle `dualOracle`.
5. **Lattice step** (`lllBasis`): LLL reduction of the current lattice in the metric
   `I + Y / δ` (Gram matrix `metricGram`), and the prefix of the reduced basis up to the last
   squared Gram–Schmidt length at most `T₀ + 1` (`kstar`). A guard (`okBasis`) bounds the new
   basis (at most `m` vectors of length `m`, entries at most `S`), which always holds when
   `T₀ > 0`; this keeps every state of polynomial size.

The loop runs `m + 1` rounds (`step`, iterated), each strictly shrinking the basis or stopping;
then the final round gives the answer (`result`). The constants are those of the paper (§5), with
`S = (m + 1) 2^m (T₀ + 1)` and `δ = 1 / (2 ((m + 1) S)^{m + 2})`.
-/

@[expose] public section

open Background

namespace Turnpike.Restrict

open LinAlg Ellipsoid

/-! ### Lists -/

/-- The entry `(i, j)` of a list of rows, `0` if missing. -/
def ent (A : QMat) (i j : ℕ) : ℚ := (A.getD i []).getD j 0

/-- The entry `i` of a list, `0` if missing. -/
def atv (v : QVec) (i : ℕ) : ℚ := v.getD i 0

/-- The list `[f 0, …, f (n - 1)]`. -/
def vec (n : ℕ) (f : ℕ → ℚ) : QVec := (List.range n).map f

/-- The `r × c` table of `g`. -/
def tab (r c : ℕ) (g : ℕ → ℕ → ℚ) : QMat := (List.range r).map fun i ↦ vec c (g i)

/-- The sum `∑_{k < n} f k`. -/
def sumR (n : ℕ) (f : ℕ → ℚ) : ℚ := ((List.range n).map f).sum

/-- The entry `(i, j)` of a list of integer rows, `0` if missing. -/
def entZ (A : ZMat) (i j : ℕ) : ℤ := (A.getD i []).getD j 0

/-- The integer list `[f 0, …, f (n - 1)]`. -/
def vecZ (n : ℕ) (f : ℕ → ℤ) : List ℤ := (List.range n).map f

/-- The integer sum `∑_{k < n} f k`. -/
def sumZ (n : ℕ) (f : ℕ → ℤ) : ℤ := ((List.range n).map f).sum

/-- The flattening of an `m × m` table: entry `(i, j)` at position `m i + j`. -/
def flat (m : ℕ) (g : ℕ → ℕ → ℚ) : QVec := (List.range m).flatMap fun i ↦ vec m (g i)

/-- The `ℓ¹` norm of the first `n` entries. -/
def l1 (n : ℕ) (v : QVec) : ℚ := sumR n fun f ↦ |atv v f|

/-! ### Constants -/

/-- `S = (m + 1) 2^m (T₀ + 1)`, the bound on squared lengths of retained basis vectors. -/
def bigS (m T₀ : ℕ) : ℚ := ((m : ℚ) + 1) * 2 ^ m * ((T₀ : ℚ) + 1)

/-- The precision `δ = 1 / (2 ((m + 1) S)^{m + 2})`. -/
def delta (m T₀ : ℕ) : ℚ := 1 / (2 * (((m : ℚ) + 1) * bigS m T₀) ^ (m + 2))

/-- The primal margin `a = δ / 8`. -/
def aC (m T₀ : ℕ) : ℚ := delta m T₀ / 8

/-- The mixing weight `γ = δ / (8 (1 + T₀))` of the dual inner ball. -/
def gammaC (m T₀ : ℕ) : ℚ := delta m T₀ / (8 * (1 + (T₀ : ℚ)))

/-! ### The projector -/

/-- Entry `i` of the basis vector `k`, as a rational. -/
def bq (D : ZMat) (k i : ℕ) : ℚ := (entZ D k i : ℚ)

/-- The Gram matrix `A = Dᵀ D` of the basis. -/
def gram (m : ℕ) (D : ZMat) : QMat :=
  tab D.length D.length fun k l ↦ sumR m fun i ↦ bq D k i * bq D l i

/-- A solution `z` of `A z = (D_k(j))_k` (the column `j` of `A⁻¹ Dᵀ`), or `[]`. -/
def solveCol (D : ZMat) (A : QMat) (j : ℕ) : QVec :=
  (chart D.length D.length A (vec D.length fun k ↦ bq D k j)).elim [] fun ch ↦ ch.1

/-- The columns of `A⁻¹ Dᵀ`. -/
def projCols (m : ℕ) (D : ZMat) (A : QMat) : QMat := (List.range m).map (solveCol D A)

/-- `D Z` for the columns `Z` of `A⁻¹ Dᵀ`. -/
def projOf (m : ℕ) (D : ZMat) (Z : QMat) : QMat :=
  tab m m fun i j ↦ sumR D.length fun k ↦ bq D k i * ent Z j k

/-- The orthogonal projector `Π = D (Dᵀ D)⁻¹ Dᵀ` onto the span of the basis. -/
def proj (m : ℕ) (D : ZMat) : QMat := projOf m D (projCols m D (gram m D))

/-! ### The linear systems -/

/-- The equation `G_ab - G_ba = 0`. -/
def symRow (m a b : ℕ) : QVec :=
  flat m fun i j ↦ (if i = a ∧ j = b then 1 else 0) - (if i = b ∧ j = a then 1 else 0)

/-- The equation `G_ab - ∑_i Π_ai G_ib = 0`. -/
def supRow (m : ℕ) (P : QMat) (a b : ℕ) : QVec :=
  flat m fun i j ↦ (if i = a ∧ j = b then 1 else 0) - (if j = b then ent P a i else 0)

/-- The trace. -/
def trRow (m : ℕ) : QVec := flat m fun i j ↦ if i = j then 1 else 0

/-- The left side of a sparse equation. -/
def eqRow (m : ℕ) (e : MatEq) : QVec :=
  flat m fun i j ↦ (e.1.map fun q ↦ if q.1.1 = i ∧ q.1.2 = j then q.2 else 0).sum

/-- All pairs `(a, b)` with `a, b < m`. -/
def pairs (m : ℕ) : List (ℕ × ℕ) := (List.range m).flatMap fun a ↦ (List.range m).map (a, ·)

/-- Symmetry and support on the range of `P`. -/
def homSys (m : ℕ) (P : QMat) : List (QVec × ℚ) :=
  (pairs m).map (fun ab ↦ (symRow m ab.1 ab.2, 0)) ++
    (pairs m).map (fun ab ↦ (supRow m P ab.1 ab.2, 0))

/-- The affine set `𝒜_U`: symmetric, supported on the range of `P`, trace `T₀`, and `eqs`. -/
def primalSys (m T₀ : ℕ) (eqs : MatSys) (P : QMat) : List (QVec × ℚ) :=
  homSys m P ++ ((trRow m, (T₀ : ℚ)) :: eqs.map fun e ↦ (eqRow m e, e.2))

/-- The dual equalities: symmetric, supported, trace one, orthogonal to `dirs`. -/
def dualSys (m : ℕ) (P : QMat) (dirs : List QVec) : List (QVec × ℚ) :=
  homSys m P ++ ((trRow m, 1) :: dirs.map fun v ↦ (v, 0))

/-- An affine chart of the solutions of a system on the `m²` entries. -/
def solveSys (m : ℕ) (sys : List (QVec × ℚ)) : Option ChartData :=
  chart sys.length (m * m) (sys.map Prod.fst) (sys.map Prod.snd)

/-! ### The oracles and the two searches -/

/-- Entry `f` of the chart point `x₀ + ∑_l c_l dirs_l`. -/
def pt (x₀ : QVec) (dirs : List QVec) (c : QVec) (f : ℕ) : ℚ :=
  atv x₀ f + sumR dirs.length fun l ↦ atv c l * ent dirs l f

/-- The chart point as an `m × m` matrix. -/
def ptM (m : ℕ) (x₀ : QVec) (dirs : List QVec) (c : QVec) : QMat :=
  tab m m fun i j ↦ pt x₀ dirs c (m * i + j)

/-- `uᵀ V u` for the flattened matrix `V`. -/
def quadF (m : ℕ) (v u : QVec) : ℚ :=
  sumR m fun i ↦ sumR m fun j ↦ atv u i * atv v (m * i + j) * atv u j

/-- A cut `g`, or emptiness if `g = 0`. -/
def cutOr (g : QVec) : Answer := if g.all fun q ↦ decide (q = 0) then some none else some (some g)

/-- The oracle of the primal search: accept if `G(c) - a Π ⪰ 0`, otherwise cut along a
negative direction `u`. -/
def primalOracle (m : ℕ) (a : ℚ) (P : QMat) (x₀ : QVec) (dirs : List QVec) (c : QVec) : Answer :=
  (psdTest m (tab m m fun i j ↦ pt x₀ dirs c (m * i + j) - a * ent P i j)).elim none
    fun u ↦ cutOr (vec dirs.length fun l ↦ -quadF m (dirs.getD l []) u)

/-- The constant `K = 1 + ∑_l ‖dirs_l‖₁` of a chart. -/
def chartK (m : ℕ) (dirs : List QVec) : ℚ :=
  1 + sumR dirs.length fun l ↦ l1 (m * m) (dirs.getD l [])

/-- The primal search: outer radius `p T₀ + 1`, inner radius `a / (2 K)`. -/
def primalPoint (m T₀ : ℕ) (P : QMat) (ch : ChartData) : Option QVec :=
  ellipsoid ch.2.1.length (ch.2.1.length * (T₀ : ℚ) + 1) (aC m T₀ / (2 * chartK m ch.2.1))
    (primalOracle m (aC m T₀) P ch.1 ch.2.1)

/-- The oracle of the dual search: `Y(c) ⪰ 0` and `⟨Y(c), G₀⟩ ≤ δ`. -/
def dualOracle (m : ℕ) (δ : ℚ) (x₀ y₀ : QVec) (dirs : List QVec) (c : QVec) : Answer :=
  (psdTest m (ptM m y₀ dirs c)).elim
    (if sumR (m * m) (fun f ↦ pt y₀ dirs c f * atv x₀ f) ≤ δ then none
      else cutOr (vec dirs.length fun l ↦ sumR (m * m) fun f ↦ ent dirs l f * atv x₀ f))
    fun u ↦ cutOr (vec dirs.length fun l ↦ -quadF m (dirs.getD l []) u)

/-- The inner radius of the dual search. -/
def dualRho (m T₀ d : ℕ) (x₀ : QVec) (dirs : List QVec) : ℚ :=
  min (gammaC m T₀ / d) (delta m T₀ / (4 * (1 + l1 (m * m) x₀))) / chartK m dirs

/-- The dual search: outer radius `p + 1`. -/
def dualPoint (m T₀ d : ℕ) (x₀ : QVec) (dch : ChartData) : Option QVec :=
  ellipsoid dch.2.1.length (dch.2.1.length + 1) (dualRho m T₀ d x₀ dch.2.1)
    (dualOracle m (delta m T₀) x₀ dch.1 dch.2.1)

/-! ### The lattice step -/

/-- The Gram matrix `Dᵀ (I + Y / δ) D` of the basis in the metric `I + Y / δ`. -/
def metricGram (m : ℕ) (δ : ℚ) (D : ZMat) (Y : QMat) : QMat :=
  tab D.length D.length fun k l ↦ sumR m (fun i ↦ bq D k i * bq D l i) +
    sumR m (fun i ↦ sumR m fun j ↦ bq D k i * ent Y i j * bq D l j) / δ

/-- Index `j` is retained: some `j' ≥ j` has `g_{j'} ≤ R`. -/
def keep (d : ℕ) (g : QVec) (R : ℚ) (j : ℕ) : Bool :=
  (List.range d).any fun j' ↦ decide (j ≤ j') && decide (atv g j' ≤ R)

/-- The length of the retained prefix. -/
def kstar (d : ℕ) (g : QVec) (R : ℚ) : ℕ := ((List.range d).filter (keep d g R)).length

/-- Column `j` of `D T`. -/
def newVec (m : ℕ) (D T : ZMat) (j : ℕ) : List ℤ :=
  vecZ m fun i ↦ sumZ D.length fun k ↦ entZ T k j * entZ D k i

/-- The retained prefix of the reduced basis, from the output `r = (T, g)` of LLL. -/
def lllBasisOf (m T₀ : ℕ) (D : ZMat) (r : ZMat × QVec) : ZMat :=
  (List.range (kstar D.length r.2 ((T₀ : ℚ) + 1))).map (newVec m D r.1)

/-- LLL in the metric `I + Y / δ`, and the retained prefix. -/
def lllBasis (m T₀ : ℕ) (D : ZMat) (Y : QMat) : ZMat :=
  lllBasisOf m T₀ D (LLL.lll D.length (metricGram m (delta m T₀) D Y))

/-- The guard: at most `m` vectors of length `m`, with entries at most `S`. -/
def okBasis (m T₀ : ℕ) (D : ZMat) : Bool :=
  decide (D.length ≤ m) &&
    D.all fun w ↦ decide (w.length = m) && w.all fun e ↦ decide (|(e : ℚ)| ≤ bigS m T₀)

/-- The guarded new basis. -/
def guardB (m T₀ : ℕ) (D : ZMat) : Option ZMat := if okBasis m T₀ D then some D else none

/-! ### Rounds and the loop -/

/-- The dual search and the lattice step, after a failed primal search. -/
def dualNext (m T₀ : ℕ) (D : ZMat) (P : QMat) (ch : ChartData) : Option ZMat :=
  (solveSys m (dualSys m P ch.2.1)).elim none fun dch ↦
    (dualPoint m T₀ D.length ch.1 dch).elim none fun c ↦
      guardB m T₀ (lllBasis m T₀ D (ptM m dch.1 dch.2.1 c))

/-- The next basis, or `none` if the round stops. -/
def nextWith (m T₀ : ℕ) (eqs : MatSys) (D : ZMat) (P : QMat) : Option ZMat :=
  (solveSys m (primalSys m T₀ eqs P)).elim none fun ch ↦
    (primalPoint m T₀ P ch).elim (dualNext m T₀ D P ch) fun _ ↦ none

/-- The next basis, or `none` if the round stops. -/
def next (m T₀ : ℕ) (eqs : MatSys) (D : ZMat) : Option ZMat := nextWith m T₀ eqs D (proj m D)

/-- The answer of a stopping round. -/
def resultWith (m T₀ : ℕ) (eqs : MatSys) (D : ZMat) (P : QMat) : Option (ZMat × QMat) :=
  (solveSys m (primalSys m T₀ eqs P)).elim none fun ch ↦
    (primalPoint m T₀ P ch).map fun c ↦ (D, ptM m ch.1 ch.2.1 c)

/-- The answer of a stopping round. -/
def result (m T₀ : ℕ) (eqs : MatSys) (D : ZMat) : Option (ZMat × QMat) :=
  resultWith m T₀ eqs D (proj m D)

/-- The standard basis of `ℤ^m`. -/
def idBasis (m : ℕ) : ZMat := (List.range m).map fun k ↦ vecZ m fun i ↦ if i = k then 1 else 0

/-- One round of the loop: move to the next basis, or stay. -/
def step (m T₀ : ℕ) (eqs : MatSys) (D : ZMat) : ZMat := (next m T₀ eqs D).getD D

namespace Impl

/-- **The restriction algorithm** of Proposition 5.1: `m + 1` rounds from the standard basis,
then the answer of the final round. -/
def restrict (m T₀ : ℕ) (eqs : MatSys) : Option (ZMat × QMat) :=
  result m T₀ eqs ((step m T₀ eqs)^[m + 1] (idBasis m))

end Impl

end Turnpike.Restrict
