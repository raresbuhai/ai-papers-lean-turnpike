module

public import Background.Arith.Data
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Rat.Floor

/-!
# The central-cut ellipsoid method on a dyadic grid

`Background.Ellipsoid.Impl.ellipsoid d R ρ O` runs a fixed number `steps d R ρ` of rounds of the
central-cut ellipsoid method. The stored state is kept on the grid `2^{-p} ℤ`, `p = gridExp d ρ`:
it consists of the integers `z` and `M` with center `c = 2^{-p} z` and matrix `A = 2^{-p} M`,
and a status (`none`: running; `some true`: the current center was accepted; `some false`:
stopped without a point). Only the status ever changes after the run stops.

A round queries the oracle at `c`. On a cut `g` it computes `w = A g`, `γ = gᵀ w` (stopping if
`γ ≤ 0`, which cannot happen for a valid oracle), an approximation `r` of `√γ` from below with
relative error `2^{-k}` (an integer square root, `sqrtApprox`), and then
* the new center: `c - w / ((d + 2) r)`, rounded down to the grid;
* the new matrix: `(1 + ε)³ κ (A - β w wᵀ / γ)` rounded down entrywise to the grid, plus
  `2 d 2^{-p} I`,
where `κ = (d + 1)² / (d (d + 2))`, `β = 2 / (d + 2)` are the constants of the classical method in
dimension `d + 1` (they keep the containment of the half ellipsoid and are rational for every
`d ≥ 1`), and `ε = 1 / (16 (d + 1) (d + 2))`. The radii enter through `a = size |num R|` (so
`R ≤ 2^a`) and `b = size (den ρ)` (so `ρ > 2^{-b}` when `ρ > 0`): the initial matrix is
`4^a I`, the grid exponent is `p = 2 b + 3 d + 10` and the number of rounds is
`2 (d + 2) (2 d (a + b) + 1)`.
-/

@[expose] public section

namespace Background.Ellipsoid.Impl

/-- The state: grid center, grid matrix and status. -/
abbrev State : Type := List ℤ × List (List ℤ) × Option Bool

/-- An entry of a matrix stored as a list of rows (`0` if missing). -/
def entry (M : List (List ℤ)) (i j : ℕ) : ℤ := (M.getD i []).getD j 0

/-! ### Parameters -/

/-- `R ≤ 2 ^ radExp R`. -/
def radExp (R : ℚ) : ℕ := R.num.natAbs.size

/-- `ρ > 2 ^ (-invExp ρ)` for `ρ > 0`. -/
def invExp (ρ : ℚ) : ℕ := ρ.den.size

/-- The grid is `2 ^ (-gridExp d ρ) ℤ`. -/
def gridExp (d : ℕ) (ρ : ℚ) : ℕ := 2 * invExp ρ + 3 * d + 10

/-- The relative precision `2 ^ (-sqrtExp d)` of the square roots. -/
def sqrtExp (d : ℕ) : ℕ := 2 * d + 7

/-- The number of rounds. -/
def steps (d : ℕ) (R ρ : ℚ) : ℕ := 2 * (d + 2) * (2 * d * (radExp R + invExp ρ) + 1)

/-- The inflation margin `ε`. -/
def eps (d : ℕ) : ℚ := 1 / (16 * ((d : ℚ) + 1) * ((d : ℚ) + 2))

/-- The inflation factor `(1 + ε)³` of the matrix. -/
def infl (d : ℕ) : ℚ := (1 + eps d) ^ 3

/-- `κ = (d + 1)² / (d (d + 2))`. -/
def cutK (d : ℕ) : ℚ := ((d : ℚ) + 1) ^ 2 / ((d : ℚ) * ((d : ℚ) + 2))

/-- `β = 2 / (d + 2)`. -/
def cutB (d : ℕ) : ℚ := 2 / ((d : ℚ) + 2)

/-- The step `1 / (d + 2)` of the center. -/
def shift (d : ℕ) : ℚ := 1 / ((d : ℚ) + 2)

/-! ### One round -/

/-- The center `2^{-p} z`, as a rational vector of length `d`. -/
def center (d p : ℕ) (z : List ℤ) : List ℚ :=
  (List.range d).map fun i ↦ (z.getD i 0 : ℚ) / 2 ^ p

/-- `w = A g` for `A = 2^{-p} M`. -/
def mulVecG (d p : ℕ) (M : List (List ℤ)) (g : List ℚ) : List ℚ :=
  (List.range d).map fun i ↦
    ((List.range d).map fun j ↦ (entry M i j : ℚ) / 2 ^ p * g.getD j 0).sum

/-- The dot product of the first `d` entries. -/
def dotQ (d : ℕ) (u v : List ℚ) : ℚ := ((List.range d).map fun i ↦ u.getD i 0 * v.getD i 0).sum

/-- An approximation of `√γ` from below with relative error `2^{-k}`, for `γ > 0`:
`⌊√(n m 4^k)⌋ / (m 2^k)` for `γ = n / m`. -/
def sqrtApprox (k : ℕ) (γ : ℚ) : ℚ :=
  (Nat.sqrt (γ.num.toNat * γ.den * 4 ^ k) : ℚ) / ((γ.den : ℚ) * 2 ^ k)

/-- Rounding down to the grid `2^{-p} ℤ`, in grid units. -/
def toGrid (p : ℕ) (x : ℚ) : ℤ := ⌊x * 2 ^ p⌋

/-- A coordinate of the moved center `c - w / ((d + 2) r)`. -/
def movedCoord (d p : ℕ) (z : List ℤ) (w : List ℚ) (r : ℚ) (i : ℕ) : ℚ :=
  (z.getD i 0 : ℚ) / 2 ^ p - shift d * w.getD i 0 / r

/-- An entry of the inflated cut matrix `(1 + ε)³ κ (A - β w wᵀ / γ)`. -/
def cutEntry (d p : ℕ) (M : List (List ℤ)) (w : List ℚ) (γ : ℚ) (i j : ℕ) : ℚ :=
  infl d * cutK d * ((entry M i j : ℚ) / 2 ^ p - cutB d * (w.getD i 0 * w.getD j 0) / γ)

/-- The grid entries of `2 d 2^{-p} I`. -/
def diagGrid (d i j : ℕ) : ℤ := if i = j then 2 * (d : ℤ) else 0

/-- The new grid center: `c - w / ((d + 2) r)`, rounded down to the grid. -/
def newCenter (d p : ℕ) (z : List ℤ) (w : List ℚ) (r : ℚ) : List ℤ :=
  (List.range d).map fun i ↦ toGrid p (movedCoord d p z w r i)

/-- The new grid matrix: `(1 + ε)³ κ (A - β w wᵀ / γ)`, rounded down to the grid, plus
`2 d 2^{-p} I`. -/
def newMat (d p : ℕ) (M : List (List ℤ)) (w : List ℚ) (γ : ℚ) : List (List ℤ) :=
  (List.range d).map fun i ↦ (List.range d).map fun j ↦
    toGrid p (cutEntry d p M w γ i j) + diagGrid d i j

/-- The update along a cut `g`. -/
def update (d p k : ℕ) (z : List ℤ) (M : List (List ℤ)) (g : List ℚ) : State :=
  if dotQ d g (mulVecG d p M g) ≤ 0 then (z, M, some false)
  else (newCenter d p z (mulVecG d p M g) (sqrtApprox k (dotQ d g (mulVecG d p M g))),
    newMat d p M (mulVecG d p M g) (dotQ d g (mulVecG d p M g)), none)

/-- One round: query the oracle at the current center, unless the run has stopped. -/
def step (d p k : ℕ) (O : QVec → Option (Option QVec)) (s : State) : State :=
  s.2.2.elim
    ((O (center d p s.1)).elim (s.1, s.2.1, some true)
      fun o ↦ o.elim (s.1, s.2.1, some false) (update d p k s.1 s.2.1))
    fun _ ↦ s

/-- The initial state: center `0`, matrix `4^a I` (grid entries `2^(2a + p)`), running. -/
def init (d : ℕ) (R ρ : ℚ) : State :=
  ((List.range d).map fun _ ↦ 0,
    (List.range d).map fun i ↦ (List.range d).map fun j ↦
      if i = j then 2 ^ (2 * radExp R + gridExp d ρ) else 0,
    none)

/-- The answer read off the final state. -/
def finish (d p : ℕ) (s : State) : Option QVec :=
  if s.2.2 = some true then some (center d p s.1) else none

/-- The central-cut ellipsoid method in dimension `d`, from the ball of radius `R` about the
origin, down to inner radius `ρ`, with oracle `O`. -/
def ellipsoid (d : ℕ) (R ρ : ℚ) (O : QVec → Option (Option QVec)) : Option QVec :=
  finish d (gridExp d ρ)
    ((step d (gridExp d ρ) (sqrtExp d) O)^[steps d R ρ] (init d R ρ))

end Background.Ellipsoid.Impl
