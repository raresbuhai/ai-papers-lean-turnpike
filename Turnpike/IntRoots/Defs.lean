module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat

/-!
# Integer roots of a rational polynomial: the algorithm

Let `f` be the polynomial with coefficient list `fs` (constant term first) and `D` the product of
the denominators of the coefficients, so that `F = D f` has integer coefficients. The algorithm
lists the following numbers, for every multiplicity `e < |fs|` and every pair `m, a` below the
search bound `B` (`searchBound`), and keeps those that are roots in `[0, Λ)`:

* with `p = m + 2`, start from the residue `a mod p` and the modulus `M = p`;
* `size Λ` times, replace `(M, a)` by `(M p, a + t M)`, where `t ≤ p - 1` is the greatest digit
  with `M^e p ∣ F(a + t M)` (`digit`), so that the modulus stays a power of `p` and `a < M`.

If `r < Λ` is a root of multiplicity `e` and `p` is a prime not dividing the first nonzero Taylor
coefficient of `F` at `r`, the digit `t` is unique and equals the next base-`p` digit of `r`
(`Turnpike/IntRoots/Digits.lean`), so the iteration recovers `r` from `r mod p`. Such a prime
exists below `B`, which is computed from the bit sizes of the input
(`Turnpike/IntRoots/Primes.lean`).

Everything is written with operations that have polynomial-time certificates: rational arithmetic,
sums over ranges, bounded searches (`Nat.findGreatest`) and iteration with a unary count.
-/

@[expose] public section

namespace Turnpike.IntRoots.Impl

/-- The value at `x` of the polynomial with coefficients `fs`, constant term first (Horner); the
same definition as in the interface. -/
def hornerEval (fs : List ℚ) (x : ℚ) : ℚ := fs.foldr (fun c acc ↦ c + x * acc) 0

/-- The product of the denominators of the coefficients. -/
def denProd (fs : List ℚ) : ℚ := (fs.map fun q ↦ (q.den : ℚ)).prod

/-- The value at `x` of the polynomial with coefficients `fs`, as a sum of monomials. -/
def evalAt (fs : List ℚ) (x : ℚ) : ℚ := ∑ i ∈ Finset.range fs.length, fs.getD i 0 * x ^ i

/-- Whether `Q` divides the value at `x` of the integer polynomial `denProd fs * f`. -/
def divTest (fs : List ℚ) (x Q : ℚ) : Bool := decide ((denProd fs * evalAt fs x / Q).den = 1)

/-- The greatest digit `t ≤ p - 1` with `M^e p ∣ F(a + t M)` (or `0` if there is none). -/
def digit (fs : List ℚ) (e p M a : ℕ) : ℕ :=
  Nat.findGreatest (fun t ↦ divTest fs ((a : ℚ) + (t : ℚ) * M) ((M : ℚ) ^ e * p) = true) (p - 1)

/-- One lifting step on the state `(M, a)`: one more base-`p` digit. -/
def step (fs : List ℚ) (e p : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  (s.1 * p, s.2 + digit fs e p s.1 s.2 * s.1)

/-- The lift of the residue `a mod p`, `p = m + 2`, through `size Λ` digits. -/
def lift (fs : List ℚ) (Λ e m a : ℕ) : ℕ :=
  ((step fs e (m + 2))^[Nat.size Λ] (m + 2, a % (m + 2))).2

/-- The sum of the absolute values of the coefficients of `denProd fs * f`. -/
def coeffBound (fs : List ℚ) : ℕ :=
  (denProd fs * ∑ i ∈ Finset.range fs.length, |fs.getD i 0|).num.natAbs

/-- A bound on the bit size of the Taylor coefficients at a root in `[0, Λ)`. -/
def bitBound (fs : List ℚ) (Λ : ℕ) : ℕ :=
  Nat.size (coeffBound fs) + (Nat.size Λ + 1) * fs.length

/-- The search bound for the prime and the starting residue. -/
def searchBound (fs : List ℚ) (Λ : ℕ) : ℕ := 4 * (bitBound fs Λ + 1) ^ 2 + 1

/-- Whether `r` is a root in `[0, Λ)`. -/
def isRootBelow (fs : List ℚ) (Λ r : ℕ) : Bool := decide (r < Λ) && decide (evalAt fs r = 0)

/-- All lifts, for every multiplicity, prime candidate and starting residue. -/
def candidates (fs : List ℚ) (Λ : ℕ) : List ℕ :=
  (List.range fs.length).flatMap fun e ↦
    (List.range (searchBound fs Λ)).flatMap fun m ↦
      (List.range (searchBound fs Λ)).map fun a ↦ lift fs Λ e m a

/-- The roots in `[0, Λ)` among the candidates. -/
def intRoots (fs : List ℚ) (Λ : ℕ) : List ℕ := (candidates fs Λ).filter (isRootBelow fs Λ)

end Turnpike.IntRoots.Impl
