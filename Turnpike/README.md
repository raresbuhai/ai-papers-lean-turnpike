# The exact turnpike problem in polynomial time

Given the multiset of the `n (n - 1) / 2` pairwise distances of `n` unknown points on a line, the
turnpike problem asks for the points. The distances are given in binary, and the points may
coincide (a coincidence contributes a distance `0`). This result is a deterministic algorithm that
lists **every** solution, up to translation, in time polynomial in the bit length of the input. As
a consequence, deciding whether a solution exists is in `P`. The classical problem for sets of
points is the special case of inputs without `0`.

The problem goes back to X-ray crystallography, where Patterson called structures with the same
differences *homometric* (Nature 1939). The name *turnpike problem* is due to Skiena, Smith and
Lemke (SoCG 1990), and in computational biology it is the *partial digest problem*. Sets that are
not translates or mirror images of each other can have the same distances, and Rosenblatt and
Seymour (SIAM J. Algebraic Discrete Methods 1982) characterized such sets by factorizations of
polynomials. Two exact algorithms are known:
* the backtracking algorithm of Skiena, Smith and Lemke, which takes exponential time in the worst
  case (Zhang, J. Comput. Biol. 1994);
* factoring a polynomial whose exponents are the distances (Rosenblatt and Seymour), which Lemke
  and Werman (1988) showed runs in time polynomial in the largest distance rather than in its bit
  length.

Whether the problem can be solved in polynomial time has been open. Lemke and Werman did not know
whether it can be solved in polynomial time for general positions, Zhang noted that no polynomial
algorithm was known, Lemke, Skiena and Smith asked for a strongly polynomial algorithm (DIMACS
Technical Report 2002-37), and Cieliebak and Eidenbenz (LATIN 2004), Jaganathan and Hassibi
(ICASSP 2013) and, most recently, Elder, Marçais and Kingsford (arXiv:2603.18283, 2026) describe
the problem as open, or as neither known to be NP-hard nor known to be in `P`; the introduction
of the paper gives the exact references. A polynomial-time algorithm for
the related chords' problem (Daurat, Gérard and Nivat, Theoret. Comput. Sci. 2002) is sometimes
cited as one for the partial digest problem. Its authors later pointed out that it relies on an
encoding of the data that differs from the usual one (Theoret. Comput. Sci. 2005).

Both results are stated in [Challenge.lean](Challenge.lean) and proved in
[Solution.lean](Solution.lean) with only the standard axioms. `lake comparator` checks them (see
[Checking the result](../README.md#checking-the-result)). The Challenge is self-contained: it
imports only Mathlib and CSLib, and restates the definitions the statements use. The proof takes
them from [Model.lean](Model.lean), [Background/Encoding.lean](../Background/Encoding.lean) and
cslib-frontier, and `lake comparator` checks that the restated definitions are identical to
these.
The paper [paper/main.pdf](../paper/main.pdf) (LaTeX source in [paper/](../paper/)) was written after
the formalization, in the style of a submission. It cites known results (the ellipsoid method,
lattice basis reduction, standard facts on number fields, finding integer roots) and proves the
new parts; the formalization proves everything,
including the cited results. An appendix of the paper names the Lean declaration that proves each
of its main statements.

## The statements

| Result | Lean name | Content |
| --- | --- | --- |
| Enumeration | `enumeration` | `∃ A : List ℕ → List (List ℕ), ComputableInPolyTime A encInstance encOutput ∧ ∀ D, Enumerates D (A D)` |
| Decision | `realizable_mem_P` | `Realizable ∈ Cslib.Complexity.P encInstance` |

* **Instances** are arbitrary lists `D` of natural numbers, with repetitions listed and in any
  order, each in binary (`encInstance`). There is no hypothesis on the length or the entries: a
  list that is not the distance multiset of any multiset of points, for example one whose length
  is not of the form `n (n - 1) / 2`, has no realization, and the algorithm must output `[]` on it
  within the same time bound.
* **Realizations** are nonempty finite multisets `X` of reals whose multiset of distances
  `|x - y|`, over the unordered pairs of distinct occurrences, is `D` (`IsRealization`). A `0` in
  `D` records two coincident points. Points are not required to be integers. A realization is
  **normalized** if `0 ∈ X` and all its points are nonnegative.
* **`Enumerates D out`**: every entry of `out` is a nondecreasing list of natural numbers, no entry
  is repeated, and a multiset of reals is a normalized realization of `D` exactly when it is the
  multiset of entries of some list in `out`. So both a realization and its mirror image are listed
  when they differ, as are realizations that are not related by translation or reflection. Since
  the output is written within the time bound, the number of normalized realizations is polynomial
  in the input length; this is part of what is proved.
* **Sets** are the realizations of the lists without `0`, so the statements contain the classical
  problem for sets of points.
* **Polynomial time** is cslib-frontier's `Turing.MultiTapeTM.ComputableInPolyTime`: one
  deterministic multitape Turing machine with time and space polynomial in the length of the
  encoded input. `Cslib.Complexity.P` is cslib-frontier's class `P`.

The module doc of [Challenge.lean](Challenge.lean) explains each choice.

## How the proof is implemented

The algorithm ([Final/Algorithm.lean](Final/Algorithm.lean)) works with the polynomial
`h(x) = x^L (n + ∑_{d ∈ D} (x^d + x^{-d}))`, the candidate sites `C` (`0`, `L` and the `d` with
`d, L - d ∈ D`) ([Defs.lean](Defs.lean)), and the realizing polynomials
`P = ∑_u m_u x^u`, where `m_u` is the multiplicity of the point `u` in a normalized realization:
they have nonnegative integer coefficients and satisfy `P P^# = h` ([DefsM.lean](DefsM.lean)). If
all distances are `0`, the only candidate is `n` copies of `0`. Otherwise, on input `D` it does
four things:

1. It writes a semidefinite system `𝒜` of symmetric `|C|² × |C|²` matrices as explicit sparse
   equations, and restricts it with the ellipsoid method and lattice basis reduction to a subspace
   `U` that keeps every integral `v` with `v vᵀ ∈ 𝒜`. With `U` comes a rational point of `𝒜` that is
   positive definite on `U`. If the restriction fails, there is no realization.
2. It computes a basis of the span `W` of the polynomials `b_G`, `G ∈ 𝒜_U`.
3. It decodes the realizing polynomials `P` with `b_P ∈ W`: in coordinates on `W`, the polynomial
   identities that `P` satisfies, together with relations at a few roots of `h`, reduce every
   monomial of high degree in the coordinates; multiplication by a linear form is then a matrix
   whose eigenvalues include the value of the form at every genuine point, and the integer roots of
   its characteristic polynomial give the candidates. It gives up unless `dim W ≤ 8(⌊log₂ n⌋ + 1)`.
4. It keeps the candidates whose distance multiset is exactly `D`, without repetitions.

The final exact check gives soundness and the absence of repetitions, with no mathematics.
Polynomial time holds on every input and does not use the algebra of steps 1–3. Completeness is
where the algebra enters: a realization `P` gives a vector `v_P` with `v_P v_Pᵀ ∈ 𝒜`, so `b_P ∈ W`.
Every element of `W` is a combination of `b_G` with `G ∈ 𝒜` positive semidefinite, so the
differential `b / (x h) dx` has simple poles and real residues. The residues generate a totally
real field `K`, and they separate `W` already at one root of each nonreciprocal irreducible factor
of `h` over `K`. The roots used and their inverses lie on distinct nonreciprocal factors of the same
multiplicity, so twice their total multiplicity is at most the number `r` of nonreciprocal factors,
counted with multiplicity. An elementary argument gives `(5/4)^r ≤ ‖h‖ ≤ n⁴`, where `‖h‖` is the sum
of the squares of the coefficients, so `r ≤ 16 log₂ n`. This gives the cap of step 3 and the roots
its relations use.

The proof has one folder per part. Each part's statements are in its `API.lean`, and the rest of
the proof uses only those. The ellipsoid method, rational arithmetic and linear algebra, which are not
specific to the turnpike problem, are in `Background/`:

* [SetupM/](SetupM/): normalized realizations as realizing polynomials, the vector `v_P` with
  `v_P v_Pᵀ ∈ 𝒜` (Lemma 4.1), the system as sparse equations, and the final exact check.
  [Setup/](Setup/) has the instance data that does not depend on multiplicities (the sparse list
  of `h`, `b_G` of a flat matrix) and the case of coefficients in `{0, 1}`, which `SetupM` builds on.
* [LiftM/](LiftM/): for a real positive semidefinite `G ∈ 𝒜`, `b_G / (x h) dx` has simple poles and
  real residues (Lemma 4.2). The proof factors `G = BᵀB` and compares coefficients at each root of
  `h`.
* [Restrict/](Restrict/): the restriction of step 1 (Proposition 5.1). It uses separation in the
  space of matrices supported on `U`, the primal and dual ellipsoid searches, retention of integral
  vectors in a prefix of an LLL-reduced basis, and properness of the retained span.
* [Background/Ellipsoid/](../Background/Ellipsoid/): the central-cut ellipsoid method with
  rounding to a dyadic grid, for an arbitrary separation oracle.
* [LLL/](LLL/): LLL reduction in a rational inner product. Gram–Schmidt data is recomputed from
  integer minors, and a step budget makes it polynomial time on every input.
* [SpanM/](SpanM/): the basis of `W`, and the inclusion of `W` in the span of `b_G` over rational
  positive semidefinite `G ∈ 𝒜` (Proposition 6.1).
* [FactorBound/](FactorBound/): the bound `(5/4)^r ≤ ‖f‖` on the number `r` of nonreciprocal
  irreducible factors of an integer polynomial `f`, positive on `[0, ∞)`, over a totally real field
  (Theorem 6.3). Reversing nonreciprocal factors keeps `‖f‖`; the parallelogram law over the `2^r`
  choices, the integrality of their coefficients (Kronecker's theorem, from Gauss's lemma for
  content ideals) and the norm of a totally positive algebraic integer give the bound.
* [Roots/](Roots/): the good roots (Proposition 6.4): `dim W ≤ 8(⌊log₂ n⌋ + 1)`, and as many roots
  of `h`, of total multiplicity at most this bound, at which the residues are independent on `W`.
  The proof uses the totally real field generated by the residues and the action of its
  embeddings, pairs each root with its inverse, and bounds the number of nonreciprocal factors with
  Theorem 6.3.
* [Decode/](Decode/): the decoder of step 3 (§7). The relations at each good root (Lemma 7.2)
  come from a Taylor expansion of the two identities of `P`, and the reductions of all monomials of
  top degree (Lemma 7.3) from the independence of the residues at the good roots; each reduction is
  found by one exact linear solve. Then the multiplication matrix, its characteristic polynomial
  by interpolation, its integer roots, the digits of `b_P`, and `P` itself, which `b_P` determines.
* [IntRoots/](IntRoots/): the integer roots of a rational polynomial below a bound, in polynomial
  time, by lifting the digits of a root modulo a small modulus.
* [Background/Arith/](../Background/Arith/), [Background/LinAlg/](../Background/LinAlg/):
  polynomial-time rational arithmetic in lowest terms, and exact linear algebra: determinants
  (Bird's division-free algorithm), inverses, greedy bases, affine charts of solution sets, and a
  positive-semidefiniteness test that returns a negative direction. Rationals are kept in lowest
  terms, so sizes follow from values (ratios of minors).
* [Final/](Final/): the algorithm, its correctness, its running time, and the decision problem.

## Differences from the paper

* **Statements**: none. The theorem and the corollary of the paper are those of `Challenge.lean`,
  and the mathematics of its §§3–7 is that of the formalization, with the same constants. Two
  formal statements carry an extra hypothesis: good roots (Proposition 6.4) are stated for `L > 0`,
  which the proof does not use, and the decoder (Proposition 7.5) for a linearly independent basis,
  which good roots imply.
* **Proofs**: the paper cites what the formalization proves:
  * the ellipsoid method with rounding (from Grötschel, Lovász and Schrijver), which the
    formalization replaces by its own rounded variant;
  * lattice basis reduction in a rational inner product (from Lenstra, Lenstra and Lovász);
  * exact rational linear algebra, characteristic polynomials and the semidefiniteness test;
  * finding the integer roots of a rational polynomial (Lemma A.5), which the paper takes from
    polynomial factorization and the formalization does by lifting digits;
  * standard facts on number fields, Gauss's lemma, the separation theorem and determinant
    bounds, which the formalization takes from Mathlib or proves.
* **Presentation**: some arguments are organized differently. The inversion of residues
  (Lemma 3.3) uses Laurent expansions in the paper and a reflection of polynomials in the Lean.
  Real residues (Lemma 4.2) are proved with explicit coefficient sums at the shifted point instead
  of bivariate polynomials. The separation (Lemma 5.3) is done in the space of all matrices in the
  Lean. The local relations (Lemma 7.2) are proved in an abstract commutative `ℂ`-algebra, with a
  polynomial inverse modulo `s^{e+1}` instead of a Laurent series. Appendix B of the paper lists
  these differences and the Lean declaration of each statement.
