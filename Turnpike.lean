module

public import Turnpike.Model
public import Turnpike.Solution

/-!
# The exact turnpike problem in polynomial time

Formalization of a deterministic polynomial-time algorithm that reconstructs, from a list of
pairwise distances given in binary, every multiset of points on a line (points may coincide) that
has exactly these distances.

* `Turnpike/Challenge.lean`: the main results, stated without proof: `enumeration` (all
  normalized realizations are listed in polynomial time) and `realizable_mem_P` (the decision
  problem is in `P`). It imports only Mathlib and CSLib and restates every other definition it
  uses, so this file, Mathlib and CSLib are all a reader needs to check.
* `Turnpike/Model.lean`: the definitions the statements use, for the proof. The Challenge's
  copies of them, and of `Background/Encoding.lean` and cslib-frontier's polynomial time and `P`,
  are identical to the originals, which `lake comparator` checks.
* `Turnpike/Solution.lean`: the statements, proved with the standard axioms only.
* `comparator.json` (at the repository root): tells `lake comparator` which theorems to compare.

The development (numbers refer to the paper, `Turnpike/paper/main.pdf`):

* `Defs.lean`, `DefsM.lean`: the objects of the proof (the polynomial `h`, the candidate sites `C`,
  realizing polynomials with multiplicities, residues, the semidefinite system `𝒜`, the bound
  `sBound` on the dimension, good roots).
* `Final/`: the algorithm (`Final/Algorithm.lean`), its correctness, its running time, and the
  decision problem. Each step of the algorithm, and each mathematical fact the correctness proof
  needs, is stated in the `API.lean` file of one folder and proved in that folder:
  * `SetupM/` (with `Setup/`): realizations as polynomials, Lemma 4.1, the instance data as
    computations, and the final exact check;
  * `LiftM/`: real residues, Lemma 4.2;
  * `Restrict/`: Proposition 5.1, using `Background/Ellipsoid/` (Lemma A.1) and `LLL/`
    (Lemma A.2);
  * `SpanM/`: the span `W`, Proposition 6.1;
  * `FactorBound/` (Theorem 6.3) and `Roots/` (Proposition 6.4): the bound on `dim W` and the good
    roots;
  * `Decode/` (§7), using `IntRoots/` (Lemma A.5): the decoder;
  * `Background/Arith/` and `Background/LinAlg/`: exact rational
    arithmetic and linear algebra in polynomial time.
-/
