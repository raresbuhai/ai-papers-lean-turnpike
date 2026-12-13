# The exact turnpike problem in polynomial time

[![CI](https://github.com/raresbuhai/ai-papers-lean-turnpike/actions/workflows/ci.yml/badge.svg)](https://github.com/raresbuhai/ai-papers-lean-turnpike/actions/workflows/ci.yml)

A result in theoretical computer science, with a paper and a Lean 4 formalization, written by AI
models, prompted by [Rares-Darius Buhai](https://raresbuhai.com/). GPT-6.2 Astra (OpenAI) found the
result and proved it in a preliminary manuscript that is not included here. Claude Opus 5.5
(Anthropic) formalized the manuscript in Lean, filling gaps and in places changing the arguments or
strengthening the statements, and then wrote the paper from the formalization. The result is
available to anyone who wants to use it, under a permissive license.

## The result

The turnpike problem, also called the partial digest problem, asks for the positions of points on a
line given the multiset of their pairwise distances. It is in P: given the distances in binary, a
deterministic algorithm lists every solution up to translation in time polynomial in the input
length. Earlier exact algorithms take exponential time in the worst case, or time polynomial in the
largest distance but not in its bit length.

* The paper: [paper/main.pdf](paper/main.pdf) (LaTeX source in
  [paper/](paper/)).
* What is proved, how it differs from the paper, and a map of the proof:
  [Turnpike/README.md](Turnpike/README.md).

The main theorems are stated in [Turnpike/Challenge.lean](Turnpike/Challenge.lean) and proved in
[Turnpike/Solution.lean](Turnpike/Solution.lean), and `lake comparator` checks that the proof
proves exactly those statements (see [Checking the result](#checking-the-result)). The statements
to rely on are those in `Challenge.lean`. It imports only Mathlib and CSLib, and it restates every
other definition the statements use. The formal proofs may not be identical to the paper's;
[Turnpike/README.md](Turnpike/README.md) states the differences.

Algorithms and their running times are formalized on top of
[cslib-frontier](https://github.com/cslib-community/cslib-frontier), the complexity-theory library
of the [CSLib](https://www.cslib.io/) community. It defines machine models and classes such as P,
and its `polytime` tactic proves ordinary Lean functions polynomial-time on multi-tape Turing
machines. Mathlib is pinned at the commit that cslib-frontier uses.

## Layout

```
paper/                      the paper: LaTeX source and the compiled PDF
Turnpike/
  README.md                 what is proved, how it differs from the paper, a map of the files
  Challenge.lean            the main results, stated without proof, with every definition they use
  Model.lean                the definitions the statements use, for the proof
  Solution.lean             the same statements, proved
  ...                       the development
Background/                 rational arithmetic, linear algebra, the ellipsoid method, encodings
comparator.json             which theorems lake comparator compares
formalization.yaml          metadata on the formalization (formalization.yaml v0.4)
```

`Background/` holds the parts of the proof that are not specific to the turnpike problem.

Files use Lean's module system: each starts with `module`, imports with `public import`, and puts
declarations in a `public section`.

## Building

Install Lean with [elan](https://github.com/leanprover/elan); it reads the version from
`lean-toolchain`. Then:

```sh
git clone https://github.com/raresbuhai/ai-papers-lean-turnpike.git
cd ai-papers-lean-turnpike
scripts/get-cache.sh  # download prebuilt Mathlib and cslib-frontier
lake build
```

## Checking the result

To check what is proved, read [Turnpike/Challenge.lean](Turnpike/Challenge.lean). Then run
`lake comparator` (see `lake help comparator`), which checks that `Turnpike/Solution.lean` proves
exactly those statements, is accepted by the kernel, and uses only the axioms listed in
`comparator.json`:

```sh
lake comparator --inadvisably-no-sandbox --config comparator.json
```

`--inadvisably-no-sandbox` skips the `bubblewrap` sandbox that `lake comparator` otherwise puts the
build in. The sandbox only exists on Linux and protects against malicious code in the project being
checked. CI runs the same command on each push.

## Registration and publication

* **Palomar.** Commit
  [`1a03f0e`](https://github.com/raresbuhai/ai-papers-lean-turnpike/tree/1a03f0e8c95746a3fcf8a9befcc67a5ae8bc77ba)
  (tag `palomar-v1`) is registered in the [Palomar registry](https://palomar-registry.org/) as
  [PALOMAR-2026-12-03-000064, version 1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000064&version=1).
  Palomar checked it with `lake comparator` and the independent kernels NanoDa and con-ron. The
  commits after it change no Lean code, only documentation: the README, the paper's title
  footnote, and the paper's location (moved from `Turnpike/paper/` to `paper/`, with the links and
  comments that point to it).
* **Hexagon.** The paper is on Hexagon as
  [hexagon:2612.00321](https://hexagonmath.org/2612.00321).

## License

The Lean files are under Apache-2.0, see [LICENSE](LICENSE). The paper (`paper/`) is
under Apache-2.0 as well, and also under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), at your choice.
