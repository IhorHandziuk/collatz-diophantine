# collatz-diophantine

[![Lean verification](https://github.com/IhorHandziuk/collatz-diophantine/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/IhorHandziuk/collatz-diophantine/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24944144.svg)](https://doi.org/10.5281/zenodo.24944144)

Lean 4 formalization of the paper *The Collatz conjecture as an exponential Diophantine equation
with a recursively defined exponent* by Ihor Handziuk
(ORCID [0009-0003-4846-0022](https://orcid.org/0009-0003-4846-0022)). The paper is in
[`paper/`](paper): [PDF](paper/handziuk-collatz-diophantine.pdf),
[LaTeX source](paper/handziuk-collatz-diophantine.tex). It is also on Zenodo,
[doi:10.5281/zenodo.24944620](https://doi.org/10.5281/zenodo.24944620), where this repository is
archived as well, [doi:10.5281/zenodo.24944144](https://doi.org/10.5281/zenodo.24944144) (all
versions).

The paper defines a function `F_Col` by an explicit formula in powers of 2 and 3 whose exponent is
given by a recurrence on residues modulo 3. It proves that `F_Col` returns a positive integer that
reaches 1 for every tuple of parameters, takes distinct values at distinct tuples, and takes every
value that reaches 1 except the powers of 2. Consequently, the Collatz conjecture is equivalent to
the solvability of an exponential Diophantine equation, whose solution is then unique
(Theorem 1.1).

All proofs are complete. There is no `sorry`, `admit`, `native_decide` or added axiom, and the main
theorems depend only on Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`
(printed by `CollatzFormal/Check.lean` during the build). The Collatz conjecture itself appears
only as a statement (`CollatzConjecture`). As stated in the paper's Acknowledgment, the Lean code
was generated with AI assistants.

Versions: Lean `v4.36.0` ([`lean-toolchain`](lean-toolchain)) and Mathlib tag `v4.36.0`
(commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, pinned in [`lake-manifest.json`](lake-manifest.json)).

## Paper-to-Lean map

Definitions (read [`CollatzFormal/Defs.lean`](CollatzFormal/Defs.lean) to check the statements):
`col` and `ReachesOne` (the Collatz map), `CollatzConjecture`, `Admissible` (the tuples of `P_n`),
`q` (the recurrence (1.2)), `hExp` (the exponent `h`), `FCol` (the function (1.1)),
`DiophantineCollatzConjecture` (Conjecture 1.1). `FCol_rat` in
[`Faithful.lean`](CollatzFormal/Faithful.lean) shows that `FCol` is exactly the rational
expression (1.1) and is at least 1.

| Paper | Lean (file in `CollatzFormal`) |
|---|---|
| Theorem 1.1 | `CollatzFormal.main_theorem`, `CollatzFormal.main_theorem_FCol` (`Main.lean`) |
| Lemma 2.1 | `two_pow_mod_three`, `even_of_two_pow_mod_three` (`Basic.lean`) |
| Lemma 2.2 | `rep_one`, `rep_double`, `rep_odd_step` (`Basic.lean`) |
| Lemma 2.3 | `four_pow_three_pow`, `four_pow_mul` (`Basic.lean`) |
| Lemma 2.4 | `period_three` (`Basic.lean`) |
| Theorem 3.1 | `theorem_3_1` (`Main.lean`) |
| Theorem 3.2 | `theorem_3_2` (`Main.lean`) |

[`CollatzFormal/Check.lean`](CollatzFormal/Check.lean) also evaluates the worked example of the
paper (`F_Col(0, 1, 2, 2) = 151`, `h = 5`).

## Building

1. Install [elan](https://github.com/leanprover/elan), the Lean version manager, and git.
2. Run:

```
git clone https://github.com/IhorHandziuk/collatz-diophantine.git
cd collatz-diophantine
lake exe cache get   # downloads the prebuilt Mathlib library (several GB)
lake build           # builds the library and prints the axiom audit
```

The GitHub Actions workflow [`lean-verify.yml`](.github/workflows/lean-verify.yml) runs the same
build from a clean checkout on every push, prints the axiom audit, and replays every module
through Lean's kernel with `leanchecker`. The workflow [`paper.yml`](.github/workflows/paper.yml)
compiles the paper with pdfLaTeX.

## License and citation

The Lean code is licensed under the Apache License 2.0 ([`LICENSE`](LICENSE)). The paper in
[`paper/`](paper) is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). To cite
this work, use [`CITATION.cff`](CITATION.cff) (GitHub's *Cite this repository* button).
