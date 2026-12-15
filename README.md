# Three Diophantine exponents and the integers

Robin Gounder and Samuel Schmidt · 15 December 2026

[Preprint and reproducibility package · v1.0.0](https://github.com/Kohze/three-diophantine-exponents/releases/tag/v1.0.0)

The preprint studies joint spectra of three classical exponents, including the complete square-boundary fiber in dimension four. Lean checks the nonsemialgebraicity argument in the periodic model. The arithmetic transfer, exact fiber and integer interpretation also require the written arguments. This preprint has not been independently peer reviewed.

- [Read the paper](output/pdf/Three-Diophantine-Exponents-and-the-Integers.pdf)
- [LaTeX source](Three-Diophantine-Exponents-and-the-Integers.tex)
- [Lean statement index](lean/TrNatMain.lean) and [full entry point](lean/TripleProof.lean)
- [Clean build and dependency transcript](verification.txt)
- [Exact arithmetic output](checks.txt)

## Claims and verification

For approximation by rational k-planes in dimension n, the coordinates are the uniform and ordinary exponents at index k−1 and the ordinary exponent at index k, all for the same vector. The third coordinate is shifted up by one in the periodic model. The extra coordinate is entirely arithmetic. No period parameter appears in the statements about spectra.

| Result | Scope |
|---|---|
| Theorem 1 | Lean verifies unbounded cut complexity and nonsemialgebraicity of the closure of periodic triples. The transfer to exponents has the published joint correspondence as an explicit hypothesis. The passage to component counts and the o-minimal consequence are mathematical arguments in the paper. |
| Theorem 2 | Written proof of the complete dimension-four fiber on the indicated locus, realization of every finite point, and the two-term asymptotic for the component count. Independent exact arithmetic tests cover specific cases. |
| Theorem 3 | Written proof defining the integers in the ordered real field with a predicate for the arithmetic triple. The corollary on undecidability refers to the first-order theory, not a decision procedure for single triples. |

## Lean guide

Use ℓ = n − k − 1 and r = k − 2 in namespace Transition.Natural. The support modules include general ordered path and polynomial machinery shared with the authors' companion transition manuscript. The import closure needed here is included locally.

| File | Main content |
|---|---|
| TrNatBase | Definitions of the band, peak and finite closure |
| TrNatBlock, TrNatBand, TrNatClosed | Growth between selected runs and a positive integer index for each admissible band, including closure |
| TrNatRows, TrNatPeak | Realization and conservative bounds for the third coordinate |
| TrNatClosure, TrNatCuts | Passing forbidden gaps to the closure and forcing arbitrarily many polynomial cuts |
| TrNatAffine | Equivalence of row sampling and continuous trajectories, including the third observable |
| TrNatArithmetic | The arithmetic triple defined using saturated integral bases, and the coordinate shift |
| TrNatMain | supply_all, unbounded_cuts, model_nonsemialgebraic, external, arithmetic_nonsemialgebraic |

The proof of nonsemialgebraicity deliberately uses a sparse subsequence and coarser estimates than Section 3. It proves the obstruction without the exact formula or the asymptotic count. The hypothesis external is the equivalence of the arithmetic triple with the continuous periodic closure. It is not a custom axiom.

## Reproduction

Run the following from the directory containing this file with Python 3.11 or later. No third-party Python packages are needed.

```text
python -B verify_files.py
python -B check_general.py
python -B check_four.py
python -B check_cap.py
```

With Git and elan installed, run the following from the lean directory. The supplied lean-toolchain and lakefile.toml pin Lean 4.34.1 and the mathlib revision.

```text
lake update
lake exe cache get
python -B replay.py --jobs 4 --fresh
```

A prebuilt clean checkout with its own transitive packages can be used via `--mathlib PATH`, as for the supplied transcript. The script compiles in an empty temporary directory with warnings as errors, checks the dependencies of named theorems, and runs leanchecker. Use `--compile-only` instead of `--fresh` to skip kernel replay. The transcript is a local verification record, not an external certification.

Run `python -B build.py` from the directory containing the LaTeX source to typeset the paper. It uses XeLaTeX, Times New Roman, TikZ and the packages in the preamble. The supplied PDF has been rendered and checked. Build dates, platforms and fonts may change its digest.

SHA256SUMS covers the supplied files except itself. The manifest supports integrity checks against this copy, not priority or an immutable release.
