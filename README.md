# A non-progressive arithmetic orbit limit in the binary shift

[Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean theorem](lean/FixedDirac.lean#L167) · [Verification](verification/README.md)

**Yuanhongde Wang** · [ORCID 0009-0002-0915-1481](https://orcid.org/0009-0002-0915-1481) · Independent preprint

**Must the raw orbit limit be progressive?** No. A generic point can have a non-progressive arithmetic orbit limit. On the two-sided binary shift, sample an orbit at the times *n*, *2n* and *3n* over the same intervals. The first moving coordinate has the prescribed distribution, while the next two approach different fixed points. A clopen box has positive mass, but not one of the required return intersections has positive mass.

## Problem Source

Bryna Kra, Joel Moreira, Florian K. Richter and Donald Robertson, [*The density finite sums theorem*](https://doi.org/10.1007/s00222-025-01371-8), *Inventiones mathematicae* **243**, 1–31 (2026), published online 24 September 2025. The unnumbered question immediately after equation (4.1) is on [p. 11 of the published text](https://link.springer.com/content/pdf/10.1007/s00222-025-01371-8.pdf#page=11) and [p. 10 of arXiv:2504.06424v3](https://arxiv.org/pdf/2504.06424v3#page=10).

The question concerns the **particular empirical limit** of the given point along its designated Følner sequence. It does not ask whether another progressive measure exists. The counterexample does not contradict Theorem 3.3, Theorem 4.9 or the density finite sums theorem. *Inventiones mathematicae* is the source of the question, not a venue for this preprint.

## Two counterexamples

For *k* = 3 use the intervals $[10^N,10^N+N)$ for $N\geq 1$. Let *z* and *o* be the all-zero and all-one sequences. The four-coordinate limit is the product of the point mass at the starting point *a*, the source law μ, and the point masses at *z* and *o*. The entire sequence converges, so taking a subsequence cannot fix the return failure.

* **Theorem 1, paper proof.** The fair Bernoulli measure has full support. The first box has mass 1/2, and the starting point is also generic along ordinary prefixes. The joint limit is taken along the displaced intervals, not along ordinary prefixes.
* **Proposition 2, Lean proof.** For the point mass at *z*, the box has mass 1. The starting point lies outside the support, as the definition of genericity permits. Its positive orbit closure nevertheless has full measure. [The terminal theorem](lean/FixedDirac.lean#L167) takes no source-genericity or probability-law hypothesis.

## Verification

Six Lean 4.33.1 modules compiled from fresh project output. A separate consumer checked 138 declarations, 87 named theorems using only standard axioms, and the full point-mass theorem signature. The 18 original probes are included in the 87. The full-support Bernoulli example is proved on paper. [The complete transcript](verification/audit.txt) and [the independent consumer](verification/Audit.lean) are included. Two independent finite computations reproduce the one-bit and disjoint-gate probabilities. They are checks, not proofs of infinite limits.

With Python 3.10 or later, run the checksums, saved transcript checks and exact finite computations without using Lean:

```sh
python3 -B verify.py --exact
```

For fresh Lean verification, use Git and the pinned Lean toolchain. The dependency setup may download Mathlib and supporting packages. Run from the repository root:

```sh
(cd lean && lake exe cache get $(cat ../verification/imports.txt))
python3 -B verify.py --lean
```

The second command runs six project modules serially in a new temporary directory, followed by a separate consumer. See [the verification guide](verification/README.md) for the toolchain, receipt scope and fallback if a binary cache is unavailable.

## AI assistance and citation

AI systems assisted substantially with the construction, mathematical writing, formalization, finite tests and review. This independent preprint has not been peer reviewed.

[MIT license](LICENSE) · [Citation](CITATION.cff)
