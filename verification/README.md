# Verification guide

## What has been checked

The six sources were compiled into an initially empty project output tree. Each run used one worker and treated warnings as errors. The checked scope is the **point-mass example** and a conditional transfer theorem, not construction of a fully supported Bernoulli measure.

| Module | Project imports | Checked step | In-source probes |
| --- | --- | --- | ---: |
| [Core](../lean/Core.lean) | None | Intervals, separated windows, exact counts and return obstruction | 4 |
| [ClosedWindows](../lean/ClosedWindows.lean) | None | Closed-set upper bounds from clopen observations | 2 |
| [EmpiricalOrbit](../lean/EmpiricalOrbit.lean) | Core, ClosedWindows | The shift homeomorphism and normalized orbit measures | 2 |
| [DirectBC](../lean/DirectBC.lean) | EmpiricalOrbit | Signed bounded continuous test integrals from the closed-set bound | 3 |
| [DirectTopology](../lean/DirectTopology.lean) | DirectBC | Weak convergence in the topology induced by those integrals | 2 |
| [FixedDirac](../lean/FixedDirac.lean) | DirectTopology | Explicit source, invariance, mixing, both limits and all failed returns | 5 |

The [module digests](modules.json), [18 in-source reports](probes.txt) and [consumer transcript](audit.txt) identify the versions checked here.

The initial attempt to check all declarations in a non-module consumer stopped at a memory limit and yielded no report. The distributed [consumer](Audit.lean) adds only the Lean `module` header. In a separate successful check it imported the six compiled modules through `FixedDirac`, displayed **138** declarations, queried all **87** named theorems and checked the full type of `KMRR41.FixedDirac.explicit_k_three` with an explicit example. The 18 earlier axiom probes are a **subset**, not 18 additional theorems. The 87 reports break down as follows:

* 81 use propositional extensionality, classical choice and quotient soundness.
* `m_pos` and `m_succ` use propositional extensionality and quotient soundness.
* `H_succ` and `four_eq` use only propositional extensionality.
* `model_reads` and `Windows.subset_shell` use no axioms.

These records come from separate module and consumer runs, not from a single invocation of the portable wrapper below. Comparing saved output is a static check, not a fresh kernel run.

## Statement conventions

Lean stage *n* corresponds to stage *N* = *n* + 1 in the paper. Coordinates are numbered 0 to 3. The box restricts 1, 2 and 3 to [0], [0] and [1]. The common time shift for the return condition is applied to 0, 1 and 2. The return intersection is null even at time zero.

[The conditional theorem](../lean/DirectTopology.lean#L44) requires a generic source and a positive one-bit cylinder. [The final theorem](../lean/FixedDirac.lean#L167) discharges both assumptions. It gives an invariant point mass with every set of measure zero or one, strong mixing, the Følner condition, two weak limits and a positive box without returns. See also [the independent square](../lean/FixedDirac.lean#L123), [the forward orbit closure](../lean/FixedDirac.lean#L145), [the zero-mass neighborhood](../lean/FixedDirac.lean#L152) and [the explicit limiting point mass](../lean/FixedDirac.lean#L163).

Weak convergence is defined on the probability subtype by the initial topology of bounded continuous integral evaluations. Real integrals use the difference of the positive and negative Lebesgue integrals. No equivalence theorem with Mathlib's bundled probability, Bochner-integral or ergodic-system APIs is asserted. The full-support law, its ordinary-prefix genericity, its mixing proof and the disjoint alternative gates are paper results.

## Reproduction

Run from the repository root, in a UTF-8 environment. Python 3.10+ and its standard library suffice for the first two commands.

```sh
python3 -B verify.py --static
python3 -B verify.py --exact
```

The first checks the manifest, the source declarations, the import graph and the two recorded proof transcripts. The second also runs [the direct enumeration](checks.py) and [the independent integer-index implementation](witness.py). The [comparison driver](replay.py) checks the two JSON outputs byte for byte, independently compares the return tests, and requires that both programs reject all three optimization modes: `-O`, `-OO` and `PYTHONOPTIMIZE=1`. The [first result](results.json) covers 400 geometry stages, 2,628 joint centers and 256,668 offsets. The [second result](witness.json) includes 8,194 source words, 29,523 subset atoms, 3,741 joint centers and 435,203 offsets. The two ranges overlap. For both fair-law boxes the masses of the box, backward condition and intersection are 1/2, 0 and 0.

### Fresh Lean replay

Use a clean checkout, Git and elan. The [toolchain](../lean/lean-toolchain) fixes Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`). The [Lake lock](../lean/lake-manifest.json) fixes Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and eight additional Git revisions. The dependency preparation step below uses Lake and requires network access unless the dependencies are already available. It requests only [the direct Mathlib imports](imports.txt) and their dependencies.

```sh
(cd lean && lake exe cache get $(cat ../verification/imports.txt))
python3 -B verify.py --lean
```

If the cache is unavailable, build the required dependencies from source instead of running the cache command:

```sh
(cd lean && lake build $(cat ../verification/imports.txt))
```

The verifier requires the dependency checkouts and compiled Mathlib inputs to exist. It checks all Git revisions and the pinned Mathlib manifest, rejects project-name shadowing and ignores any existing project build directory. It copies each source into a fresh temporary directory and invokes the pinned compiler with `-j1 -DwarningAsError=true`. For each module it requires a zero exit code, all five compiler outputs and the exact in-source axiom transcript. It then runs the separate consumer, checks names and allowed axioms, and compares its output with the stored transcript. `--all` also runs the finite tests. On POSIX systems `sh verify.sh` forwards the same options. No project artifacts or dependency binaries are included.

### Paper

The [four-page PDF](../paper/main.pdf) was typeset from [the main source](../paper/main.tex) and [the appendix](../paper/coverage.tex) with pdfLaTeX, using two passes. To rebuild a separate copy with TeX Live and Latin Modern installed:

```sh
mkdir -p build/paper
cd paper
export SOURCE_DATE_EPOCH=1797206400 FORCE_SOURCE_DATE=1 TZ=UTC
for p in 1 2; do
    pdflatex -no-shell-escape -halt-on-error -file-line-error -interaction=nonstopmode \
        -jobname=KMRR-41-raw-orbit-limit -output-directory=../build/paper main.tex || exit 1
done
```

Installed fonts and TeX versions can affect the exact PDF bytes. The [manifest](../SHA256SUMS) identifies the inspected file.
