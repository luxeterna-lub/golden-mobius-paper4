# Build and axiom audit

v1.0.0 · December 2026

## Local release checks

| Check | Result |
| --- | --- |
| Frozen inputs | 32 Lean sources, three build inputs and the axiom record matched all 36 original SHA-256 values |
| Clean Lean project | 31 library modules built from source, 4,983 Lake jobs completed successfully |
| Fresh declaration audit | 205 of 205 reports matched the frozen record |
| Standard-library checks | Ordinary and optimized runs passed, including rejection of reversed endpoints |
| Full replay | Windows x86-64 and Ubuntu 24.04 x86-64, ordinary and optimized runs passed against their respective reference files |
| Manuscript | Nine pages after each of two pdfLaTeX passes, no warnings, overfull or underfull boxes |
| Standalone TeX | The source and vector figure alone reproduced the nine-page PDF byte for byte |

The clean build used a separate working directory on an Intel Core i7-14700F, with no Paper IV compiled products at the start. The directory held a copy of the pinned Mathlib dependency cache. The [build transcript](lean/build.log) records this run. The [workflow](.github/workflows/verify.yml) specifies a fresh Ubuntu runner and downloads the dependency cache with `lake exe cache get`. Local checks do not establish the status of a hosted workflow run.

## Frozen proof inputs

- [Lean 4.36.0](lean/lean-toolchain), compiler commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`
- [Lake configuration](lean/lakefile.toml) and [dependency lock](lean/lake-manifest.json), Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- [Library](lean/GoldenMobius.lean), [bridge](lean/Bridge.lean) and [audit queries](lean/Audit.lean)
- [Axiom output](lean/axioms.log), SHA-256 `c0cba6f02ed8e8d0c383ad9012377ef107331ea902b6992e88a28e1aa990d589`

The [manifest](SHA256SUMS) hashes the exact tracked bytes of every other file. Twenty-five frozen files contain CRLF or mixed line endings. [Git attributes](.gitattributes) protect their original bytes. Other text files use LF. The additional freeze digest in [verify.py](verify.py) hashes sorted lines consisting of the file digest, two spaces, the relative path below `lean/` and LF.

From `lean/` run `lake build` and `python3 audit.py`. The [audit script](lean/audit.py) enumerates public theorems and lemmas, rejects prohibited source constructs, checks the exact 205 queries, confirms the installed version and Mathlib revision, then runs `lake env lean Audit.lean`. It checks the names and dependencies in order and compares the fresh output to the record after normalizing the process output to LF. It never rewrites the frozen inputs.

| Transitive dependencies | Declarations |
| --- | ---: |
| `propext`, `Classical.choice`, `Quot.sound` | 198 |
| `propext`, `Quot.sound` | 2 |
| `propext` | 2 |
| None | 3 |

No dependency on `sorryAx` or any axiom outside the three listed above appeared. The check covers all explicit public theorems and lemmas of this library. Lean includes dependencies through private lemmas in the reports.

## Scope

The [declaration map](README.md) gives the main entry points. All names below are relative to `GoldenMobius`.

**Theorem A.** [Sieve](lean/GoldenMobius/Circle/Sieve.lean) proves the four rational windows. [Tail](lean/GoldenMobius/Circle/Tail.lean) and [Exceptional](lean/GoldenMobius/Circle/Exceptional.lean) implement the one-sided chains, the quadratic estimates and the exceptional lag. [Threshold](lean/GoldenMobius/Circle/Threshold.lean) encloses the unique crossing between 0.69420454955 and 0.69420454956 using alternating series bounds. [Transition](lean/GoldenMobius/Circle/Transition.lean) includes the fourth reflection pair at equality.

**Theorem B.** [Sharp](lean/GoldenMobius/Cubic/Sharp.lean) checks denominators 1 to 99 by rational arithmetic. [Strip](lean/GoldenMobius/Cubic/Strip.lean) and [Embedding](lean/GoldenMobius/Cubic/Embedding.lean) reduce the remaining case to integer coefficients of absolute value below two. The [two endings](lean/GoldenMobius/Cubic/Endings.lean) use the square gap and reduction modulo three. [Orbit](lean/GoldenMobius/Cubic/Orbit.lean) and [Limit](lean/GoldenMobius/Cubic/Limit.lean) give the limiting subsequence. [Cusick](lean/GoldenMobius/Cubic/Cusick.lean) gives the squared score, strict inequality and both limiting equalities. The conditional corollary assumes the classical upper bound and membership of the transformed pair in the class. The two main theorems require neither hypothesis. The Euclidean comparison in Section 5 is an explanatory calculation in the manuscript.

**Other results.** [Finite](lean/GoldenMobius/Circle/Finite.lean) characterizes the regular polygon and next collision. [Prasad](lean/GoldenMobius/Circle/Prasad.lean) treats the lag multiplier. [Separation](lean/GoldenMobius/Cubic/Separation.lean) and [Scaling](lean/GoldenMobius/Cubic/Scaling.lean) concern raw sections at fixed positive weights. [Lawson](lean/GoldenMobius/Geometry/Lawson.lean) uses the explicit parametrization and the displayed Willmore formula. [Bins](lean/GoldenMobius/Rotation/Bins.lean) and [Return12](lean/GoldenMobius/Rotation/Return12.lean) connect the half-open partition to 75, 128 and 18 complete gaps at 233 observations.

## Reproduction and numerical scope

[Exact checks](reproduction/exact_checks.py) and [interval verification](reproduction/certify.py) use standard-library arithmetic. The [certificate](reproduction/balls.json) uses integer endpoints at scale $10^{42}$. The fifteen centers represent eleven distinct two-dimensional balls and one one-dimensional ball of radius $10^{-10}$ turns. Each contains a unique strict local minimum. Derivative intervals exclude zero at the two algebraic targets. These Python results are separate from the Lean proofs. They do not establish global counts of minima or convergence of infinite trajectories.

The [replay](reproduction/replay.py) uses the [locked Python packages](reproduction/requirements.txt). It verifies the archived centers first and repeats the calculation after recomputing all trajectories. It compares full files with no numerical tolerance. The public [initial replay](reproduction/p0.json) contains the standalone results. Two comparison fields requiring a private hardware report are omitted. No hardware report or application code is required.

Intermediate floating-point values depend on the math library, vector instructions and interpreter. The Windows CPython 3.10.6 reference is [fixed.json](reproduction/fixed.json). Ubuntu 24.04 on x86-64 uses its system CPython 3.12.3, with [initial](reproduction/ubuntu-24.04/p0.json) and [extended](reproduction/ubuntu-24.04/fixed.json) references. Linux subprocesses use one OpenBLAS thread, the Nehalem kernel and restricted CPU dispatch as specified in the replay. A different platform or toolchain may produce a comparison failure.

The runs agreed across platforms on all fifteen terminal coordinates and stopping steps, the integer certificate and [Figure 1](paper/transition.pdf). The vector figure has SHA-256 `72776ea2b33b6cb5dc504abeb11146a2f8ea93f28ae5045378a474aa5db4d0a6`.

The [independent supplement](reproduction/supplement/reproduce_extended.py) was also run with and without optimization on Windows. Both [grid results](reproduction/supplement/grid.json) agreed, with six archived starts and 36 fresh seeds. These are numerical observations. They do not add certified minima to the paper.
