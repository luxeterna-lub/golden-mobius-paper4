# Finite-Horizon Optimality and Uniform Separation in Irrational Rotations

**Kota Akima** · FICTOSYNTH (independent research project), Japan  
December 2026 · v1.0.1 · <contact@fictosynth.com>

[Paper (PDF)](paper/Golden_Mobius_Paper_IV.pdf) · [Reading copy](paper/Golden_Mobius_Paper_IV.md) · [TeX](paper/Golden_Mobius_Paper_IV.tex) · [Proof audit](BUILD_AND_AXIOM_AUDIT.md) · [Interactive specimen](https://fictosynth.com/mobius/)

> **Editorial revision.** The Lean sources and reproduction data match v1.0.0. The archived audits and original approvals refer to v1.0.0.

Which rotations keep their first $N$ points well separated for every $N \ge 2$? Multiplying the minimum separation by the sample count $N$ gives an optimal uniform score of $1/\sqrt{5}$ throughout a continuous transition from arc to chord. Four reflection pairs maximize the arc score. **The fourth observation alone** removes one pair beyond the threshold, leaving three for the chord.

[![Four reflection pairs maximize the score up to the crossing at about 0.69420. Three pairs remain thereafter.](paper/transition.png)](paper/transition.pdf)

Theorem B concerns $t^3+t^2=1$ with $0<t<1$. Write $E_m$ for the larger of the distances of $mt$ and $mt^2$ to the nearest integer. In the maximum norm, at every positive integer $m$ the score $mE_m^2$ strictly exceeds $1/(8t^2+7t-4)$. Both its infimum and its lower limit equal that value. Section 5 explains how the choice of norm affects finite exceptions.

## Scope and evidence

| Evidence | Scope |
| --- | --- |
| Lean proofs | Theorem A classifies the maximizing angles. Theorem B proves the strict finite bound and the equality of the infimum and lower limit. |
| Computation | Integer interval certificates cover 11 distinct two-dimensional minima and a single one-dimensional minimum shared by four runs. |
| Arguments in the paper | Section 5 identifies the classical asymptotic input. The Lean corollary assumes the relevant class membership and the classical upper bound. |
| Limits | The cubic bound uses the specified basis and maximum norm. The computed local minima do not determine global basin sizes. No priority claim is made. |
| Axiom audit | 205 public declarations in the [v1.0.0 audit](BUILD_AND_AXIOM_AUDIT.md). The dependency union is `propext`, `Classical.choice` and `Quot.sound`. |

## Proofs

The table gives entry points in the `GoldenMobius` namespace. [The full list](lean/Audit.lean) contains 205 public declarations.

| Result | Source | Entry points |
| --- | --- | --- |
| Fixed horizon and Prasad normalization | [Finite](lean/GoldenMobius/Circle/Finite.lean) · [Prasad](lean/GoldenMobius/Circle/Prasad.lean) | `finite_optimum`, `prasad_max` |
| A · Prefix identity and threshold | [Arc](lean/GoldenMobius/Circle/Arc.lean) · [Threshold](lean/GoldenMobius/Circle/Threshold.lean) | `arc_shift`, `critical_spec` |
| A · Classification and finite attainment | [Transition](lean/GoldenMobius/Circle/Transition.lean) · [Consequences](lean/GoldenMobius/Consequences.lean) | `transition`, `first_three`, `fourth_value`, `fourth_attainment` |
| B · Two exclusions | [Dual](lean/GoldenMobius/Cubic/Dual.lean) | `by_square`, `by_mod3` |
| B · Sharp constant and conditional corollary | [Cusick](lean/GoldenMobius/Cubic/Cusick.lean) | `plastic_constant`, `change_of_basis`, `cusick_corollary` |
| Section comparison, geometry and returns | [Scaling](lean/GoldenMobius/Cubic/Scaling.lean) · [Lawson](lean/GoldenMobius/Geometry/Lawson.lean) · [Return12](lean/GoldenMobius/Rotation/Return12.lean) | `theta`, `Film.minimal`, `Film.at_clifford`, `histogram` |

## Verification

From the repository root, check the release first. The Python verifier uses only the standard library.

```sh
python3 verify.py
sha256sum -c SHA256SUMS
```

With elan and Git installed, run the following in a fresh checkout. Lake uses the bundled manifest. The audit compares newly computed axiom reports against the immutable record.

```sh
cd lean
lake exe cache get
lake build
python3 audit.py
cd ..
```

Run the finite checks and interval certificates with Python 3.10 or later. The interval script rewrites `balls.json` from the archived centers. The checks remain active under optimization.

```sh
cd reproduction
python3 exact_checks.py
python3 certify.py
python3 check_intervals.py
python3 -O exact_checks.py
python3 -O certify.py
python3 -O check_intervals.py
cd ..
```

For a full replay on Ubuntu 24.04 x86-64, use its system Python 3.12.3 and a virtual environment. On Windows x86-64 the reference interpreter is CPython 3.10.6. Use the corresponding environment's Python executable in the commands below.

```sh
python3 -m pip install -r reproduction/requirements.txt
python3 reproduction/replay.py
python3 -O reproduction/replay.py
python3 verify.py
```

Both replays compare complete platform-specific floating-point outputs and check shared terminal coordinates, integer certificates and the vector figure. See [reproduction details](BUILD_AND_AXIOM_AUDIT.md) for the numerical scope and supported environments. The optional `python3 -O reproduction/supplement/reproduce_extended.py` prints an exploratory grid run to standard output.

## Typesetting

From `paper/`, run the following command twice using a TeX distribution with TX Fonts, Latin Modern and the packages specified in the source.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error Golden_Mobius_Paper_IV.tex
```

## Citation and rights

See [CITATION.cff](CITATION.cff) and [AI assistance and author contributions](AI_CONTRIBUTIONS.md).

The [MIT License](LICENSE) covers the code, Lean proofs, verification scripts and accompanying technical documentation. **All material under `paper/` is excluded.** © 2026 Kota Akima. All rights reserved. See [the paper copyright notice](paper/COPYRIGHT.txt). The license grants no rights to other FICTOSYNTH assets.
