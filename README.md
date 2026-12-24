# A highly supertransitive subfactor has large index

Kim Morrison

Let a finite-depth subfactor have index $I>4$ and supertransitivity $s$.

1. For every such subfactor, $s+1<\exp(6I)$.
2. For every $\varepsilon>0$ there is a threshold $I_0>4$ such that $\log(s+1)\le (1+\varepsilon)I$ whenever $I\ge I_0$.

[Hexagon publication](https://hexagonmath.org/2612.06976v1) · [Read the paper](article/main.pdf) · [Palomar verification (v1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000057&version=1)

[Read the Lean statement](Challenge.lean#L417) · [Follow the proof in Lean](Solution.lean) · [Article source](article/main.tex) · [Formalization metadata](formalization.yaml)

## What Lean proves

[Challenge.lean](Challenge.lean#L417) states both parts of Theorem 1. It imports only Mathlib and Tau Ceti. [Solution.lean](Solution.lean) proves both statements independently of the challenge. The two proof placeholders in the challenge mark the targets for [the comparator](comparator.json).

Two results from the literature are explicit hypotheses. Neither has been formalized here.

- [StandardInvariantConstruction](Challenge.lean#L395) supplies a Jones tower for each inclusion and identifies the index, box dimensions and principal graphs with the data used in the proof. Both bounds use this construction.
- [SmallIndexClassification](Challenge.lean#L388) says that if $4<I\le21/4$ and a first discrepancy exists, then $s\le7$. Only the first bound uses this result.

The [appendix](article/main.tex) explains how the Lean definitions relate to subfactors. The library also proves [existence and uniqueness of the first discrepancy and the degree bound](SpectralBounds/InclusionBounds.lean), [the spectral and path bounds](SpectralBounds/InclusionSpectrum.lean) and [positivity and the moment representation](SpectralBounds/Spectrum/ClassState.lean).

## Checking the results

With the pinned Lean toolchain and a supported sandbox, run the comparator in a fresh checkout before creating a `.lake` directory.

```sh
lake comparator --config comparator.json --json
```

To build the full library and check its axiom dependencies, run

```sh
lake build SpectralBounds Challenge Solution
lake env lean --run AuditAll.lean
```

The audit checks private and public declarations in the library. It allows only `propext`, `Classical.choice` and `Quot.sound`. The external results above appear as arguments to the theorems.

To rebuild the article and check the numerical estimates, run

```sh
cd article
latexmk -pdf -halt-on-error main.tex
python3 check_bounds.py
python3 check_return.py
```

The Lean code is licensed under [Apache 2.0](LICENSE). [SpectralBounds/TL](SpectralBounds/TL) includes code adapted from [Tau Ceti PR 66279](https://github.com/TauCetiProject/TauCeti/pull/66279) by Rudy Alvarez and the Tau Ceti contributors. See [formalization.yaml](formalization.yaml) for sources and AI use.
