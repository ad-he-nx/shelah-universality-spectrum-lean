# A positive answer to Shelah’s universality spectrum problem for countable theories

Adam Henriksson · Revised 26 December 2026

[Preprint](paper/Shelah-Universality-Spectrum-26Dec2026.pdf) · [LaTeX](paper/Shelah-Universality-Spectrum-26Dec2026.tex) · [Statements](Challenge.lean) · [Proofs](Solution.lean) · [Palomar metadata](formalization.yaml)

An infinite cardinal $\lambda$ belongs to the universality spectrum of a theory if some model of size $\lambda$ admits elementary embeddings of all models of that theory of size $\lambda$. For complete theories in countable languages with an infinite model, the intersection of all these spectra is itself a spectrum. A single graph on the natural numbers witnesses this for every cardinal at once.

For any prescribed finite lower bound on girth, the graph can be chosen so that no two vertices of degree at least three are adjacent in any model of its theory. For all infinite $\kappa\leq\mu$, the least number of $\mu$-sized hosts covering the $\kappa$-sized models is the same for weak, induced and elementary graph embeddings. It equals the largest elementary covering number among the theories under consideration.

## Formal results

[Comparator](comparator.json) checks 4 declarations in the `LeastSpectrum` namespace.

| Preprint | Lean declaration | Result |
| --- | --- | --- |
| Theorem 1 | [`sparse_graph_spectrum`](Solution.lean) | One graph realizes the least spectrum and the largest covering numbers. A weakly covering graph family transfers to every eligible theory with the same index set. |
| Section 3 | [`relational_spectrum`](Solution.lean) | A relational witness with quantifier elimination, joint embedding and amalgamation attains the maximum for ordinary embeddings. |
| Theorem 4 | [`Sums.disjoint_sum_spectrum`](Solution.lean) | The minimum size of a covering family for a dense disjoint sum is the minimum for partial profiles. A universal host exists exactly when the completions fit in the given cardinal and each has a universal model there. |
| Section 5 | [`Limit.language_bound`](Solution.lean) | Every fixed complete theory with an infinite model has arbitrarily large universal cardinals where another theory in a possibly larger language has no universal model. |

Theorem 1 establishes the existence of a least spectrum. Identifying its uncountable cardinals is a separate question (Shelah, Sh:E103, Question 0.1). The product formula assumes an infinite relational language of positive arities, a satisfiable theory requiring infinite models and input size at least the language cardinality. The Lean construction allows every natural girth bound. Unused subdivision vertices are isolated. The forcing observation in Section 4 is outside the formalization.

## Background and proof files

[Shelah, Problem 2.3(2)](https://doi.org/10.1111/theo.12289) asks which theories have the smallest spectrum. The graph result uses elementary universality for the comparison class. The relational witness addresses the ordinary embedding convention. [Kojman and Shelah](https://doi.org/10.1016/0168-0072(92)90034-W) give background on universal families.

The main proof file [LeastSpectrum.lean](LeastSpectrum.lean) is unchanged from the 26 December archive. Separate files specify the statements for comparison and check their types.

## Reproducing the checks

Use Git, Elan and a 64-bit Linux system with Bubblewrap for Comparator. The first command downloads the dependencies and compiled cache. The [toolchain](lean-toolchain) selects Lean 4.36.0 and the [manifest](lake-manifest.json) pins [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and its dependencies.

```sh
lake exe cache get Mathlib.ModelTheory.Graph Mathlib.ModelTheory.Encoding Mathlib.ModelTheory.Complexity \
  Mathlib.Combinatorics.SimpleGraph.Girth Mathlib.Tactic.Push Mathlib.Tactic.Tauto \
  Mathlib.Tactic.FinCases Mathlib.Data.Fintype.Sum
lake build
lake env lean Verify.lean
lake env lean Audit.lean
lake env lean CheckSubmission.lean
lake comparator --config comparator.json
```

[Verify.lean](Verify.lean) checks 20 declarations in the proof development. [CheckSubmission.lean](CheckSubmission.lean) prints the [compared statements and their axiom dependencies](Statements.txt). [Audit.lean](Audit.lean) checks further graph declarations, with some overlap. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Every proof hole in `Challenge.lean` marks a target listed in `comparator.json`. The solution imports the proofs independently of the challenge.

Comparator accepted all selected statements locally. Lean, Con-Ron and NanoDa accepted the exported proofs. Bubblewrap could not mount its temporary filesystem, so the local comparison ran without its nested sandbox. The [Palomar preflight](.github/workflows/preflight.yml) runs separately on GitHub Actions for the selected commit.

## Authorship and review

AI tools assisted with research, programming and writing. The main AI contribution to the proof came from GPT-6.3 Astra. OpenAI Codex (GPT-6) prepared the Lean comparison, checked the statements against the preprint and ran the local tests. The preprint has not undergone peer review.

[Creative Commons Attribution 4.0 International](LICENSE) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

## Versions

[v1](https://zenodo.org/records/25098803) · 11 Dec 2026  |  [v2](https://zenodo.org/records/25647231) · 26 Dec 2026
