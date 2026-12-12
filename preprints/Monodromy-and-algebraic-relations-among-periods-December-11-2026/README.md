# [Monodromy and algebraic relations among periods](paper.pdf)

OpenAI · December 11, 2026 edition · [Arithmetic tensor geometry, periods and transcendence](../../CONTENTS.md#family-382)

The paper studies periods of smooth quasi-projective varieties over number fields, including periods relative to smooth divisors. For the systems in the paper, the connected 2-adic algebraic monodromy group is defined over the rationals in Betti coordinates. Every polynomial relation over the algebraic numbers among the entries of the period matrix holds on its entire orbit under this group. The dimension of the group gives a lower bound for the transcendence degree. If an elliptic curve over a number field has no geometric complex multiplication, all four entries of its period matrix are algebraically independent.

The proof uses the [adelic comparison theorem](../Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf). Applications include [Schanuel’s conjecture](../Schanuels-conjecture-December-11-2026/paper.pdf) and [the algebraic independence of odd zeta values](../Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf).

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography. The [build directory](build/) also contains the figures. From this manuscript directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:Monodromy-and-algebraic-relations-among-periods-December-11-2026,
  author = {{OpenAI}},
  title = {{Monodromy and algebraic relations among periods}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/paper.pdf}{OAI:Monodromy-and-algebraic-relations-among-periods-December-11-2026}},
  year = {2026}
}
```
