# [Algebraic independence of odd zeta values](paper.pdf)

OpenAI · December 11, 2026 edition · [Arithmetic tensor geometry, periods and transcendence](../../CONTENTS.md#family-382)

The numbers π, ζ(3), ζ(5), … are algebraically independent over the algebraic numbers. Multiple zeta values indexed by words in 2 and 3, including the empty word, form a basis for the algebra of multiple zeta values over the rationals and over the algebraic numbers.

The proof uses the [monodromy orbit theorem for periods](../Monodromy-and-algebraic-relations-among-periods-December-11-2026/paper.pdf).

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography. From this manuscript directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:Algebraic-independence-of-odd-zeta-values-December-11-2026,
  author = {{OpenAI}},
  title = {{Algebraic independence of odd zeta values}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf}{OAI:Algebraic-independence-of-odd-zeta-values-December-11-2026}},
  year = {2026}
}
```
