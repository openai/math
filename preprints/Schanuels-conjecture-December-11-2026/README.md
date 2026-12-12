# [Schanuel’s conjecture](paper.pdf)

OpenAI · December 11, 2026 edition · [Arithmetic tensor geometry, periods and transcendence](../../CONTENTS.md#family-382)

If <i>m</i> complex numbers are linearly independent over the rationals, the field they generate together with their exponentials has transcendence degree at least <i>m</i> over the rationals. In particular, <i>e</i>, π, log π, <i>e</i><sup>π</sup>, π<sup><i>e</i></sup> are algebraically independent.

The proof treats a complex number as an integral along a path and applies the [estimates for periods](../Monodromy-and-algebraic-relations-among-periods-December-11-2026/paper.pdf).

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography. From this manuscript directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:Schanuels-conjecture-December-11-2026,
  author = {{OpenAI}},
  title = {{Schanuel's conjecture}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/Schanuels-conjecture-December-11-2026/paper.pdf}{OAI:Schanuels-conjecture-December-11-2026}},
  year = {2026}
}
```
