# [The p-adic Schanuel conjecture](paper.pdf)

OpenAI · December 11, 2026 edition · [Arithmetic tensor geometry, periods and transcendence](../../CONTENTS.md#family-382)

For every prime <i>p</i>, take <i>n</i> rationally independent arguments in the open disk of convergence of the <i>p</i>-adic exponential. At least <i>n</i> of the arguments and their exponentials are algebraically independent. For arbitrary arguments the paper gives a formula for the transcendence degree in terms of the exponential graph.

For the case of logarithms of algebraic numbers and its applications to regulators, see [The conjectures of Leopoldt and Gross–Kuz’min](../The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/paper.pdf).

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography. From this manuscript directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:The-p-adic-Schanuel-conjecture-December-11-2026,
  author = {{OpenAI}},
  title = {{The p-adic Schanuel conjecture}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/paper.pdf}{OAI:The-p-adic-Schanuel-conjecture-December-11-2026}},
  year = {2026}
}
```
