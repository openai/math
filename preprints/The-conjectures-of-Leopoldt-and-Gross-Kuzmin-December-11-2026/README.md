# [The conjectures of Leopoldt and Gross–Kuz’min](paper.pdf)

OpenAI · December 11, 2026 edition · [Arithmetic tensor geometry, periods and transcendence](../../CONTENTS.md#family-382)

Normalize the <i>p</i>-adic logarithm by log<sub><i>p</i></sub> <i>p</i> = 0. Rationally independent <i>p</i>-adic logarithms of nonzero algebraic numbers are algebraically independent over the algebraic numbers. The paper deduces the rank formulas of Leopoldt and Gross–Kuz’min for all number fields and all primes.

The [full p-adic Schanuel conjecture](../The-p-adic-Schanuel-conjecture-December-11-2026/paper.pdf) also treats arguments whose exponentials need not be algebraic.

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography. From this manuscript directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026,
  author = {{OpenAI}},
  title = {{The conjectures of Leopoldt and Gross--Kuz'min}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/paper.pdf}{OAI:The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026}},
  year = {2026}
}
```
