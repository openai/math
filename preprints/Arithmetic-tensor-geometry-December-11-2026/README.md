# [Arithmetic tensor geometry](paper.pdf)

OpenAI · December 11, 2026 edition · [Arithmetic tensor geometry, periods and transcendence](../../CONTENTS.md#family-382)

A tensor can share an index among several points in a plane. How much wire does it take to reproduce that index if one allows two errors, one small in Euclidean norm and one divisible by a large power of two? The paper gives an asymptotic lower bound. Each shared index contributes half the perimeter of the convex hull of its points times the binary logarithm of the number of possible index values.

The [adelic comparison theorem](../Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf) uses this geometry over a number field and its completions.

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography. From this manuscript directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:Arithmetic-tensor-geometry-December-11-2026,
  author = {{OpenAI}},
  title = {{Arithmetic tensor geometry}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf}{OAI:Arithmetic-tensor-geometry-December-11-2026}},
  year = {2026}
}
```
