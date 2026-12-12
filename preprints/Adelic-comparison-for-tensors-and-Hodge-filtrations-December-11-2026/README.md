# [Adelic comparison for tensors and Hodge filtrations](paper.pdf)

OpenAI · December 11, 2026 edition · [Arithmetic tensor geometry, periods and transcendence](../../CONTENTS.md#family-382)

For a tensor over a totally imaginary number field, the paper bounds a weighted sum of local comparison gaps in terms of the height of the tensor. For scalars the comparison gives the product formula. The application to Hodge filtrations allows the same pair of embeddings to serve for a prescribed list of tests at each scale.

The proof uses [Arithmetic tensor geometry](../Arithmetic-tensor-geometry-December-11-2026/paper.pdf). The [paper on periods](../Monodromy-and-algebraic-relations-among-periods-December-11-2026/paper.pdf) applies the comparison to several filtrations at once.

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography. The [build directory](build/) also contains the figures. From this manuscript directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026,
  author = {{OpenAI}},
  title = {{Adelic comparison for tensors and Hodge filtrations}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf}{OAI:Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026}},
  year = {2026}
}
```
