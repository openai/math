# [Simultaneous adelic comparison and arithmetic tensor geometry](paper.pdf)

OpenAI · December 14, 2026 edition · [Beal’s conjecture and powerful progressions](../../CONTENTS.md#family-385)

The paper compares local measurements of a tensor at all finite places with the cost of a change of coordinates at infinity. Theorem 1.3 makes the comparison simultaneously for every nonzero tensor with algebraic integer entries and every positive scale. Passing to limits of finite rings gives measurements on frequency intervals.

The [paper on the Erdős–Mollin–Walsh conjecture](../The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/paper.pdf) uses these measurements to prove a product formula. The paper on [absolute spectral height inequalities](../Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf) applies the formula to approximation on the projective line.

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography. From this manuscript directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026,
  author = {{OpenAI}},
  title = {{Simultaneous adelic comparison and arithmetic tensor geometry}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf}{OAI:Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026}},
  year = {2026}
}
```
