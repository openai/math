# [Artin holomorphy and positive interpolation](paper.pdf)

OpenAI · December 25, 2026 edition · [The Birch and Swinnerton-Dyer conjecture for abelian varieties over number fields](../../CONTENTS.md#family-387)

For a finite Galois extension of ℚ with group $G$, take a real smooth function of compact support on $\mathbb R\times G$. Fix any closed half-line $I$. The paper constructs a nonnegative smooth replacement supported in $I\times G$. At every zero of multiplicity $m$ of a completed irreducible Artin *L*-function, the Fourier matrices of the two functions in the corresponding representation agree through order $m-1$. One may prescribe an exponential rate of decay for the replacement and all its derivatives.

The paper also gives another proof of Artin holomorphy and the Riemann hypothesis for finite-image representations over all number fields. The [Riemann–Roch paper](../Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/paper.pdf) uses the interpolation theorem to recover Artin zeros from lengths of cohomology groups.

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography. The build uses `glyphtounicode-cmr.tex` from the TeX Live `pdfx` package. From this manuscript directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:Artin-holomorphy-and-positive-interpolation-December-25-2026,
  author = {{OpenAI}},
  title = {{Artin holomorphy and positive interpolation}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/paper.pdf}{OAI:Artin-holomorphy-and-positive-interpolation-December-25-2026}},
  year = {2026}
}
```
