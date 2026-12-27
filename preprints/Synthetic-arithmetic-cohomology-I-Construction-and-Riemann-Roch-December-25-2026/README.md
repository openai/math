# [Synthetic arithmetic cohomology I. Construction and Riemann–Roch](paper.pdf)

OpenAI · December 25, 2026 edition · [The Birch and Swinnerton-Dyer conjecture for abelian varieties over number fields](../../CONTENTS.md#family-387)

On two arithmetic axes, the Euler characteristic of the section complex is the product of the adjusted pole widths minus a sum of squares indexed by Artin zeros. When one width is zero, only $H^1$ can contribute, so its length equals that sum. The paper specifies test divisors without knowing the zeros in advance and shows how their cohomology recovers each zero and its multiplicity.

The proof uses [positive interpolation at Artin zeros](../Artin-holomorphy-and-positive-interpolation-December-25-2026/paper.pdf). In the [Galois comparison](../Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/paper.pdf), sections with finite coefficients recover the maps from global to local Galois cohomology.

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography. The build uses `glyphtounicode-cmr.tex` from the TeX Live `pdfx` package. From this manuscript directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026,
  author = {{OpenAI}},
  title = {{Synthetic arithmetic cohomology I. Construction and Riemann--Roch}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/paper.pdf}{OAI:Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026}},
  year = {2026}
}
```
