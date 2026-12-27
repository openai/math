# [Synthetic arithmetic cohomology III. Periods, heights and regulators](paper.pdf)

OpenAI · December 25, 2026 edition · [The Birch and Swinnerton-Dyer conjecture for abelian varieties over number fields](../../CONTENTS.md#family-387)

For the rank-two elliptic curve $E$ of conductor 389, take its rank-zero twist $E_0$ by $-2$ and its rank-one twist $E_1$ by $-1$. The surfaces $E\times E_0$ and $E_1^2$ are geometrically isomorphic, yet every homomorphism between them over ℚ is zero. The paper compares their arithmetic volumes, the leading coefficients predicted by the Birch and Swinnerton-Dyer conjecture.

It expresses the ratio of these volumes by a determinant formula for any two geometrically isogenous abelian varieties over ℚ with the same rational rank. On an extension of each variety by a split torus, integrating along loops and paths to rational points gives a matrix that records both periods and heights. The same loops and paths give a rational basis for computing integral [Selmer determinants](../Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/paper.pdf). The [elliptic BSD paper](../The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026/paper.pdf) identifies the volume ratio for the two surfaces with the central value of a quotient of *L*-functions.

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography. The build uses `glyphtounicode-cmr.tex` from the TeX Live `pdfx` package. From this manuscript directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026,
  author = {{OpenAI}},
  title = {{Synthetic arithmetic cohomology III. Periods, heights and regulators}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026/paper.pdf}{OAI:Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026}},
  year = {2026}
}
```
