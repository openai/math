# [Synthetic arithmetic cohomology II. Comparison to Galois cohomology](paper.pdf)

OpenAI · December 25, 2026 edition · [The Birch and Swinnerton-Dyer conjecture for abelian varieties over number fields](../../CONTENTS.md#family-387)

A finite test can certify that specified points on an abelian variety $A$ over a number field $k$ span $A(k)\otimes_{\mathbb Z}\mathbb Q$. At each level $p^m$, take the Selmer group modulo the Kummer classes of those points. Equality of the orders of these quotients at two consecutive levels certifies spanning. [Finiteness of the Tate–Shafarevich group](../Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/paper.pdf) guarantees that a spanning list eventually passes the test.

The paper recovers Galois localization diagrams up to derived isomorphism by Laurent expansion of [arithmetic sections](../Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/paper.pdf). The comparison uses auxiliary finite coefficients and one cyclotomic layer per coefficient prime. The Selmer comparison identifies the images of individual point classes. The [period and height paper](../Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026/paper.pdf) uses the integral comparison to compute regulators.

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography. The build uses `glyphtounicode-cmr.tex` from the TeX Live `pdfx` package. From this manuscript directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026,
  author = {{OpenAI}},
  title = {{Synthetic arithmetic cohomology II. Comparison to Galois cohomology}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/paper.pdf}{OAI:Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026}},
  year = {2026}
}
```
