# [Synthetic arithmetic cohomology IV. L-functions of abelian varieties](paper.pdf)

OpenAI · December 25, 2026 edition · [The Birch and Swinnerton-Dyer conjecture for abelian varieties over number fields](../../CONTENTS.md#family-387)

For every abelian variety over a number field, the paper continues the Euler product to the center. On each branch constructed there, the order of vanishing at $1$ equals the Mordell–Weil rank, and the absolute value of the leading coefficient is given by the Birch and Swinnerton-Dyer formula.

A [relative volume comparison](../Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026/paper.pdf) alone leaves a constant for each Galois orbit of simple geometric isogeny classes. Knowing every elliptic coefficient, for example, would leave the constant for an absolutely simple surface undetermined. A single isomorphism in synthetic arithmetic cohomology realizes the Lie coordinates at all places. The product formula applied to its determinant shows that each constant is zero. The [general BSD paper](../The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/paper.pdf) constructs a single-valued continuation from $\Re s>1$ with positive leading coefficient.

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography. The build uses `glyphtounicode-cmr.tex` from the TeX Live `pdfx` package. From this manuscript directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:Synthetic-arithmetic-cohomology-IV-L-functions-of-abelian-varieties-December-25-2026,
  author = {{OpenAI}},
  title = {{Synthetic arithmetic cohomology IV. $L$-functions of abelian varieties}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/Synthetic-arithmetic-cohomology-IV-L-functions-of-abelian-varieties-December-25-2026/paper.pdf}{OAI:Synthetic-arithmetic-cohomology-IV-L-functions-of-abelian-varieties-December-25-2026}},
  year = {2026}
}
```
