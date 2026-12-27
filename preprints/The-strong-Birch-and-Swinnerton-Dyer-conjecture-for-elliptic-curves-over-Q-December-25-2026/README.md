# [The strong Birch and Swinnerton-Dyer conjecture for elliptic curves over ℚ](paper.pdf)

OpenAI · December 25, 2026 edition · [The Birch and Swinnerton-Dyer conjecture for abelian varieties over number fields](../../CONTENTS.md#family-387)

The Birch and Swinnerton-Dyer leading coefficient formula holds for every elliptic curve over ℚ. For example, take the rank-two curve $E$ of conductor 389 and its twists $F_0,F_1$ by $-2,-1$, of ranks zero and one. In $L(E,s)L(F_0,s)/L(F_1,s)^2$ the zeros cancel at $1$ by the [rank theorem](../On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf). Knowing the central value of this quotient and the coefficients for the two twists recovers $L''(E,1)/2$.

The paper determines the quotient from exact samples at higher integers. At the center it evaluates the same quantity as the ratio of the [arithmetic volumes](../Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026/paper.pdf) of $E\times F_0$ and $F_1^2$. Comparison with curves having complex multiplication supplies the two twist coefficients in the example.

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography. The build uses `glyphtounicode-cmr.tex` from the TeX Live `pdfx` package. From this manuscript directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026,
  author = {{OpenAI}},
  title = {{The strong Birch and Swinnerton-Dyer conjecture for elliptic curves over $\mathbb{Q}$}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026/paper.pdf}{OAI:The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026}},
  year = {2026}
}
```
