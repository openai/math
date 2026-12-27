# [The Birch and Swinnerton-Dyer conjecture for abelian varieties over number fields](paper.pdf)

OpenAI · December 25, 2026 edition · [The Birch and Swinnerton-Dyer conjecture for abelian varieties over number fields](../../CONTENTS.md#family-387)

For every abelian variety $A$ over a number field $K$, the order of $L(A/K,s)$ at $1$ equals the rank $r$ of $A(K)$, and $L^{(r)}(A/K,1)/r!$ is given by the Birch and Swinnerton-Dyer formula. Theorem 1.1 gives a single-valued holomorphic, nowhere vanishing continuation of $L(A/K,s)/(s-1)^r$ to the union of $\Re s>1$ with a disk about $1$. Global meromorphic continuation and the functional equation remain open in general.

The [volume calculation](../Synthetic-arithmetic-cohomology-IV-L-functions-of-abelian-varieties-December-25-2026/paper.pdf) supplies the order and the absolute value. Cancellation in sums of Frobenius traces gives a holomorphic Euler logarithm, real on $(1,\infty)$, which fixes the sign. The proof uses the earlier [finiteness theorem for the Tate–Shafarevich group](../Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/paper.pdf).

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography. The build uses `glyphtounicode-cmr.tex` from the TeX Live `pdfx` package. From this manuscript directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026,
  author = {{OpenAI}},
  title = {{The Birch and Swinnerton-Dyer conjecture for abelian varieties over number fields}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/paper.pdf}{OAI:The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026}},
  year = {2026}
}
```
