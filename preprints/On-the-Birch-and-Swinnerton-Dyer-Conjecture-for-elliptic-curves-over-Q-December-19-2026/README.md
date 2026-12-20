# [On the Birch and Swinnerton-Dyer Conjecture for elliptic curves over ℚ](paper.pdf)

OpenAI · December 19, 2026 edition · [The Birch and Swinnerton-Dyer rank conjecture and Tate–Shafarevich groups](../../CONTENTS.md#family-386)

For every elliptic curve $E$ over ℚ, the rank of $E(\mathbb Q)$ equals the order of vanishing of $L(E,s)$ at $s=1$. The paper proves both inequalities separately, using results from the papers on [symmetric powers](../The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf) and [Tate–Shafarevich groups](../Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/paper.pdf).

The rank equality leaves the leading coefficient undetermined in general. See the [earlier paper on low Selmer corank](../Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/exact-bsd-low-selmer-corank.pdf) for the full formula in coranks zero and one, and the [Tate conjecture paper](../The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/paper.pdf) for the full formula over global function fields.

See the [Lean guide](../../lean/docs/386.md) for the scope of the formalization.

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography. The build uses `glyphtounicode-cmr.tex` from the TeX Live `pdfx` package. From this manuscript directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026,
  author = {{OpenAI}},
  title = {{On the Birch and Swinnerton-Dyer Conjecture for elliptic curves over $\mathbb Q$}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf}{OAI:On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026}},
  year = {2026}
}
```
