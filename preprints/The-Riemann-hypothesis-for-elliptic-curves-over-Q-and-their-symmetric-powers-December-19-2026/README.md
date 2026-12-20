# [The Riemann hypothesis for elliptic curves over ℚ and their symmetric powers](paper.pdf)

OpenAI · December 19, 2026 edition · [The Birch and Swinnerton-Dyer rank conjecture and Tate–Shafarevich groups](../../CONTENTS.md#family-386)

For every elliptic curve <i>E</i> over ℚ and every integer $`m\ge1`$, we prove that all zeros of the completed <i>L</i>-function of $`\mathop{\mathrm{Sym}}\nolimits ^m E`$ have real part $`(m+1)/2`$. We develop an arithmetic analogue of the intersection theory of Frobenius graphs over finite fields. A global height inequality gives a lower bound for an arithmetic degree, while local intersection estimates at the primes give an upper bound for the same degree. Comparing these bounds yields enough cancellation in weighted sums of Frobenius traces to rule out zeros off the critical line.

The papers on [Tate–Shafarevich groups](../Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/paper.pdf) and [the Birch and Swinnerton-Dyer rank conjecture](../On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf) use estimates developed here. The [paper on the Tate conjecture for divisors](../The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/paper.pdf) treats global function fields.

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
@misc{OAI:The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026,
  author = {{OpenAI}},
  title = {{The Riemann hypothesis for elliptic curves over $\mathbb Q$ and their symmetric powers}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf}{OAI:The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026}},
  year = {2026}
}
```
