# [The Tate conjecture for divisors in positive characteristic](paper.pdf)

OpenAI · December 19, 2026 edition · [The Birch and Swinnerton-Dyer rank conjecture and Tate–Shafarevich groups](../../CONTENTS.md#family-386)

The paper proves the Tate conjecture for divisors on smooth proper varieties of any dimension over finitely generated fields of positive characteristic. Over finite fields the result holds integrally at every prime other than the characteristic. For every abelian variety over a global function field, the paper deduces finiteness of the Tate–Shafarevich group and the full Birch and Swinnerton-Dyer formula.

The proof uses [arithmetic tensor geometry](../Arithmetic-tensor-geometry-December-11-2026/paper.pdf). A counterexample on a surface over a finite field would give an algorithm for exchanging two messages with less communication than a complexity lower bound allows.

See also the results on [finiteness over number fields](../Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/paper.pdf), [rank equality over ℚ](../On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf), and [zeros of symmetric power L-functions](../The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf).

See the [Lean guide](../../lean/docs/386.md) for the scope of the formalization.

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography. The six TikZ [figures](build/figures/) are separate source files. The build uses `glyphtounicode-cmr.tex` from the TeX Live `pdfx` package. From this manuscript directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026,
  author = {{OpenAI}},
  title = {{The Tate conjecture for divisors in positive characteristic}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/paper.pdf}{OAI:The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026}},
  year = {2026}
}
```
