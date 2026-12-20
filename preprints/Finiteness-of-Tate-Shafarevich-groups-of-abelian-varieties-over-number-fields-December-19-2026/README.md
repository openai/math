# [Finiteness of Tate–Shafarevich groups of abelian varieties over number fields](paper.pdf)

OpenAI · December 19, 2026 edition · [The Birch and Swinnerton-Dyer rank conjecture and Tate–Shafarevich groups](../../CONTENTS.md#family-386)

For every abelian variety over a number field, the Tate–Shafarevich group is finite. Finite descent gives finiteness for classes of bounded order. To bound the orders themselves, the paper compares filtrations attached to multiples of a single class.

The proof uses arithmetic lattice estimates from the [symmetric powers paper](../The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf) and the [extended Riemann hypothesis for Dedekind zeta functions](../The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf). The [Tate conjecture paper](../The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/paper.pdf) proves finiteness over global function fields. The [rank conjecture paper](../On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf) applies the estimates developed here to elliptic curves over ℚ.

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
@misc{OAI:Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026,
  author = {{OpenAI}},
  title = {{Finiteness of Tate--Shafarevich groups of abelian varieties over number fields}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/paper.pdf}{OAI:Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026}},
  year = {2026}
}
```
