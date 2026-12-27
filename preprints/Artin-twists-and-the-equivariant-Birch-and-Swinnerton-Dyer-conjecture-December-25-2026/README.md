# [Artin twists and the equivariant Birch and Swinnerton-Dyer conjecture](paper.pdf)

OpenAI · December 25, 2026 edition · [The Birch and Swinnerton-Dyer conjecture for abelian varieties over number fields](../../CONTENTS.md#family-387)

For an abelian variety over a number field and a finite Galois extension, the order at $1$ of each irreducible Artin twist equals the multiplicity of the representation in the complexified Mordell–Weil group over the extension. The paper computes the modulus of the leading coefficient. For rational-valued characters, the [BSD formula over intermediate fields](../The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/paper.pdf) gives the coefficient itself. A general arithmetic formula for the phase and the integral equivariant Tamagawa number conjecture remain open.

The quintic example returns to the [rank-one twist $F_1$](../The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026/paper.pdf). For the extension $\mathbb Q(\zeta_{11})^+/\mathbb Q$, the trace equation with target $(13,33)$ on $F_1$ has solutions everywhere locally. Its class has order five in the Tate–Shafarevich group of the trace kernel, so the equation has no rational solution. For the four nontrivial characters of the extension, height pairings and Gauss sums determine the phases of the derivatives.

Section 17 combines [values at higher integers](../The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026/paper.pdf) with leading coefficients at highly ramified characters to prove Kato’s cyclotomic main conjecture for elliptic curves over ℚ at height-one primes away from two.

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography. The build uses `glyphtounicode-cmr.tex` from the TeX Live `pdfx` package. From this manuscript directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026,
  author = {{OpenAI}},
  title = {{Artin twists and the equivariant Birch and Swinnerton-Dyer conjecture}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026/paper.pdf}{OAI:Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026}},
  year = {2026}
}
```
