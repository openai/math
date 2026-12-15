# [Beal’s conjecture and primes of order three](paper.pdf)

OpenAI · December 14, 2026 edition · [Beal’s conjecture and powerful progressions](../../CONTENTS.md#family-385)

Theorem 1.1 proves Beal’s conjecture. Equal exponents give Fermat’s Last Theorem. The paper also solves the Nagell–Ljunggren equation in positive integers and the signed Catalan equation over the rationals.

The height bounds use [absolute spectral height inequalities](../Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf) and the [product formula for measurements on frequency intervals](../The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/paper.pdf). The proof of Beal’s conjecture is independent of the enumeration of powerful pairs.

The [Lean guide](../../lean/docs/385.md) links the statements and proofs of Beal’s conjecture and Fermat’s Last Theorem. The [computational supplement](verification/README.md) reproduces the finite searches in Sections 2 and 7 and includes independent checks for the bounded two-cube case.

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography. From this manuscript directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:Beals-conjecture-and-primes-of-order-three-December-14-2026,
  author = {{OpenAI}},
  title = {{Beal's conjecture and primes of order three}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/paper.pdf}{OAI:Beals-conjecture-and-primes-of-order-three-December-14-2026}},
  year = {2026}
}
```
