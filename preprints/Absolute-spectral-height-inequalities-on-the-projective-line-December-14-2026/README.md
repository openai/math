# [Absolute spectral height inequalities on the projective line](paper.pdf)

OpenAI · December 14, 2026 edition · [Beal’s conjecture and powerful progressions](../../CONTENTS.md#family-385)

The paper bounds how closely algebraic points on the projective line can approach rational targets at several finite places. Theorem 2.1 gives a bound under a balance condition with no error depending on the degrees of the points. Theorem 3.3 removes the condition for nonrational points.

The proof uses the [product formula for measurements on frequency intervals](../The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/paper.pdf). For the application to two covers of the projective line, see Sections 3 and 4 of [Beal’s conjecture and primes of order three](../Beals-conjecture-and-primes-of-order-three-December-14-2026/paper.pdf).

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography. From this manuscript directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026,
  author = {{OpenAI}},
  title = {{Absolute spectral height inequalities on the projective line}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf}{OAI:Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026}},
  year = {2026}
}
```
