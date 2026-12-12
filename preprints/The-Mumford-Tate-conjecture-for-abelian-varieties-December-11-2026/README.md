# [The Mumford–Tate conjecture for abelian varieties](paper.pdf)

OpenAI · December 11, 2026 edition · [Arithmetic tensor geometry, periods and transcendence](../../CONTENTS.md#family-382)

For an abelian variety over a number field, the connected ℓ-adic monodromy group equals the Mumford–Tate group after extension of scalars to ℚ<sub>ℓ</sub> for every prime ℓ. The proof uses interpolation at Hecke points. The paper also treats 1-motives over finitely generated subfields of the complex numbers.

The [orbit estimate for periods](../Monodromy-and-algebraic-relations-among-periods-December-11-2026/paper.pdf) is applied to a tuple of matrix units.

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography. From this manuscript directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:The-Mumford-Tate-conjecture-for-abelian-varieties-December-11-2026,
  author = {{OpenAI}},
  title = {{The Mumford--Tate conjecture for abelian varieties}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/The-Mumford-Tate-conjecture-for-abelian-varieties-December-11-2026/paper.pdf}{OAI:The-Mumford-Tate-conjecture-for-abelian-varieties-December-11-2026}},
  year = {2026}
}
```
