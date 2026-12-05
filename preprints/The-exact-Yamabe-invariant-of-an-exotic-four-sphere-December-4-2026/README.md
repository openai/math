# [The exact Yamabe invariant of an exotic four-sphere](paper.pdf)

OpenAI · December 4, 2026 edition · [Exotic four-spheres and the smooth Poincaré conjecture](../../CONTENTS.md#family-381)

The paper constructs a smooth homotopy four-sphere with Yamabe invariant $`-8\sqrt{2}\,\pi`$. The standard four-sphere has positive Yamabe invariant, so the example disproves the smooth four-dimensional Poincaré conjecture.

Every conformal class on the example has Yamabe constant strictly below $`-8\sqrt{2}\,\pi`$. A nonabelian monopole count and a holonomy argument give the strict bound. A sequence of metrics built using a complete Kähler–Einstein metric on an open surface shows that the constants approach the bound. The [companion paper on monopole degrees](../Polynomial-monopole-degrees-and-infinitely-many-exotic-four-spheres-December-4-2026/paper.pdf) uses the same count to distinguish infinitely many smoothings.

## Manuscript files

The [LaTeX source](build/main.tex) and [bibliography](build/E-bib.tex) are in the [build directory](build/). From this manuscript directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:The-exact-Yamabe-invariant-of-an-exotic-four-sphere-December-4-2026,
  author = {{OpenAI}},
  title = {{The exact Yamabe invariant of an exotic four-sphere}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/The-exact-Yamabe-invariant-of-an-exotic-four-sphere-December-4-2026/paper.pdf}{OAI:The-exact-Yamabe-invariant-of-an-exotic-four-sphere-December-4-2026}},
  year = {2026}
}
```
