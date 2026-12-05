# [Gluing, sweep operators and skein width in dimension four](paper.pdf)

OpenAI · December 4, 2026 edition · [Exotic four-spheres and the smooth Poincaré conjecture](../../CONTENTS.md#family-381)

The paper develops gluing formulas for framed Khovanov homology. Sweeping curves through links on a cut gives operators that help distinguish surface classes in a skein lasagna module. For a compact connected oriented four-manifold with nonempty boundary, fillings of bounded skein width span a finite-dimensional subspace in bidegree $`(0,0)`$ of the unlifted evaluation.

A surgery calculation shows that if a homotopy four-sphere admits a handle decomposition without one-handles, the empty surface spans the cohomology of the unlifted evaluation of its puncture at the empty link. The [companion paper on exotic four-spheres](../Exotic-four-spheres-detected-by-Khovanov-homology-December-4-2026/paper.pdf) uses this obstruction to show that every handle decomposition of its examples requires both one- and three-handles.

## Manuscript files

The [LaTeX source](build/main.tex) and [bibliography](build/F-bib.tex) are in the [build directory](build/). From this manuscript directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:Gluing-sweep-operators-and-skein-width-in-dimension-four-December-4-2026,
  author = {{OpenAI}},
  title = {{Gluing, sweep operators and skein width in dimension four}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/Gluing-sweep-operators-and-skein-width-in-dimension-four-December-4-2026/paper.pdf}{OAI:Gluing-sweep-operators-and-skein-width-in-dimension-four-December-4-2026}},
  year = {2026}
}
```
