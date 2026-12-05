# [Exotic four-spheres detected by Khovanov homology](paper.pdf)

OpenAI · December 4, 2026 edition · [Exotic four-spheres and the smooth Poincaré conjecture](../../CONTENTS.md#family-381)

The paper constructs smooth homotopy four-spheres that disprove the smooth four-dimensional Poincaré conjecture. In each example, consider the surface formed by $`j`$ pairs of parallel copies of a fixed torus, with opposite orientations in each pair. As $`j`$ ranges over the nonnegative integers, these surfaces represent linearly independent classes in the rational skein lasagna module. On the standard sphere, the empty surface spans this module.

Using the [gluing theory for framed Khovanov homology](../Gluing-sweep-operators-and-skein-width-in-dimension-four-December-4-2026/paper.pdf), the paper shows that every handle decomposition of each example requires both one- and three-handles. Removing an open coordinate ball gives an exotic compact four-ball that cannot embed smoothly in the standard four-sphere. Both obstructions persist under connected sum with any smooth homotopy four-sphere.

## Manuscript files

The [LaTeX source](build/main.tex) and [bibliography](build/X-bib.tex) are in the [build directory](build/). From this manuscript directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:Exotic-four-spheres-detected-by-Khovanov-homology-December-4-2026,
  author = {{OpenAI}},
  title = {{Exotic four-spheres detected by Khovanov homology}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/Exotic-four-spheres-detected-by-Khovanov-homology-December-4-2026/paper.pdf}{OAI:Exotic-four-spheres-detected-by-Khovanov-homology-December-4-2026}},
  year = {2026}
}
```
