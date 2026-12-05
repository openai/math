# [A smoothly knotted two-sphere with infinite cyclic knot group](paper.pdf)

OpenAI · December 4, 2026 edition · [Exotic four-spheres and the smooth Poincaré conjecture](../../CONTENTS.md#family-381)

The paper constructs a smooth two-sphere in the standard $`S^4`$ whose knot group is infinite cyclic. It is topologically isotopic to the equator and bounds no smoothly embedded three-ball, disproving the smooth unknotting conjecture for two-knots.

Surgery on the sphere gives an exotic $`S^1 \times S^3`$ that cannot be obtained by taking the connected sum of the standard product with any smooth homotopy four-sphere. The universal cover of the open knot complement is an exotic $`\mathbb{R}^4`$. The proof uses [gluing formulas](../Gluing-sweep-operators-and-skein-width-in-dimension-four-December-4-2026/paper.pdf) and [annular Khovanov homology](../Exotic-four-spheres-detected-by-Khovanov-homology-December-4-2026/paper.pdf) to distinguish lifts of a framed torus in finite cyclic covers of the surgery manifold.

## Manuscript files

The [LaTeX source](build/main.tex) and [bibliography](build/K-bib.tex) are in the [build directory](build/). From this manuscript directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:A-smoothly-knotted-two-sphere-with-infinite-cyclic-knot-group-December-4-2026,
  author = {{OpenAI}},
  title = {{A smoothly knotted two-sphere with infinite cyclic knot group}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/A-smoothly-knotted-two-sphere-with-infinite-cyclic-knot-group-December-4-2026/paper.pdf}{OAI:A-smoothly-knotted-two-sphere-with-infinite-cyclic-knot-group-December-4-2026}},
  year = {2026}
}
```
