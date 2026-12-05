# [The connected-sum monoid of smooth homotopy four-spheres](paper.pdf)

OpenAI · December 4, 2026 edition · [Exotic four-spheres and the smooth Poincaré conjecture](../../CONTENTS.md#family-381)

The monoid of oriented smooth homotopy four-spheres under connected sum contains a free cyclic submonoid and is not finitely generated. Using the [polynomial dependence of a monopole degree on multiplicities](../Polynomial-monopole-degrees-and-infinitely-many-exotic-four-spheres-December-4-2026/paper.pdf), the paper proves that the connected-sum powers of the [sphere with negative Yamabe invariant](../The-exact-Yamabe-invariant-of-an-exotic-four-sphere-December-4-2026/paper.pdf) are pairwise nondiffeomorphic.

For a second, infinite family, [Khovanov homology](../Exotic-four-spheres-detected-by-Khovanov-homology-December-4-2026/paper.pdf) and its [gluing formulas](../Gluing-sweep-operators-and-skein-width-in-dimension-four-December-4-2026/paper.pdf) distinguish any two finite sums that share no family member, provided at least one sum is nonempty. Repetitions within a sum are allowed. Both results distinguish the underlying smooth manifolds even after forgetting the orientations used to form the sums.

## Manuscript files

The [LaTeX source](build/main.tex) and [bibliography](build/M-bib.tex) are in the [build directory](build/). From this manuscript directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:The-connected-sum-monoid-of-smooth-homotopy-four-spheres-December-4-2026,
  author = {{OpenAI}},
  title = {{The connected-sum monoid of smooth homotopy four-spheres}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/The-connected-sum-monoid-of-smooth-homotopy-four-spheres-December-4-2026/paper.pdf}{OAI:The-connected-sum-monoid-of-smooth-homotopy-four-spheres-December-4-2026}},
  year = {2026}
}
```
