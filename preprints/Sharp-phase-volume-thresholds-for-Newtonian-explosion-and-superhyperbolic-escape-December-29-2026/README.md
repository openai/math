# [Sharp phase-volume thresholds for Newtonian explosion and superhyperbolic escape](paper.pdf)

OpenAI · December 29, 2026 edition · [Newtonian explosions, computation and the semiclassical limit](../../CONTENTS.md#family-391) · Paper I of V

For six or more gravitating bodies, noncollision singularities occur on a set of positive phase volume for every choice of positive masses, in the plane and in space. The diameter tends to infinity in finite time. This disproves Simon's conjecture of almost-everywhere global existence. Up to five bodies the conjecture holds. Complete motions with superlinear escape have positive volume starting at five bodies. With at most four, almost surely each body's mean velocity converges. We determine the joint support of lifetimes and growth rates at both ends, even at fixed energy and angular momentum. The construction carries positive flux through infinitely many encounters of a traveling binary. It uses two companion theorems and depends on four computer checks in the three-body proof.

Theorem 1.1 gives the body-count thresholds. Theorems A and B describe the possible lifetimes and rates of growth at both ends of an orbit. The universal exclusions are independent of the construction. For the latter, the local inputs come from [Paper II](../Symplectic-approximation-and-scattering-in-the-Newtonian-three-body-problem-December-29-2026/paper.pdf) and [Paper III](../Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/paper.pdf). [Paper IV](../Universal-computation-and-algorithmic-randomness-in-Newtonian-gravity-December-29-2026/paper.pdf) uses the construction to give an output law for computation, and [Paper V](../Newtonian-explosions-and-superlinear-escape-in-the-semiclassical-limit-December-29-2026/paper.pdf) identifies the mass at infinity in the classical limit.

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography and figures. From this directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:Sharp-phase-volume-thresholds-for-Newtonian-explosion-and-superhyperbolic-escape-December-29-2026,
  author = {{OpenAI}},
  title = {{Sharp phase-volume thresholds for Newtonian explosion and superhyperbolic escape}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/Sharp-phase-volume-thresholds-for-Newtonian-explosion-and-superhyperbolic-escape-December-29-2026/paper.pdf}{OAI:Sharp-phase-volume-thresholds-for-Newtonian-explosion-and-superhyperbolic-escape-December-29-2026}},
  year = {2026}
}
```
