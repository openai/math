# [Newtonian explosions and superlinear escape in the semiclassical limit](paper.pdf)

OpenAI · December 29, 2026 edition · [Newtonian explosions, computation and the semiclassical limit](../../CONTENTS.md#family-391) · Paper V of V

For Newtonian ensembles with zero collision probability, the semiclassical mass at infinity in both position and momentum equals the probability of explosion by the observation time. With position divided by elapsed time, the minimum mass at joint infinity over all diverging time scales also counts complete orbits of superlinear growth. In both the plane and space, the positive-volume thresholds are six bodies for explosion and five for superlinear escape. For six equal masses, take pure product states with a standard Gaussian classical limit. At every fixed positive time the entanglement entropy across every particle bipartition diverges as ℏ → 0. Each bounded rational detector window has a computable limiting probability at time one. Choosing window sizes to recover survival to arbitrary accuracy is equivalent to solving the halting problem.

Theorems 1.1 and 1.2 give the propagation laws independently of the orbit construction. The Newtonian applications use [Paper I](../Sharp-phase-volume-thresholds-for-Newtonian-explosion-and-superhyperbolic-escape-December-29-2026/paper.pdf) and [Paper IV](../Universal-computation-and-algorithmic-randomness-in-Newtonian-gravity-December-29-2026/paper.pdf), whose constructions rely on [Paper II](../Symplectic-approximation-and-scattering-in-the-Newtonian-three-body-problem-December-29-2026/paper.pdf) and [Paper III](../Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/paper.pdf). Theorem 12.3 treats particle entanglement. Theorem 13.1 identifies the information needed to choose a detector size after the semiclassical limit.

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography and figures. From this directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:Newtonian-explosions-and-superlinear-escape-in-the-semiclassical-limit-December-29-2026,
  author = {{OpenAI}},
  title = {{Newtonian explosions and superlinear escape in the semiclassical limit}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/Newtonian-explosions-and-superlinear-escape-in-the-semiclassical-limit-December-29-2026/paper.pdf}{OAI:Newtonian-explosions-and-superlinear-escape-in-the-semiclassical-limit-December-29-2026}},
  year = {2026}
}
```
