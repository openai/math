# [Tidal observation and steering in the Newtonian N-body problem](paper.pdf)

OpenAI · December 29, 2026 edition · [Newtonian explosions, computation and the semiclassical limit](../../CONTENTS.md#family-391) · Paper III of V

Under separation and orientation hypotheses, a close Newtonian triple can recover the mass ratios and relative motions of distant bodies from their tide, up to rotation and similarity. The encounter can use these measurements to permute cells of a small section box. Both the error and the flux lost in the permutation on each regular joint level of energy and angular momentum can be smaller than any prescribed inverse power of the separation. We estimate the phase volume available for prescribing the binary orbit shape and the relative speed and longitude of escape. The results hold for arbitrary positive masses in the plane and in space.

Theorem 2.1 recovers exterior motion from its tidal field. Theorem 3.2 uses this information and the scattering theorem of [Paper II](../Symplectic-approximation-and-scattering-in-the-Newtonian-three-body-problem-December-29-2026/paper.pdf) to steer a close encounter. [Paper I](../Sharp-phase-volume-thresholds-for-Newtonian-explosion-and-superhyperbolic-escape-December-29-2026/paper.pdf) assembles the encounters into trajectories of positive phase volume. [Paper IV](../Universal-computation-and-algorithmic-randomness-in-Newtonian-gravity-December-29-2026/paper.pdf) and [Paper V](../Newtonian-explosions-and-superlinear-escape-in-the-semiclassical-limit-December-29-2026/paper.pdf) develop the computational and quantum consequences.

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography and figures. From this directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026,
  author = {{OpenAI}},
  title = {{Tidal observation and steering in the Newtonian N-body problem}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/paper.pdf}{OAI:Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026}},
  year = {2026}
}
```
