# [Robust blowup in unforced 3D Navier–Stokes I: Vorticity preparation by potential flows](paper.pdf)

OpenAI · December 28, 2026 edition · [Robust blowup in unforced 3D Navier–Stokes](../../CONTENTS.md#family-388)

We show how a prescribed flow that retraces its own particle trajectories can amplify vorticity. Diffusion prevents the return motion from undoing the gain. For a bounded family of smooth solenoidal velocity targets supported in a ball, we construct one such motion, irrotational there. We choose an arbitrarily small initial velocity for each target. The velocity at the end of the motion approximates the target uniformly over a compact interval of positive viscosities.

In the cascade leading to stable blowup, each region must prepare vorticity for the next. In a local viscous model we bound the cost of preparing a vortex layer and estimate its response to disturbances in individual frequency bands. We also show how to store measurements for later use in a model allowing vorticity to be trimmed and reweighted.

[Paper II](../Robust-blowup-in-unforced-3D-Navier-Stokes-II-Harmonic-fields-generated-by-vortex-layers-December-28-2026/paper.pdf) shows how vortex layers generate the potential fields used here. [Paper IV](../Robust-blowup-in-unforced-3D-Navier-Stokes-IV-Stability-of-a-self-sustaining-cascade-December-28-2026/paper.pdf) uses both constructions to sustain an unforced flow across scales.

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography and figures. From this directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:Robust-blowup-in-unforced-3D-Navier-Stokes-I-Vorticity-preparation-by-potential-flows-December-28-2026,
  author = {{OpenAI}},
  title = {{Robust blowup in unforced 3D Navier--Stokes I: Vorticity preparation by potential flows}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/Robust-blowup-in-unforced-3D-Navier-Stokes-I-Vorticity-preparation-by-potential-flows-December-28-2026/paper.pdf}{OAI:Robust-blowup-in-unforced-3D-Navier-Stokes-I-Vorticity-preparation-by-potential-flows-December-28-2026}},
  year = {2026}
}
```
