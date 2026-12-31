# [Robust blowup in unforced 3D Navier–Stokes IV: Stability of a self-sustaining cascade](paper.pdf)

OpenAI · December 28, 2026 edition · [Robust blowup in unforced 3D Navier–Stokes](../../CONTENTS.md#family-388)

We prove stable finite-time breakdown for unforced three-dimensional Navier–Stokes flow at every positive viscosity. There are open balls of initial velocities in $`H^3`$, $`L^\infty`$ and $`L^3`$ about the same smooth, compactly supported velocity. The first singularity occurs at a single point. Its time and location depend Hölder continuously on the data. Pressure feedback stabilizes successive transfers to smaller scales.

The [diagram on page 9](paper.pdf#page=9) connects the estimates of [Paper I](../Robust-blowup-in-unforced-3D-Navier-Stokes-I-Vorticity-preparation-by-potential-flows-December-28-2026/paper.pdf), [Paper II](../Robust-blowup-in-unforced-3D-Navier-Stokes-II-Harmonic-fields-generated-by-vortex-layers-December-28-2026/paper.pdf) and [Paper III](../Robust-blowup-in-unforced-3D-Navier-Stokes-III-Pressure-feedback-in-a-viscous-shear-flow-December-28-2026/paper.pdf) to the blowup proof. [Paper V](../Robust-blowup-in-unforced-3D-Navier-Stokes-V-Returning-profiles-and-control-across-viscosities-December-28-2026/paper.pdf) studies the motion observed near the singularity.

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography and figures. From this directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:Robust-blowup-in-unforced-3D-Navier-Stokes-IV-Stability-of-a-self-sustaining-cascade-December-28-2026,
  author = {{OpenAI}},
  title = {{Robust blowup in unforced 3D Navier--Stokes IV: Stability of a self-sustaining cascade}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/Robust-blowup-in-unforced-3D-Navier-Stokes-IV-Stability-of-a-self-sustaining-cascade-December-28-2026/paper.pdf}{OAI:Robust-blowup-in-unforced-3D-Navier-Stokes-IV-Stability-of-a-self-sustaining-cascade-December-28-2026}},
  year = {2026}
}
```
