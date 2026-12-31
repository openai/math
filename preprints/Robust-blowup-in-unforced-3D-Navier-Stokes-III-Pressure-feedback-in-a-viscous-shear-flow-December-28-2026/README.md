# [Robust blowup in unforced 3D Navier–Stokes III: Pressure feedback in a viscous shear flow](paper.pdf)

OpenAI · December 28, 2026 edition · [Robust blowup in unforced 3D Navier–Stokes](../../CONTENTS.md#family-388)

We use unstable shears to suppress disturbances in the velocity transmitted to a smaller region. We study a modified viscous vorticity equation on the three-torus with a prescribed incident velocity and a truncated Biot–Savart law. One initial state nearly cancels a class of small harmonic perturbations in every time integral of the transmitted velocity coefficients. Varying the initial vorticity gives exact local control of finitely many velocity and strain measurements. We give conditions on the earlier viscous preparation of the layer that preserve the pressure response.

[Paper II](../Robust-blowup-in-unforced-3D-Navier-Stokes-II-Harmonic-fields-generated-by-vortex-layers-December-28-2026/paper.pdf) constructs the transmitted fields. [Paper IV](../Robust-blowup-in-unforced-3D-Navier-Stokes-IV-Stability-of-a-self-sustaining-cascade-December-28-2026/paper.pdf) realizes the feedback in a single unforced flow.

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography and figures. From this directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:Robust-blowup-in-unforced-3D-Navier-Stokes-III-Pressure-feedback-in-a-viscous-shear-flow-December-28-2026,
  author = {{OpenAI}},
  title = {{Robust blowup in unforced 3D Navier--Stokes III: Pressure feedback in a viscous shear flow}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/Robust-blowup-in-unforced-3D-Navier-Stokes-III-Pressure-feedback-in-a-viscous-shear-flow-December-28-2026/paper.pdf}{OAI:Robust-blowup-in-unforced-3D-Navier-Stokes-III-Pressure-feedback-in-a-viscous-shear-flow-December-28-2026}},
  year = {2026}
}
```
