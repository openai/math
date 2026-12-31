# [Robust blowup in unforced 3D Navier–Stokes V: Returning profiles and control across viscosities](paper.pdf)

OpenAI · December 28, 2026 edition · [Robust blowup in unforced 3D Navier–Stokes](../../CONTENTS.md#family-388)

We construct infinitely many stable blowup profiles that repeat up to rotation in rescaled variables. At viscosity one, we can assign global regularity or any of these profiles to finitely many prescribed positive multiples of one smooth, compactly supported initial velocity. At each blowup we can specify the time, point, phase and orientation exactly. Nearby initial velocities preserve the outcomes and profile classes while these coordinates vary. After a sufficiently small late kick the flow resumes tracking the same class. We also prove a separate theorem on preparing regular states across viscosities and determine the homotopy type of the common basin.

The [guide on page 9](paper.pdf#page=9) links to the main results. The construction of stable returning profiles uses [Paper IV](../Robust-blowup-in-unforced-3D-Navier-Stokes-IV-Stability-of-a-self-sustaining-cascade-December-28-2026/paper.pdf). The preparation theorem across viscosities is independent of the cascade.

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography and figures. From this directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:Robust-blowup-in-unforced-3D-Navier-Stokes-V-Returning-profiles-and-control-across-viscosities-December-28-2026,
  author = {{OpenAI}},
  title = {{Robust blowup in unforced 3D Navier--Stokes V: Returning profiles and control across viscosities}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/Robust-blowup-in-unforced-3D-Navier-Stokes-V-Returning-profiles-and-control-across-viscosities-December-28-2026/paper.pdf}{OAI:Robust-blowup-in-unforced-3D-Navier-Stokes-V-Returning-profiles-and-control-across-viscosities-December-28-2026}},
  year = {2026}
}
```
