# [Vacuum gravitational collapse IV: Stabilization by focused gravitational waves](paper.pdf)

OpenAI · December 30, 2026 edition · [Failure of weak and strong cosmic censorship in vacuum](../../CONTENTS.md#family-390)

We use focused gravitational waves to stabilize vacuum collapse, a step in constructing an open set of counterexamples to cosmic censorship. In the discretely self-similar spacetimes we construct, the linearized evolution in the collapsing region decays exponentially at fixed incoming profile and frame rates. The loss of one derivative is independent of the number of echoes. In the expanding region we can prescribe the quadratic return on any finite number of neutral modes. For each <i>m</i> ≥ 1 we thus obtain one interior with exactly 2<i>m</i> nearby nonisometric exteriors periodic under the same echo, all attracting small perturbations at fixed inflow.

[Paper III](../Vacuum-gravitational-collapse-III-Vacuum-waves-and-the-focusing-of-light-December-30-2026/paper.pdf) constructs the focusing waves. [Paper I](../Vacuum-gravitational-collapse-I-Failure-of-weak-and-strong-cosmic-censorship-in-vacuum-December-30-2026/paper.pdf) and [Paper V](../Vacuum-gravitational-collapse-V-Stable-attractors-and-curvature-growth-in-vacuum-collapse-December-30-2026/paper.pdf) show how the waves needed to sustain collapse can be regenerated in the free evolution.

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography and figures. From this directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:Vacuum-gravitational-collapse-IV-Stabilization-by-focused-gravitational-waves-December-30-2026,
  author = {{OpenAI}},
  title = {{Vacuum gravitational collapse IV: Stabilization by focused gravitational waves}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/Vacuum-gravitational-collapse-IV-Stabilization-by-focused-gravitational-waves-December-30-2026/paper.pdf}{OAI:Vacuum-gravitational-collapse-IV-Stabilization-by-focused-gravitational-waves-December-30-2026}},
  year = {2026}
}
```
