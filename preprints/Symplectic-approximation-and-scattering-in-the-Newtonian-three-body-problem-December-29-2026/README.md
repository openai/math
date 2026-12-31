# [Symplectic approximation and scattering in the Newtonian three-body problem](paper.pdf)

OpenAI · December 29, 2026 edition · [Newtonian explosions, computation and the semiclassical limit](../../CONTENTS.md#family-391) · Paper II of V

Fix three positive masses and a negative energy. In the plane or in space, a common positive iterate of a regularized Newtonian return map approximates prescribed symplectic embeddings of finitely many disjoint balls with disjoint images, to any prescribed finite derivative order. The angular momentum can be arbitrarily small. For a finite list of elementary maps we can fix the angular momentum and section once and improve accuracy by passing to smaller scales. Orbits through this section match binary shapes at infinity. Compact returns distinguish changes in mass ratios and angular momentum. The proof is computer-assisted.

Theorem 1.1 is the symplectic approximation theorem. Theorem 1.2 combines compact returns and scattering on a common section. [Paper III](../Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/paper.pdf) uses these results to steer an encounter in an exterior field. They underlie the positive-volume construction in [Paper I](../Sharp-phase-volume-thresholds-for-Newtonian-explosion-and-superhyperbolic-escape-December-29-2026/paper.pdf) and its applications in [Paper IV](../Universal-computation-and-algorithmic-randomness-in-Newtonian-gravity-December-29-2026/paper.pdf) and [Paper V](../Newtonian-explosions-and-superlinear-escape-in-the-semiclassical-limit-December-29-2026/paper.pdf).

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography and figures. From this directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

### Computer-assisted proofs

The four finite calculations are printed in a [LaTeX supplement](build/finite-calculations.tex). To recover the programs and run them, start in the paper directory with TeX Live, GNU C++17 and Python 3.8 or later on Linux x86-64.

```sh
work=$(mktemp -d)
cp build/finite-calculations.tex "$work/"
cd "$work"
mkdir -p checks/fold
pdflatex -no-shell-escape -halt-on-error finite-calculations.tex
python3 checks/run.py
```

The LaTeX step typesets the listings and writes the program files without executing them. Use a fresh directory to avoid reusing existing files. The supplement gives the arithmetic assumptions. Keep assertions enabled. Allow about half an hour of CPU time for the scattering calculation. Success requires exit status zero and the final line `All four checks passed.`

## Citation

```bibtex
@misc{OAI:Symplectic-approximation-and-scattering-in-the-Newtonian-three-body-problem-December-29-2026,
  author = {{OpenAI}},
  title = {{Symplectic approximation and scattering in the Newtonian three-body problem}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/Symplectic-approximation-and-scattering-in-the-Newtonian-three-body-problem-December-29-2026/paper.pdf}{OAI:Symplectic-approximation-and-scattering-in-the-Newtonian-three-body-problem-December-29-2026}},
  year = {2026}
}
```
