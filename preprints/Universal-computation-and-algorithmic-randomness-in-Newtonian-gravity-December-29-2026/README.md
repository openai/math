# [Universal computation and algorithmic randomness in Newtonian gravity](paper.pdf)

OpenAI · December 29, 2026 edition · [Newtonian explosions, computation and the semiclassical limit](../../CONTENTS.md#family-391) · Paper IV of V

For six equal Newtonian masses with standard Gaussian initial data, the probability of surviving to time one is a Chaitin halting probability. Decoding one position coordinate then gives the exact output law of a universal prefix-free machine, with no output on failure to survive. With positive probability the explosion time is Martin-Löf random given the launch. These results hold from six bodies on. For two to five bodies the decoded law is computable. Yet with five bodies, tests of one growth exponent have probabilities random relative to arbitrarily high finite iterates of the halting problem. We allow arbitrary positive masses in the plane and in space, with computation relative to the mass ratios.

Theorem 1.1 and Corollary 1.2 describe the output of a single reading and the probability of survival. The construction uses the orbit prescriptions of [Paper I](../Sharp-phase-volume-thresholds-for-Newtonian-explosion-and-superhyperbolic-escape-December-29-2026/paper.pdf), with local inputs from [Paper II](../Symplectic-approximation-and-scattering-in-the-Newtonian-three-body-problem-December-29-2026/paper.pdf) and [Paper III](../Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/paper.pdf). [Paper V](../Newtonian-explosions-and-superlinear-escape-in-the-semiclassical-limit-December-29-2026/paper.pdf) uses the shared signals of Proposition 4.4 to bound entanglement entropy and gives a quantum interpretation of the detector experiment in Section 18.

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography and figures. From this directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:Universal-computation-and-algorithmic-randomness-in-Newtonian-gravity-December-29-2026,
  author = {{OpenAI}},
  title = {{Universal computation and algorithmic randomness in Newtonian gravity}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/Universal-computation-and-algorithmic-randomness-in-Newtonian-gravity-December-29-2026/paper.pdf}{OAI:Universal-computation-and-algorithmic-randomness-in-Newtonian-gravity-December-29-2026}},
  year = {2026}
}
```
