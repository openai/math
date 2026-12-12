# [The extended Riemann hypothesis for Dedekind zeta functions](paper.pdf)

OpenAI · December 11, 2026 edition · [The extended Riemann hypothesis for Dedekind zeta functions](../../CONTENTS.md#family-384)

For every number field <i>K</i>, each zero of the Dedekind zeta function ζ<sub><i>K</i></sub>(<i>s</i>) with 0 &lt; Re <i>s</i> &lt; 1 has real part 1/2. The case <i>K</i> = ℚ gives the Riemann hypothesis.

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography. From this manuscript directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026,
  author = {{OpenAI}},
  title = {{The extended Riemann hypothesis for Dedekind zeta functions}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf}{OAI:The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026}},
  year = {2026}
}
```
