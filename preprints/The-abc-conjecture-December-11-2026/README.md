# [The abc conjecture](paper.pdf)

OpenAI · December 11, 2026 edition · [Diophantine problems](../../CONTENTS.md#family-383)

For coprime positive integers <i>a</i>, <i>b</i>, <i>c</i> with <i>a</i> + <i>b</i> = <i>c</i> and real ε &gt; 0, the paper gives an explicit upper bound for <i>c</i>/rad(<i>abc</i>)<sup>1+ε</sup>. For rational ε &gt; 0 it gives an algorithm to compute the least such bound. A separate argument proves the abc conjecture by bounding the number of dyadic intervals of logarithmic height that contain exceptional triples.

The explicit bound uses the [effective truncated height inequality](../Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf) on the line marked at zero, one and infinity.

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography. From this manuscript directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:The-abc-conjecture-December-11-2026,
  author = {{OpenAI}},
  title = {{The abc conjecture}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/paper.pdf}{OAI:The-abc-conjecture-December-11-2026}},
  year = {2026}
}
```
