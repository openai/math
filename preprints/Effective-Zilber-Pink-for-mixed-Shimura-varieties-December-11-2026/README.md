# [Effective Zilber–Pink for mixed Shimura varieties](paper.pdf)

OpenAI · December 11, 2026 edition · [Diophantine problems](../../CONTENTS.md#family-383)

In a fixed embedded complex mixed Shimura variety, the paper gives a recursive bound for the sum of the degrees of the optimal subvarieties of an irreducible variety in terms of its degree. On a connected component at congruence level, for an embedding and input defined over the algebraic numbers, the paper gives an algorithm that lists the optima with their defects and special closures.

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography. From this manuscript directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026,
  author = {{OpenAI}},
  title = {{Effective Zilber--Pink for mixed Shimura varieties}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/paper.pdf}{OAI:Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026}},
  year = {2026}
}
```
