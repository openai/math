# [The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions](paper.pdf)

OpenAI · December 14, 2026 edition · [Beal’s conjecture and powerful progressions](../../CONTENTS.md#family-385)

No three consecutive positive integers are powerful. Theorem 1.1 also excludes progressions of step two. Theorem 1.2 gives a lower bound for the common difference in terms of the middle term, independently of the finite searches.

Theorem 6.6 gives a product formula for measurements on frequency intervals, building on [simultaneous adelic comparison](../Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf). The formula also enters the proof of [Beal’s conjecture](../Beals-conjecture-and-primes-of-order-three-December-14-2026/paper.pdf).

The [computational supplement](verification/computations/README.md) contains the two lattice searches for Proposition 16.1, the resulting tables and prime certificates. In that directory, run `sh check.sh` to verify the recorded data and numerical bounds or `sh replay.sh` to repeat both searches.

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography. From this manuscript directory, rebuild the [PDF](paper.pdf) with pdfLaTeX through latexmk.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{OAI:The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026,
  author = {{OpenAI}},
  title = {{The Erd\H{o}s--Mollin--Walsh conjecture and gaps in powerful progressions}},
  howpublished = {OpenAI Math Release preprint
                  \href{https://github.com/openai/math/blob/main/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/paper.pdf}{OAI:The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026}},
  year = {2026}
}
```
