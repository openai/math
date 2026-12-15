# Beal’s conjecture and powerful progressions

The following describes the scope of the Lean formalization related to the following accompanying paper(s):

- [Beal’s conjecture and primes of order three](../../preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/paper.pdf)
- [The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions](../../preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/paper.pdf)
- [Simultaneous adelic comparison and arithmetic tensor geometry](../../preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf)
- [Absolute spectral height inequalities on the projective line](../../preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf)

## Scope

Lean proves Beal’s conjecture: if $x^i+y^j=z^k$ in positive integers with $i,j,k\ge 3$, then $x,y,z$ have a common prime divisor. For equal exponents, reducing to coprime bases gives Fermat’s Last Theorem: $x^n+y^n=z^n$ has no positive integer solutions for any integer $n\ge 3$.

The Lean proof of Beal’s conjecture differs from the proof in the first paper, and the formalization does not cover the main results of the other three papers.

## Comparator links

| Result | Comparator statement |
| --- | --- |
| Beal’s conjecture | [Beal.lean](../ComparatorChallenges/Beal.lean#L22-L26) |
| Fermat’s Last Theorem | [FermatLastTheorem.lean](../ComparatorChallenges/FermatLastTheorem.lean#L22) |

The files above state the Comparator targets and use `sorry` as a placeholder for each proof. The [proof of Beal’s conjecture](../OAI/NumberTheory/Beal/Main.lean#L31-L44) gives a common prime divisor, which implies the [gcd formulation](../OAI/NumberTheory/Beal/GCD.lean#L33-L47). For equal exponents, reducing to coprime bases then gives [Fermat’s Last Theorem](../OAI/NumberTheory/Beal/FermatLastTheorem.lean#L32-L38).
