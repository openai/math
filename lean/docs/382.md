# Arithmetic tensor geometry, periods and transcendence

The following describes the scope of the Lean formalization related to the following accompanying paper(s):

- [Arithmetic tensor geometry](../../preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf)
- [Adelic comparison for tensors and Hodge filtrations](../../preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf)
- [Monodromy and algebraic relations among periods](../../preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/paper.pdf)
- [Schanuel’s conjecture](../../preprints/Schanuels-conjecture-December-11-2026/paper.pdf)
- [The Mumford–Tate conjecture for abelian varieties](../../preprints/The-Mumford-Tate-conjecture-for-abelian-varieties-December-11-2026/paper.pdf)
- [Algebraic independence of odd zeta values](../../preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf)
- [The conjectures of Leopoldt and Gross–Kuz’min](../../preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/paper.pdf)
- [The p-adic Schanuel conjecture](../../preprints/The-p-adic-Schanuel-conjecture-December-11-2026/paper.pdf)

## Scope

Lean proves Schanuel’s conjecture over $\mathbb C$ and, for every prime $p$, on the open disk of convergence of the $p$-adic exponential. The transcendence degree over $\mathbb Q$ of a finite tuple together with its exponentials is at least the rational rank of the tuple. That rank equals the dimension of the span of the differentials $dz-d(\exp z)/\exp z$. In particular, the complex conjecture gives algebraic independence of $e$ and $\pi$.

Lean proves the four exponentials conjecture in its complex, strong complex, and $p$-adic forms. Rationally independent logarithms of nonzero algebraic numbers are algebraically independent over the algebraic numbers, for both complex and normalized $p$-adic logarithms. For every number field and every prime, Lean proves Leopoldt’s regulator rank formula and the Gross–Kuz’min formula for local norms of $p$-units.

The numbers $\pi,\zeta(3),\zeta(5),\ldots$ are jointly algebraically independent over $\overline{\mathbb Q}$. Multiple zeta values indexed by words in $2$ and $3$, including the empty word, form a basis over both $\mathbb Q$ and $\overline{\mathbb Q}$, in each weight and across all weights. The dimension in weight $w$ is the coefficient of $t^w$ in $1/(1-t^2-t^3)$.

Let $F$ be the field generated over $\overline{\mathbb Q}$ by iterated integrals along paths with algebraic endpoints on smooth affine curves over $\overline{\mathbb Q}$. Every irrational real element of $F$ has irrationality exponent two. For a transcendental real $x$ in $F$, including $x=\pi$, the minimum of $|P(x)|$ over nonzero integer polynomials of degree at most $d\ge1$ and coefficient height at most $H$ is $H^{-d+o(1)}$. The least simultaneous error in approximating $qx,\ldots,qx^d$ by integers with $1\le q\le H$ is $H^{-1/d+o(1)}$. Lean also proves the subspace theorem with coefficients in $F$ at the infinite places and algebraic coefficients at the selected finite places.

The Comparator statements do not cover the papers’ general tensor bounds, adelic comparison of Hodge filtrations, monodromy theorem for period relations, or the Mumford–Tate conjecture for abelian varieties. They also do not state decidability of the real exponential field, Gross’s leading-term formula, or the $p$-adic exponential graph’s local dimension formula.

## Comparator links

| Result | Comparator statement |
| --- | --- |
| Complex Schanuel conjecture | [Schanuel.lean](../ComparatorChallenges/Schanuel.lean#L40-L41) |
| Rank of the exponential differentials and realization of additive maps by derivations | [SchanuelDiscrepancies.lean](../ComparatorChallenges/SchanuelDiscrepancies.lean#L18-L26) |
| $p$-adic Schanuel bound and rank of the exponential differentials | [PadicSchanuel.lean](../ComparatorChallenges/PadicSchanuel.lean#L29-L36) |
| Algebraic independence of $e$ and $\pi$ | [AlgebraicIndependenceEPi.lean](../ComparatorChallenges/AlgebraicIndependenceEPi.lean#L31-L32) |
| Algebraic independence of $e^\beta$ and $\pi$ for nonzero algebraic $\beta$, and of $e+\pi$ and $e\pi$ | [AlgebraicIndependenceExpPi.lean](../ComparatorChallenges/AlgebraicIndependenceExpPi.lean#L12-L17) |
| Transcendence of $e^e$ | [TranscendentalExpExp.lean](../ComparatorChallenges/TranscendentalExpExp.lean#L31) |
| Transcendence of $2^e$ and all nontrivial integer-power products of $e^e$ and $2^e$ | [ExponentialPowers.lean](../ComparatorChallenges/ExponentialPowers.lean#L9-L13) |
| Complex four exponentials conjecture; transcendence of $2^t$ or $3^t$ for irrational real $t$ | [FourExponentials.lean](../ComparatorChallenges/FourExponentials.lean#L39-L49) |
| Strong four exponentials theorem in logarithmic form | [ComplexFourExponentials.lean](../ComparatorChallenges/ComplexFourExponentials.lean#L12-L14) |
| Algebraic independence of complex logarithms, and of $\pi$ together with the logarithms of all primes | [ComplexLogarithms.lean](../ComparatorChallenges/ComplexLogarithms.lean#L15-L23) |
| Algebraic independence of $p$-adic logarithms and generators of their polynomial relations | [PadicLogarithms.lean](../ComparatorChallenges/PadicLogarithms.lean#L38-L50) |
| Lower bound for nonzero integer polynomials evaluated at independent $p$-adic logarithms | [PadicLogarithms.lean](../ComparatorChallenges/PadicLogarithms.lean#L54-L60) |
| $p$-adic four exponentials conjecture on the exponential disk | [PadicLogarithms.lean](../ComparatorChallenges/PadicLogarithms.lean#L64-L68) |
| Leopoldt’s rank formula for fundamental units | [PadicLogarithms.lean](../ComparatorChallenges/PadicLogarithms.lean#L79-L84) |
| Local norm logarithms of $p$-units span the sum-zero hyperplane | [PadicLogarithms.lean](../ComparatorChallenges/PadicLogarithms.lean#L93-L104) |
| Joint algebraic independence of $\pi$ and all odd zeta values from $\zeta(3)$ onward | [HoffmanBasis.lean](../ComparatorChallenges/HoffmanBasis.lean#L56-L59) |
| Hoffman basis over the rationals and the algebraic numbers | [HoffmanBasis.lean](../ComparatorChallenges/HoffmanBasis.lean#L62-L65) |
| Zagier’s dimension formula over the rationals | [ZagierMZV.lean](../ComparatorChallenges/ZagierMZV.lean#L96-L97) |
| Irrationality of every odd zeta value from $\zeta(3)$ onward and transcendence of $\zeta(3)$ | [RiemannZetaValues.lean](../ComparatorChallenges/RiemannZetaValues.lean#L37-L64) |
| Irrationality exponent of irrational real curve periods | [CurvePeriodApproximation.lean](../ComparatorChallenges/CurvePeriodApproximation.lean#L37-L39) |
| Polynomial and simultaneous approximation of transcendental real curve periods | [CurvePeriodApproximation.lean](../ComparatorChallenges/CurvePeriodApproximation.lean#L44-L61) |
| Sharp approximation bounds for integer polynomials at $\pi$ and simultaneous rational approximations to its powers | [PiPolynomialApproximation.lean](../ComparatorChallenges/PiPolynomialApproximation.lean#L13-L28) |
| Subspace theorem for projective points over number fields | [CurvePeriodSubspace.lean](../ComparatorChallenges/CurvePeriodSubspace.lean#L62-L79) |
| Subspace theorem for integer vectors | [CurvePeriodSubspace.lean](../ComparatorChallenges/CurvePeriodSubspace.lean#L84-L94) |
