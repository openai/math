# The Birch and Swinnerton-Dyer conjecture for abelian varieties over number fields

The following describes the scope of the Lean formalization related to the following accompanying paper(s):

- [Artin holomorphy and positive interpolation](../../preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/paper.pdf)
- [Synthetic arithmetic cohomology I. Construction and Riemann–Roch](../../preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/paper.pdf)
- [Synthetic arithmetic cohomology II. Comparison to Galois cohomology](../../preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/paper.pdf)
- [Synthetic arithmetic cohomology III. Periods, heights and regulators](../../preprints/Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026/paper.pdf)
- [The strong Birch and Swinnerton-Dyer conjecture for elliptic curves over ℚ](../../preprints/The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026/paper.pdf)
- [Synthetic arithmetic cohomology IV. $L$-functions of abelian varieties](../../preprints/Synthetic-arithmetic-cohomology-IV-L-functions-of-abelian-varieties-December-25-2026/paper.pdf)
- [The Birch and Swinnerton-Dyer conjecture for abelian varieties over number fields](../../preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/paper.pdf)
- [Artin twists and the equivariant Birch and Swinnerton-Dyer conjecture](../../preprints/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026/paper.pdf)

## Scope

For every abelian variety $A$ over a number field $K$, the Hasse–Weil $L$-function is nonzero for $\mathrm{Re}(s)>1$ and extends holomorphically to a neighborhood of $1$. Its order of vanishing at $1$ is the rank of $A(K)$, and its leading Taylor coefficient is the positive value given by the Birch and Swinnerton-Dyer formula. The numerator is the product of the period, the regulator, the order of the finite Tate–Shafarevich group and the Tamagawa numbers. The denominator is the product of the rational torsion orders of $A$ and its dual.

For elliptic curves over $\mathbb Q$, Lean proves the formula for any global minimal Weierstrass equation. It also proves the Formal Conjectures formulation, which takes finite generation of the rational points as a hypothesis. Every zero of the completed elliptic $L$-function has real part $1$. All Galois conjugates of a normalized weight-two cuspidal eigenform have the same analytic rank.

Let $F/K$ be a finite Galois extension with group $G$. For any finite-dimensional complex representation $\tau$ of $G$, the order of the Artin-twisted $L$-function at $1$ equals the dimension of $`\mathrm{Hom}_G(\tau,A(F)\otimes_{\mathbb Z}\mathbb C)`$. For irreducible $\tau$ this is its multiplicity in the complexified Mordell–Weil group. This Comparator statement gives the order, not the twisted leading coefficient.

Lean proves Sato–Tate equidistribution for the normalized Frobenius classes of abelian varieties over number fields. For compatible semisimple $\ell$-adic representations, the abelian parts remain compatible and the connected monodromy groups are isomorphic across primes.

Every finite abelian $p$-group occurs as the full $p$-primary part of the Tate–Shafarevich group of some abelian variety over $\mathbb Q$. For elliptic curves over $\mathbb Q$, Lean proves the length formula at height-one primes not containing $2$ for zeta classes characterized by their periods. Identifying these with Kato’s original classes uses comparison results outside Lean.

## Comparator links

| Result | Comparator statement |
| --- | --- |
| Strong Birch and Swinnerton-Dyer formula for abelian varieties over number fields | [NumberFieldBSD.lean](../ComparatorChallenges/NumberFieldBSD.lean#L626-L631) |
| Nonvanishing of the Hasse–Weil $L$-function for $\mathrm{Re}(s)>1$ | [AbelianVarietyLFunctionNonvanishing.lean](../ComparatorChallenges/AbelianVarietyLFunctionNonvanishing.lean#L185-L187) |
| Strong Birch and Swinnerton-Dyer formula for elliptic curves over ℚ, using a minimal equation | [StrongBSD.lean](../ComparatorChallenges/StrongBSD.lean#L153-L174) |
| Strong Birch and Swinnerton-Dyer formula for elliptic curves over ℚ, Formal Conjectures formulation | [FCStrongBSD.lean](../ComparatorChallenges/FCStrongBSD.lean#L223) |
| Riemann hypothesis for elliptic curves over ℚ | [EllipticCurveRiemannHypothesis.lean](../ComparatorChallenges/EllipticCurveRiemannHypothesis.lean#L11-L18) |
| Equality of analytic ranks for conjugate weight-two cuspidal eigenforms | [ConjugateEigenformRanks.lean](../ComparatorChallenges/ConjugateEigenformRanks.lean#L30-L34) |
| Order of vanishing of Artin twists at $s=1$ | [EquivariantBSDRank.lean](../ComparatorChallenges/EquivariantBSDRank.lean#L180-L189) |
| Sato–Tate equidistribution for abelian varieties over number fields | [SatoTate.lean](../ComparatorChallenges/SatoTate.lean#L270-L287) |
| Independence of $\ell$ for connected monodromy groups and compatibility of abelian parts | [MonodromyIndependence.lean](../ComparatorChallenges/MonodromyIndependence.lean#L302-L313) |
| Realization of prescribed $p$-primary Tate–Shafarevich groups | [PrescribedSha.lean](../ComparatorChallenges/PrescribedSha.lean#L158-L164) |
| Cyclotomic length formula for zeta classes characterized by their periods, at height-one primes not containing $2$ | [KatoMainConjecture.lean](../ComparatorChallenges/KatoMainConjecture.lean#L761-L774) |
