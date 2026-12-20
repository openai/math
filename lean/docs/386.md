# The Birch and Swinnerton-Dyer rank conjecture and Tate–Shafarevich groups

The following describes the scope of the Lean formalization related to the following accompanying paper(s):

- [On the Birch and Swinnerton-Dyer Conjecture for elliptic curves over ℚ](../../preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf)
- [Finiteness of Tate–Shafarevich groups of abelian varieties over number fields](../../preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/paper.pdf)
- [The Riemann hypothesis for elliptic curves over ℚ and their symmetric powers](../../preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf)
- [The Tate conjecture for divisors in positive characteristic](../../preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/paper.pdf)

## Scope

For every elliptic curve $E$ over $\mathbb Q$, the rank of $E(\mathbb Q)$ equals the order of vanishing of $L(E,s)$ at $s=1$.

The Tate–Shafarevich group of every abelian variety over a number field is finite. For each prime $p$, Lean also proves that the $p$-primary Selmer corank equals the Mordell–Weil rank.

For every elliptic curve over $\mathbb Q$, every zero of its completed $L$-function has real part $1$. Lean proves this elliptic Riemann hypothesis as part of the rank argument. The third paper’s extension to higher symmetric powers is not part of this formalization.

Over global function fields, Lean proves the full Birch and Swinnerton-Dyer formula for every abelian variety: the rank equals the order of vanishing at $s=1$, and the leading coefficient has the predicted value. The Tate–Shafarevich group is finite, including its $p$-primary part in characteristic $p$.

For smooth projective schemes of dimension at most two over a finite field, the divisor cycle map has image equal to the geometric Frobenius invariants in degree-two étale cohomology with Tate twist one. Lean proves this with both $\mathbb Q_\ell$ and $\mathbb Z_\ell$ coefficients for every prime $\ell$ different from the characteristic. The fourth paper’s extension to smooth proper varieties of arbitrary dimension over finitely generated fields of positive characteristic is outside this scope.

## Comparator links

| Result | Comparator statement |
| --- | --- |
| Birch and Swinnerton-Dyer rank conjecture for elliptic curves over ℚ | [BSD.lean](../ComparatorChallenges/BSD.lean#L53-L56) |
| Finiteness of the Tate–Shafarevich group for elliptic curves over ℚ | [ShaFiniteness.lean](../ComparatorChallenges/ShaFiniteness.lean#L74) |
| Finiteness of the Tate–Shafarevich group for abelian varieties over number fields | [ShaAV.lean](../ComparatorChallenges/ShaAV.lean#L126-L127) |
| Full Birch and Swinnerton-Dyer formula and finiteness of the Tate–Shafarevich group over global function fields | [FunctionFieldBSD.lean](../ComparatorChallenges/FunctionFieldBSD.lean#L721-L748) |
| Tate conjecture for divisors in dimension at most two, with rational coefficients | [TateDivisorsSurface.lean](../ComparatorChallenges/TateDivisorsSurface.lean#L327-L334) |
| Tate conjecture for divisors in dimension at most two, with integral coefficients | [TateDivisorsSurface.lean](../ComparatorChallenges/TateDivisorsSurface.lean#L339-L346) |
