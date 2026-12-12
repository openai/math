# Diophantine problems

The following describes the scope of the Lean formalization related to the following accompanying paper(s):

- [The abc conjecture](../../preprints/The-abc-conjecture-December-11-2026/paper.pdf)
- [Vojta’s conjecture and strong Bombieri–Lang](../../preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf)
- [Effective Zilber–Pink for mixed Shimura varieties](../../preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/paper.pdf)

## Scope

For every real $\varepsilon>0$, Lean gives an explicit bound $c\le K_\varepsilon\mathrm{rad}(abc)^{1+\varepsilon}$ for coprime positive integers with $a+b=c$. The least possible $K_\varepsilon$ is attained below an explicit cutoff. For rational $\varepsilon=p/q>0$, primitive recursive functions list all maximizing triples and compute both $K_\varepsilon^q$ exactly and $K_\varepsilon$ to any precision. Lean also proves $abc$ over every number field, a higher-dimensional version outside an exceptional hypersurface, and computability of the smallest closed exceptional locus in the four-term case for rational radical coefficient greater than one.

Lean proves Vojta’s truncated height inequality for points of bounded degree on smooth proper integral varieties over number fields with a normal crossings boundary. Each prime of contact outside the excluded set counts once, and the logarithmic root discriminant has coefficient one. From a finite encoding, an algorithm computes a proper closed exceptional set and an additive constant; in positive dimension the constant can instead be prescribed. A relative inequality allows the base number field to vary.

Lean proves Lang’s geometric conjecture: on a projective variety of general type over an algebraically closed field of characteristic zero, the positive-dimensional subvarieties not of general type have proper closed union. For projective pairs of log general type, Lean bounds an ample height outside the geometric exceptional locus. There are only finitely many rational points there over each finitely generated field of characteristic zero when the boundary is empty, and only finitely many integral sections there over finitely generated rings. The finiteness statement does not give a bound for curves in terms of the genus and number field alone.

For a fixed projective immersion of a complex mixed Shimura variety, a computable function of the degree of an irreducible locally closed subvariety bounds the sum of the degrees of all its optimal subvarieties. On a connected canonical model with immersion over $\overline{\mathbb Q}$, an algorithm lists the optima of a locally closed input over $\overline{\mathbb Q}$, even a reducible one, with their defects and special closures.

## Comparator links

| Result | Comparator statement |
| --- | --- |
| Integer $abc$: finiteness of exceptions, the uniform inequality, and finiteness above quality $1+\varepsilon$ | [ClassicalABC.lean](../ComparatorChallenges/ClassicalABC.lean#L46-L66) |
| Explicit threshold for the logarithmic radical and explicit $abc$ inequality | [EffectiveABC.lean](../ComparatorChallenges/EffectiveABC.lean#L59-L69) |
| Strict cutoff and attainment of the least multiplier | [EffectiveABC.lean](../ComparatorChallenges/EffectiveABC.lean#L73-L81) |
| Primitive recursive computation of all maximizing triples and of the optimum | [EffectiveABC.lean](../ComparatorChallenges/EffectiveABC.lean#L86-L103) |
| Higher $abc$ for zero-sum tuples of bounded relative coordinate-ratio degree; no exceptional hypersurface for triples | [SharpHigherABC.lean](../ComparatorChallenges/SharpHigherABC.lean#L50-L63) |
| Smallest closed exception for four terms and computation of its curve equations | [MinimalFourTermException.lean](../ComparatorChallenges/MinimalFourTermException.lean#L378-L379) |
| Truncated Vojta inequality in bounded degree | [TruncatedVojta.lean](../ComparatorChallenges/TruncatedVojta.lean#L281-L291) |
| Finite encodings and computation of the exceptional set and additive constant | [EffectiveVojta.lean](../ComparatorChallenges/EffectiveVojta.lean#L1035-L1045) |
| Computation of an exceptional set for any prescribed integer constant in positive dimension | [EffectiveVojta.lean](../ComparatorChallenges/EffectiveVojta.lean#L1049-L1053) |
| Relative truncated Vojta inequality with a varying base field and relative ramification term | [UnboundedVojta.lean](../ComparatorChallenges/UnboundedVojta.lean#L284-L298) |
| Ample height bound for positive slopes below the threshold outside the geometric exceptional locus | [TruncatedVojta.lean](../ComparatorChallenges/TruncatedVojta.lean#L381-L392) |
| Strong Bombieri–Lang over finitely generated fields of characteristic zero and finiteness of integral sections | [TruncatedVojta.lean](../ComparatorChallenges/TruncatedVojta.lean#L405-L422) |
| Computable bound for the total degree of all optimal subvarieties | [EffectiveZilberPink.lean](../ComparatorChallenges/EffectiveZilberPink.lean#L996-L1004) |
| Computable listing of optima, defects, and special closures without repetition | [EffectiveZilberPink.lean](../ComparatorChallenges/EffectiveZilberPink.lean#L1008-L1019) |
