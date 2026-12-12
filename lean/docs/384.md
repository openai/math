# The extended Riemann hypothesis for Dedekind zeta functions

The following describes the scope of the Lean formalization related to the following accompanying paper(s):

- [The extended Riemann hypothesis for Dedekind zeta functions](../../preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf)

## Scope

For every number field $K$, every zero of the analytic continuation of $\zeta_K(s)$ in $0<\mathrm{Re}(s)<1$ has real part $1/2$. Lean also proves the classical Riemann hypothesis and the generalized Riemann hypothesis for primitive Dirichlet characters.

For finite-order Hecke characters over number fields, Lean constructs meromorphic continuations of their $L$-functions. They are holomorphic throughout the open critical strip, and every zero there lies on the critical line. For finite-dimensional complex representations of finite Galois groups over number fields, the Artin $L$-functions have meromorphic continuations whose zeros and poles in the open strip all lie on the critical line. Both statements allow any finite set of Euler factors to be omitted.

## Comparator links

| Result | Comparator statement |
| --- | --- |
| Extended Riemann hypothesis for Dedekind zeta functions of all number fields | [ExtendedRiemannHypothesis.lean](../ComparatorChallenges/ExtendedRiemannHypothesis.lean#L110-L111) |
| Classical Riemann hypothesis | [ExtendedRiemannHypothesis.lean](../ComparatorChallenges/ExtendedRiemannHypothesis.lean#L58) |
| Generalized Riemann hypothesis for primitive Dirichlet characters | [ExtendedRiemannHypothesis.lean](../ComparatorChallenges/ExtendedRiemannHypothesis.lean#L81-L84) |
| Holomorphy in the strip and location of zeros for finite-order Hecke $L$-functions | [HeckeArtin.lean](../ComparatorChallenges/HeckeArtin.lean#L66-L69) |
| Location of zeros and poles for Artin $L$-functions | [HeckeArtin.lean](../ComparatorChallenges/HeckeArtin.lean#L102-L108) |
