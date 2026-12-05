# Exotic four-spheres and the smooth Poincaré conjecture

The following describes the scope of the Lean formalization related to the following accompanying paper(s):

- [Exotic four-spheres detected by Khovanov homology](../../preprints/Exotic-four-spheres-detected-by-Khovanov-homology-December-4-2026/paper.pdf)
- [Gluing, sweep operators and skein width in dimension four](../../preprints/Gluing-sweep-operators-and-skein-width-in-dimension-four-December-4-2026/paper.pdf)
- [A smoothly knotted two-sphere with infinite cyclic knot group](../../preprints/A-smoothly-knotted-two-sphere-with-infinite-cyclic-knot-group-December-4-2026/paper.pdf)
- [Polynomial monopole degrees and infinitely many exotic four-spheres](../../preprints/Polynomial-monopole-degrees-and-infinitely-many-exotic-four-spheres-December-4-2026/paper.pdf)
- [The exact Yamabe invariant of an exotic four-sphere](../../preprints/The-exact-Yamabe-invariant-of-an-exotic-four-sphere-December-4-2026/paper.pdf)
- [The connected-sum monoid of smooth homotopy four-spheres](../../preprints/The-connected-sum-monoid-of-smooth-homotopy-four-spheres-December-4-2026/paper.pdf)

## Scope

The smooth four-dimensional Poincaré conjecture is false. The formalized proof differs from the arguments in the accompanying papers.

As in *The exact Yamabe invariant of an exotic four-sphere*, the construction uses torus fillings to produce a smooth manifold homeomorphic to the standard four-sphere. The Lean proof also uses a nonabelian monopole count. It rules out a diffeomorphism to the standard sphere directly, without computing the Yamabe invariant.

## Comparator links

| Result | Comparator statement |
| --- | --- |
| Negation of the smooth Poincaré conjecture in dimension four | [SmoothPoincare.lean](../ComparatorChallenges/SmoothPoincare.lean#L35-L42) |
