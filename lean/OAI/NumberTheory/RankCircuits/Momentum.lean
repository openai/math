module

public import OAI.NumberTheory.RankCircuits.Momentum.Absolute
public import OAI.NumberTheory.RankCircuits.Momentum.Tails

/-!
# Momentum measure API

For finite-dimensional real inner product `E`, Borel:

* `Λ E`, `ν E t` as in `Defs`, σ-finite, with homogeneity
  `map_Λ`, `map_ν` and finite tails
  `Λ_tail_lt_top`, `ν_tail_lt_top`.
* `Λ_eq`: at `t > 0`, the difference is a nonnegative
  `defect E t` of mass at most `1/t` (`defect_univ_le`);
  `ν_le_Λ`.
* `ac_Λ`, `ac_ν`: absolute continuity wrt volume.
* `Λ_halfspace`, `ν_halfspace`: explicit masses for halfspaces.
* `integral_hinge_ν`, `integrable_hinge_ν`, `lintegral_hinge_ν`:
  momentum hinge formula.

The approach here is to:

* exploit explicit Gaussian scale mixtures: ordinary Gaussian
  with scale chosen from an infinite radial mixing measure;
* use Poisson summation (Jacobi theta functional equation)
  to compare the mixing measures: the discrepancy of radial tails
  is continuous and monotone, giving a positive finite defect
  directly;
* use characteristic functions to compute projections of
  `Gaussian × Rayleigh`, then sum, compare and integrate.
-/
