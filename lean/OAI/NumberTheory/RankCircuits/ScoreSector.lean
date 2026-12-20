module

public import OAI.NumberTheory.RankCircuits.ScoreSector.Move
public import OAI.NumberTheory.RankCircuits.ScoreSector.Wire

/-!
## Sector price calculus

The notion `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.sector` is a regularized price for tensors
with real-valued scores (e.g., degree cost of a basis index). Works
on arbitrary layouts, finite or not; standard hypotheses include
`Layout.IsScore` (holds e.g. for sums of local scores), and in
some lemmas we also need finite support of the layout.

Main API, in `OAI.NumberTheory.ExtendedRiemannHypothesis.Price` unless otherwise indicated:

* `Defs`: prices of scored tensors using finite trials with constant total score.
* `Basic`: `payoff_le_sector`, `sector_le`, `sector_add_const`, `sector_equiv`,
  `sector_const_score`, `entry_le_sector`, basic `IsScore` lemmas.
* `Rectangle`: inherited layout of a subrectangle.
* `Slice`: `sector_le_of_hist` upper bound by testing trials with fixed histograms.
* `Refine`: `sector_le_of_hist_inj`, `sector_le_of_fiber` (controlled format),
  `sector_map_le_of_hist`, `mPay_le_sector`: common trials under varying placement.
* `Mono`: `sector_le_of_pull_mul`, `sector_le_of_pull_contract` and primed variant
  (charge log abs. values and scores in local operations),
  `sector_score_mono`, `sector_score_congr`, `sector_le_deg_zero` for degenerations.

* `Finite`: `sector_le_of_cofinal` (upper bound from cofinal system),
  `sector_le_of_rectangle` (finite subrectangles),
  `sector_le_of_finite_match` (match finite set of entries),
  `sector_le_of_pull_contract_finsum` (infinite locally finite contraction).
* `Move`: `sector_move_on`, `sector_interp`, `sector_scale`.
* `Product`: `sector_tmul`, `sector_tpi`, `sector_tpow`.
* `Sum`: `sector_sum_le_soft`, `sector_sum_le`, `sector_le_soft_entry`,
  `sector_const_eq` using embedding `OAI.NumberTheory.RankCircuits.ScoreSector.embedBot`
  from `WithBot ℝ` to `EReal`.
* `Wire`: `sector_wire`, `sector_wire_log`, `sector_wire_zero`, `sector_wire_geometric`.
-/
