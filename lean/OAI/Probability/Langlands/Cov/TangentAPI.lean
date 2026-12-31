module

public import OAI.Probability.Langlands.Cov.Chart

/-!
Small separator for `Cov.TangentLimit` (use `Cov.tendsto_dist_exp_div` directly).
-/

@[expose] public section

namespace OAI.Probability.Langlands.Cov

open Filter
open scoped Topology

def TangentLaw (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (x y : Herm ι), Tendsto (fun t : ℝ => dist (exp (t • x)) (exp (t • y)) / t)
    (𝓝[>] 0) (𝓝 (dist x y))

end OAI.Probability.Langlands.Cov
