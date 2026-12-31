module

public import OAI.NumberTheory.Langlands.FuelChainDefs

/-!
The raw profit on an interval, normalized at its bottom endpoint.
-/

@[expose] public section

noncomputable section
namespace OAI.Optimization.Langlands

open NumberTheory.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L] {a b : L}

def cellProfit (p : L → Prop) (d : L → ℝ) (h : a ≤ b) : ℝ → ℝ :=
  rawProfit (fun x : RankIcc h => p x.val) (fun x => d x.val - d a)

end OAI.Optimization.Langlands
