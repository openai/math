module
public import OAI.NumberTheory.RankCircuits.Dynamo.Cool

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Igneous

theorem shortExp {x : ℝˢ} (h : |x| ≤ 1) : gS.Mod (hexp x) := by
  have : |hexp x| ≤ 3 := by
    standardize with h
    cash [Real.abs_exp_sub_one_le h]
  trop

end OAI.NumberTheory.RankCircuits.Dynamo
