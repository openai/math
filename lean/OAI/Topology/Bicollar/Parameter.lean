import OAI.Topology.CollaredEnds

/-!
The symmetric interval (−1, 1) parametrizes a bicollar with central slice at zero.
-/

namespace OAI.Topology.Bicollar.Parameter

open Set
noncomputable section
abbrev symmetricInterval := Ioo (-1 : ℝ) 1

abbrev midpoint : symmetricInterval := ⟨0, by constructor <;> norm_num⟩

end

end OAI.Topology.Bicollar.Parameter
