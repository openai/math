import OAI.Topology.PuncturedPlane

/-!
The open unit interval is contractible by convexity.
-/

namespace OAI.Topology.Subspaces.Intervals

open VanKampen PuncturedPlane.Punctures PuncturedPlane.Punctures.HalfPlane
open scoped VanKampen unitInterval
open Set
noncomputable section

abbrev openUnitInterval := Ioo (0 : ℝ) 1

instance contractible_openUnitInterval : ContractibleSpace openUnitInterval :=
  (convex_Ioo (0 : ℝ) 1).contractibleSpace
  ⟨1/2, by constructor <;> norm_num⟩

end

end OAI.Topology.Subspaces.Intervals
