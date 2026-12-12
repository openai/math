import OAI.Geometry.ExoticSphere.EndModels
import OAI.Topology.LocalHomology
import OAI.Topology.VanKampen.MappingCylinder

/-!
Convexity makes the closed unit interval and the closed complex unit disk contractible.
-/

namespace OAI.Topology.Subspaces.ModelSpaces.Contractibility

open Set Metric CollaredEnds
open scoped unitInterval
noncomputable section

private instance : ContractibleSpace I :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.mpr zero_le_one⟩

private instance : ContractibleSpace Disk :=
  (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨_, diskCenter.property⟩

end

end OAI.Topology.Subspaces.ModelSpaces.Contractibility
