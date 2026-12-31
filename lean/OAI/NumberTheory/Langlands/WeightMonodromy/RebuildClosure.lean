module

public import OAI.NumberTheory.Langlands.WeightMonodromy.RankAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Rebuild
import OAI.NumberTheory.Langlands.WD.PureOps
import OAI.NumberTheory.Langlands.WD.PureTheoryClosure

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

local instance : Rebuild.PureFacts where
  iso h := h.pureFor_iff.mpr
  norm hx i g x hm := by
    rw [mul_comm (_ / 2), ← mul_div_assoc]
    exact (hx.top i).hasNorm (WD.openKer_top ..) hm

attribute [local instance] WD.pureTheory

theorem reconstruction : Reconstruction := by
  exact Rebuild.reconstruction

theorem rankReconstruction : RankReconstruction := by
  exact Rebuild.rankReconstruction

theorem boundedInertiaDescent : BoundedInertiaDescent := by
  exact Rebuild.inertia

end OAI.NumberTheory.Langlands.WeightMonodromy
