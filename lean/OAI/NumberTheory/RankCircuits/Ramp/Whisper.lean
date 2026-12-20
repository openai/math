module
-- OAI.NumberTheory.EllipticRank: sparse legality, rename heat_joint.

public import OAI.NumberTheory.RankCircuits.Ramp.Quiet
public import OAI.NumberTheory.RankCircuits.Ramp.Reorder

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous
open Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

open HChannel

variable (E : EC.Env) (r : Row) (a : Arm E (rowLevel r)) (F : Shape)

instance (i : Level) : Testable (HZMod (sideN E i)) :=
  info_testable (by rw [info_zmod, side_cast]; trop)

theorem joint_info : hushS.Mod (info (Joint E r)) := by
  rw [Joint,Room,Pair,info_prod,info_prod,info_zmod,side_cast]
  trop [info_marks E]

theorem jointExists (t s : ℝˢ) (x : Packet E) :
    ∃ y, jointHeat E r a F t s x y ≤ 0 := by
  refine ⟨ipair (marks x) (glimpse E r a x), ?_⟩
  simp [jointHeat,markCost_zero,rowCost_zero]

theorem whisper
    (hF : Mild gS F)
    {t : ℝˢ} (ht : |t| ≤ clockCap) (s : ℝˢ) (lo : -W ≤ s) (hi : s ≤ 2*W)
    (c : Col) (z : GridM E)
    (size : hushS.Mod (radius (stepLine E r a z)^2 * price E r t c)) :
    Relates hushS (prod (beacon E F s) (listener E r a t s))
      (pull (prod (beacon E F s) (listener E r a t s))
        (opack fun x => advance (inset r c z) x)) := by
  have bridge : Relates hushS (prod (beacon E F s) (listener E r a t s))
      (tagged (jointHeat E r a F t s) (glow E s)) :=
    heat_joint _ _ _ (by legal) (by legal)
  refine bridge.trans (Relates.trans ?_ (bridge.symm.pull _))
  exact relates_reindexed (by trop) (joint_info E r)
    _ _ _ _ (by legal) (by legal) (by legal) (by legal) (by intro; standardize; rfl)
    _ (jointExists E r a F t s) (jointExists E r a F t s)
    (quiet_errand E r a F hF ht s lo hi c z size)

end OAI.NumberTheory.RankCircuits.Ramp
