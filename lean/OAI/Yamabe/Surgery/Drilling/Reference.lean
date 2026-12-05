module

public import OAI.Yamabe.Localization.HybridGeometry
public import OAI.Yamabe.Rn.Coordinates
public import OAI.Yamabe.Manifolds.Riemannian.Metric
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Surgery.Drilling.CapChart

namespace OAI

/-!
# Drill augmentation interface

A family member `b'` obtained by activation and taper, relative to the
pure calibrated model `b`, recording facts for geometric corridor/core
holonomy estimates.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8
@[expose] public noncomputable section

namespace Yamabe.Surgery.Drilling
open Set Manifolds _root_.OAI.Yamabe.Localization
open scoped Yamabe.NormedInstances

venue X E4

structure Augmented (c : AmbientCapPoint → X) (act tap : ℝ) (θ : Solder AmbientCapPoint E4)
    (b b' : HybridGeometry X) : Prop where
  act_mem : act ∈ Icc (0:ℝ) 1
  ready : act = 1 ∨ tap ≤ 0
  inside : ∀ w : AmbientCapPoint, ‖w.1‖ ≤ 7 → b'.σ (c w) = 1 - act
  outside : ∀ x ∉ c '' {w : AmbientCapPoint | ‖w.1‖ < 8}, b'.σ x = 1
  ak : b'.kahlerData = b.kahlerData
  same : ∀ x ∉ c '' {w : AmbientCapPoint | ‖w.1‖ < 6}, b'.g x = b.g x
  same_of_le : tap ≤ 0 → b'.g = b.g
  pull : ∀ w : AmbientCapPoint, ‖w.1‖ < 10 → Riemannian.pull c b'.g w = θ.metric w

end Yamabe.Surgery.Drilling

end

end OAI
