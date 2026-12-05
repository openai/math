module
public import OAI.Yamabe.Localization.SmallEnergyBounds
public import OAI.Yamabe.TorusCap.Boundary.CollarCutDefinitions
public import OAI.Yamabe.Rn.Coordinates

namespace OAI

/-! # CollarSolution configurations -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section
namespace Yamabe.Localization.Seam
open Filter Topology Set Manifolds Monopole TorusCap TorusCap.Boundary.Collar
open scoped Yamabe.NormedInstances

/-- Full cuff from some four-manifold. Only needs energy bounds on the cuff. -/
def CollarSolution (L ε : ℝ) (w : Configuration Cyl) : Prop :=
  ∃ (X : MeasuredManifold.{0} (Rn 4)) (t : Tube X Tor3) (B : FramedBundle X Tor3 SpinGaugeGroup)
    (q : Equation X) (z : Configuration X),
    CollarCompatible t B q ∧ t.side = .both ∧ t.width = 1/4 ∧
    B.bundle.SmoothConfig ⊤ z ∧ q.operator B.bundle z = 0 ∧
    SmallEnergyOn q B.bundle z L ε t.range ∧ cutConfig t B z = w

/-- Narrower open collar. -/
def cuffCore : Set Cyl := Ioo (-(1/5)) (1/5) ×ˢ univ

end Yamabe.Localization.Seam

end

end OAI
