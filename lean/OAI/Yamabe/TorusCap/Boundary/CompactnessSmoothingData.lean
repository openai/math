module

public import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeData
public import OAI.Yamabe.Monopole.BackgroundDefs
public import OAI.Yamabe.Monopole.OrdinaryEquation
public import OAI.Yamabe.Monopole.Operator
public import OAI.Yamabe.Localization.CylinderTraceTest
public import OAI.Yamabe.Manifolds.FilterLimit.Space

namespace OAI

/-!
# Temporal gauge smoothing (statement)
-/

@[expose] public section
namespace Yamabe.TorusCap.Boundary.Compactness
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8
set_option autoImplicit false
open Yamabe.Manifolds Yamabe.Monopole Collar TemporalGauge Set Filter

/-- Hypotheses on one side for temporal smoothing. -/
structure TemporalBounds (C : ℝ) (side : Side) (θ : TorusAngles) (z : Configuration Cyl) : Prop where
  reg : SmoothOn 4 z (halfOpen side)
  normal : ∀ x ∈ halfOpen side, (pack (z x)).normal = 0
  op : EqOn (cylinderEquation.operatorWithin 1 z (halfOpen side)) 0 (halfOpen side)
  bounds : ∀ i, ∀ k : ℕ, k ≤ 4 → ∀ x ∈ halfOpen side,
    ‖covIter θ i k (wave θ z x.1) x.2‖ ≤ C

/-- Joint hypotheses including boundary condition. -/
def TemporalGaugePair (C K : ℝ) (zL zR : Configuration Cyl) : Prop :=
  ∃ θ φ : TorusAngles, ‖θ‖ ≤ K ∧ ‖φ‖ ≤ K ∧
    TemporalBounds C .neg θ zL ∧
    TemporalBounds C .pos φ zR ∧
    ∃ u v : TangentialTrace,
      (∀ y, u y = (pack (zL (0,y))).tan) ∧
      (∀ y, v y = (pack (zR (0,y))).tan) ∧
      ∃ tx : Bool, ∃ h ∈ Icc (0:ℝ) 1, Yamabe.Localization.Seam.TraceTest tx φ θ h u v

/-- Conclusion of temporal smoothing on one side. -/
def TemporalGaugeSmooth {I : Type*} (l : Filter I) (side : Side) (z : I → Configuration Cyl) : Prop :=
  (∀ᶠ i in l, SmoothOn ⊤ (z i) (halfOpen side)) ∧
  ∃ z₀ : Configuration Cyl, ∀ x ∈ halfOpen side,
    SmoothWithin ⊤ (FilterLimit.extend₂ z z₀) (univ ×ˢ halfOpen side) ((.limitPoint : FilterLimit l), x)

end Yamabe.TorusCap.Boundary.Compactness

end

end OAI
