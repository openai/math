module

public import OAI.Yamabe.Localization.CylinderEdges
public import OAI.Yamabe.Localization.CapRegularity
public import OAI.Yamabe.TorusCap.BoundaryHolonomyData
public import OAI.Yamabe.Localization.SmallEnergyBounds
public import OAI.Yamabe.TorusCap.DiskBundle.SpinEquation
public import OAI.Yamabe.TorusCap.SlopeLabels
public import OAI.Yamabe.Rn.Coordinates

/-!
Conditions for uniform improvement of the temporal gauge bounds on the seam traces.
-/

namespace OAI

set_option maxSynthPendingDepth 8

@[expose] public noncomputable section

namespace Yamabe.Localization.Seam

open Filter Topology Set Manifolds Monopole TorusCap Gauge TorusCap.Boundary.Collar TorusCap.Boundary.TemporalGauge
open scoped Yamabe.NormedInstances

/-- TemporalGauge guard improvement and transmitted cap proximity,
uniformly in exterior geometry and label for slopes in S. -/
def UniformTraceImprovement (S : Set Slope) (K : Set TorusAngles) (L ρ ε δ : ℝ) : Prop :=
  ∀ (X : MeasuredManifold.{0} (Rn 4))
    {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup} {q : Equation X},
  CollarCompatible t B q → t.side = .neg → t.width = 1 / 4 →
  ∀ {p : Slope} {tx : Bool} {φ θ : TorusAngles} {h : ℝ} {u v : TangentialTrace}
    {x : Configuration X} {y : ConfigurationSpace (1 : Bundle DiskBundle SpinGaugeGroup) (gaugeOrder + 1)},
  p ∈ S → φ ∈ p.labels → θ ∈ K →
  B.bundle.SmoothConfig ⊤ x → q.operator B.bundle x = 0 →
  SmallEnergyOn q B.bundle x L δ t.range →
  (1 : Bundle DiskBundle SpinGaugeGroup).SmoothConfig ⊤ (configuration y) → (DiskBundle.equation p).operator 1 (configuration y) = 0 →
  SmallEnergyOn (DiskBundle.equation p) 1 (configuration y) L δ univ →
  BoundaryConditions tx φ θ h u v ρ t B x (DiskBundle.tube p) (DiskBundle.framedSpinBundle p φ) (configuration y) →
  Sampled δ u →
  tubeSize t B θ x < ε ∧
  tubeSize (DiskBundle.tube p) (DiskBundle.framedSpinBundle p φ) φ (configuration y) < ε ∧
  (tx = true → NearCap p φ ε u v y)

end Yamabe.Localization.Seam

end

end OAI
