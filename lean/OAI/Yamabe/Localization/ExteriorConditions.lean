module

public import OAI.Yamabe.Localization.SeamBounds
public import OAI.Yamabe.Localization.CapRegularity
public import OAI.Yamabe.TorusCap.Chambers.Basic
public import OAI.Yamabe.TorusCap.SlopeLabels
public import OAI.Yamabe.CountTransfer.Sectors
public import OAI.Yamabe.TorusCap.DiskBundle.SpinEquation
public import OAI.Yamabe.Gauge.MonopoleMap
public import OAI.Yamabe.TorusCap.Boundary.CollarTraceDefinitions

/-!
Compactness and orbit distance conditions for solutions on the exterior and for pairs
satisfying the transmission condition.
-/

namespace OAI

set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 8

@[expose] public section
noncomputable section

namespace Yamabe.Localization.Seam

open Manifolds Monopole TorusCap Gauge
open TorusCap.Boundary.Collar
open Filter Topology

section
variable (s : CountTransfer) (e : FramedBundle s.exterior Tor3 SpinGaugeGroup) [Fact (e.bundle.Regular ⊤)]

/-- Guarded solution of an exterior test. -/
structure ExteriorSolution (ρ : ℝ) (θ : TorusAngles)
    (x : ConfigurationSpace e.bundle (gaugeOrder + 1)) : Prop where
  memAlcove : θ ∈ Chambers.alcove
  strictBounds : ExteriorBounds s e ρ θ (configuration x)
  sol : monopoleMap e.bundle s.exteriorEquation gaugeOrder x = 0
  seam : Supported θ (TangentialTrace.coeTrace.symm (configurationTrace s.exteriorCollar e (gaugeOrder + 1) x))

/-- Guarded solution of a transmission problem. -/
structure TransmissionSolution (ρ : ℝ) (p : FillingSide) (φ : TorusAngles) (h : ℝ)
    (x : ConfigurationSpace e.bundle (gaugeOrder + 1)) (y : ConfigurationSpace (1 : Bundle DiskBundle SpinGaugeGroup) (gaugeOrder + 1)) : Prop where
  parameterRange : h ∈ Set.Icc 0 1
  strictBounds : TransmissionBounds s e ρ p φ (configuration x) (configuration y)
  solvesExterior : monopoleMap e.bundle s.exteriorEquation gaugeOrder x = 0
  solvesCap : monopoleMap 1 (DiskBundle.equation (s.slope p)) gaugeOrder y = 0
  seam : Transmission φ h (TangentialTrace.coeTrace.symm (configurationTrace s.exteriorCollar e (gaugeOrder + 1) x))
    (TangentialTrace.coeTrace.symm (configurationTrace (DiskBundle.tube (s.slope p)) (DiskBundle.framedSpinBundle (s.slope p) φ) (gaugeOrder + 1) y))

/-- Compactness modulo gauges fixing the boundary and freeness of the gauge action. -/
structure ExteriorCompactness (ρ : ℝ) : Prop where
  free {θ x} : ExteriorSolution s e ρ θ x → ∀ g, (configurationAction e.bundle (gaugeOrder + 1)).act g x = x → g = 1
  compact (θ : ℕ → TorusAngles) (x : ℕ → ConfigurationSpace e.bundle (gaugeOrder + 1)) :
    (∀ n, ExteriorSolution s e ρ (θ n) (x n)) →
    ∃ θ' x', ExteriorSolution s e ρ θ' x' ∧
    ∃ f : ℕ → ℕ, StrictMono f ∧ Tendsto (θ ∘ f) atTop (𝓝 θ') ∧
    ∃ g : ℕ → SobolevGaugeGroup e.bundle (gaugeOrder + 2),
      (∀ n z, g n (s.exteriorCollar.centralSlice z) = 1) ∧
      Tendsto (fun n => (configurationAction e.bundle (gaugeOrder + 1)).act (g n) (x (f n))) atTop (𝓝 x')

/-- Exterior compactness, freeness and proximity to the reference configuration on the cap. -/
structure TransmissionCompactness (ρ ε : ℝ) (p : FillingSide) (φ : TorusAngles) : Prop where
  free {h x y} : TransmissionSolution s e ρ p φ h x y → ∀ g, (configurationAction e.bundle (gaugeOrder + 1)).act g x = x → g = 1
  near {h x y} : TransmissionSolution s e ρ p φ h x y →
    NearCap (s.slope p) φ ε
      (TangentialTrace.coeTrace.symm (configurationTrace s.exteriorCollar e (gaugeOrder + 1) x))
      (TangentialTrace.coeTrace.symm (configurationTrace (DiskBundle.tube (s.slope p)) (DiskBundle.framedSpinBundle (s.slope p) φ) (gaugeOrder + 1) y)) y
  compact (h : ℕ → ℝ) (x : ℕ → ConfigurationSpace e.bundle (gaugeOrder + 1))
      (y : ℕ → ConfigurationSpace (1 : Bundle DiskBundle SpinGaugeGroup) (gaugeOrder + 1)) :
    (∀ n, TransmissionSolution s e ρ p φ (h n) (x n) (y n)) →
    ∃ h' x' y', TransmissionSolution s e ρ p φ h' x' y' ∧
    ∃ f : ℕ → ℕ, StrictMono f ∧ Tendsto (h ∘ f) atTop (𝓝 h') ∧
    ∃ (g : ℕ → SobolevGaugeGroup e.bundle (gaugeOrder + 2)) (k : ℕ → SobolevGaugeGroup (1 : Bundle DiskBundle SpinGaugeGroup) (gaugeOrder + 2)),
      (∀ n z, g n (s.exteriorCollar.centralSlice z) = 1) ∧
      (∀ n z, k n ((DiskBundle.tube (s.slope p)).centralSlice z) = 1) ∧
      Tendsto (fun n => (configurationAction e.bundle (gaugeOrder + 1)).act (g n) (x (f n))) atTop (𝓝 x') ∧
      Tendsto (fun n => (configurationAction (1 : Bundle DiskBundle SpinGaugeGroup) (gaugeOrder + 1)).act (k n) (y (f n))) atTop (𝓝 y')
end

/-- Regularity/invariance of the exterior clamp. -/
structure OrbitDistanceControl (s : CountTransfer) : Prop where
  continuous (e : FramedBundle s.exterior Tor3 SpinGaugeGroup) [Fact (e.bundle.Regular ⊤)] :
    s.Sector e → Continuous (fun x : ConfigurationSpace e.bundle (gaugeOrder + 1) => s.clamp e.bundle (configuration x))
  invariant (e : FramedBundle s.exterior Tor3 SpinGaugeGroup) [Fact (e.bundle.Regular ⊤)] :
    s.Sector e → ∀ g x, s.clamp e.bundle (configuration ((configurationAction e.bundle (gaugeOrder + 1)).act g x)) = s.clamp e.bundle (configuration x)

/-- Localization input to the cap comparison at this stage. -/
structure ExteriorConditions (s : CountTransfer) (ρ ε : ℝ) : Prop where
  clamp : OrbitDistanceControl s
  exterior (e : FramedBundle s.exterior Tor3 SpinGaugeGroup) [Fact (e.bundle.Regular ⊤)] :
    s.Sector e → ExteriorCompactness s e ρ
  transmission (e : FramedBundle s.exterior Tor3 SpinGaugeGroup) [Fact (e.bundle.Regular ⊤)] :
    s.Sector e → ∀ (p : FillingSide) (φ : TorusAngles), φ ∈ (s.slope p).labels → TransmissionCompactness s e ρ ε p φ

end Yamabe.Localization.Seam

end

end

end OAI
