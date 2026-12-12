module

public import OAI.Yamabe.Localization.ExteriorConditions
public import OAI.Yamabe.Localization.GuardedSolutions
public import OAI.Yamabe.CountTransfer.Compatibility

/-!
Configurations on the exterior and cap, their boundary traces and the conditions for solving
the paired equations.
-/

namespace OAI

set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 8

namespace Yamabe.Localization.Seam.PairEstimates

open Manifolds Monopole TorusCap Gauge TorusCap.Boundary.Collar TorusCap.Boundary.TemporalGauge
open Filter Topology
open scoped Yamabe.NormedInstances

@[expose] public section

noncomputable section

/-- Data for a family of exterior or transmission problems. For the exterior test one includes
an auxiliary cap. -/
structure PairedProblem where
  s : CountTransfer
  e : FramedBundle s.exterior Tor3 SpinGaugeGroup
  p : FillingSide
  φ : TorusAngles
  ρ : ℝ
  pos : 0 < ρ
  compatible : s.Compatible
  clampOK : OrbitDistanceControl s
  fact : Fact (e.bundle.Regular ⊤)
  sector : s.Sector e
  label : φ ∈ (s.slope p).labels

-- Constant cap spaces
abbrev trivialCapBundle := (1 : Bundle DiskBundle SpinGaugeGroup)
abbrev CapConfigurations := ConfigurationSpace trivialCapBundle (gaugeOrder + 1)
abbrev CapGaugeGroup := SobolevGaugeGroup trivialCapBundle (gaugeOrder + 2)
abbrev capAct : CapGaugeGroup → CapConfigurations → CapConfigurations :=
    (configurationAction trivialCapBundle (gaugeOrder + 1)).act

namespace PairedProblem

variable (P : PairedProblem)

-- Should only trigger on projections.
attribute [instance] PairedProblem.fact

abbrev ExteriorSpace := ConfigurationSpace P.e.bundle (gaugeOrder + 1)
abbrev ExteriorGaugeGroup := SobolevGaugeGroup P.e.bundle (gaugeOrder + 2)
abbrev actE : P.ExteriorGaugeGroup → P.ExteriorSpace → P.ExteriorSpace :=
    (configurationAction P.e.bundle (gaugeOrder + 1)).act

abbrev tubeE := P.s.exteriorCollar
abbrev tubeC := DiskBundle.tube (P.s.slope P.p)
abbrev cap := DiskBundle.framedSpinBundle (P.s.slope P.p) P.φ
abbrev qC := DiskBundle.equation (P.s.slope P.p)

def dirE (g : P.ExteriorGaugeGroup) : Prop := ∀ z, g (P.tubeE.centralSlice z) = 1
def dirC (k : CapGaugeGroup) : Prop := ∀ z, k (P.tubeC.centralSlice z) = 1

def clamp (x : P.ExteriorSpace) : ℝ := P.s.clamp P.e.bundle (configuration x)
def exteriorSize (θ : TorusAngles) (x : P.ExteriorSpace) : ℝ :=
    tubeSize P.tubeE P.e θ (configuration x)
def capSize (y : CapConfigurations) : ℝ := tubeSize P.tubeC P.cap P.φ (configuration y)

def exteriorTrace (x : P.ExteriorSpace) : TangentialTrace :=
    TangentialTrace.coeTrace.symm (configurationTrace P.tubeE P.e (gaugeOrder + 1) x)
def capTrace (y : CapConfigurations) : TangentialTrace :=
    TangentialTrace.coeTrace.symm (configurationTrace P.tubeC P.cap (gaugeOrder + 1) y)

def solvesExterior (x : P.ExteriorSpace) : Prop :=
    monopoleMap P.e.bundle P.s.exteriorEquation gaugeOrder x = 0
def solvesCap (y : CapConfigurations) : Prop := monopoleMap trivialCapBundle P.qC gaugeOrder y = 0

/-- Paired Sobolev solutions of transmission (`tx = true`) or supported
(`tx = false`) test, in **closed** guards. -/
structure Solves (tx : Bool) (θ : TorusAngles) (h : ℝ) (x : P.ExteriorSpace)
    (y : CapConfigurations) : Prop where
  memAlcove : θ ∈ Chambers.alcove
  parameterRange : h ∈ Set.Icc 0 1
  solvesExterior : P.solvesExterior x
  solvesCap : P.solvesCap y
  test : TraceTest tx P.φ θ h (P.exteriorTrace x) (P.capTrace y)
  clamp : P.clamp x ≤ 0
  exteriorSize : P.exteriorSize θ x ≤ P.ρ
  capSize : P.capSize y ≤ P.ρ

/-- Smooth in the given gauge. -/
def SmoothPair (x : P.ExteriorSpace) (y : CapConfigurations) : Prop :=
  P.e.bundle.SmoothConfig ⊤ (configuration x) ∧ trivialCapBundle.SmoothConfig ⊤ (configuration y)

/-- Desired improvement of closed guards, freeness and proximity. -/
structure StrictBounds (ε : ℝ) (tx : Bool) (θ : TorusAngles) (x : P.ExteriorSpace)
    (y : CapConfigurations) : Prop where
  clamp : P.clamp x < 0
  exteriorSize : P.exteriorSize θ x < P.ρ
  capSize : P.capSize y < P.ρ
  free : ∀ g, P.actE g x = x → g = 1
  near : tx = true → NearCap (P.s.slope P.p) P.φ ε (P.exteriorTrace x) (P.capTrace y) y

end PairedProblem
end
end

end Yamabe.Localization.Seam.PairEstimates

end OAI
