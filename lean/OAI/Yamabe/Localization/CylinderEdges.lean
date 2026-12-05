module

public import OAI.Yamabe.Localization.CylinderTraceTest
public import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeData

namespace OAI

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Yamabe.Localization.Seam

open Manifolds Monopole TorusCap TorusCap.Boundary.Collar TorusCap.Boundary.TemporalGauge

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X' E' : Type} [TopologicalSpace X'] [Space X'] [Model X' E']
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Boundary traces meet the test and both collars the closed temporal guard.
NormalTube conventions side neg (first), pos (second); here only raw predicates. -/
structure BoundaryConditions (tx : Bool) (φ θ : TorusAngles) (h : ℝ) (u v : TangentialTrace) (ρ : ℝ)
    (t : Tube X Tor3) (B : FramedBundle X Tor3 SpinGaugeGroup) (x : Configuration X)
    (t' : Tube X' Tor3) (B' : FramedBundle X' Tor3 SpinGaugeGroup) (x' : Configuration X') : Prop where
  test : TraceTest tx φ θ h u v
  parameterRange : h ∈ Set.Icc 0 1
  exteriorTrace : ⇑u = configurationPointwiseTrace t B x
  capTrace : ⇑v = configurationPointwiseTrace t' B' x'
  exteriorSize : tubeSize t B θ x ≤ ρ
  capSize : tubeSize t' B' φ x' ≤ ρ

end Yamabe.Localization.Seam

end

end

end OAI
