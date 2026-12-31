module

public import OAI.NumberTheory.Langlands.ProbeBlend
public import OAI.NumberTheory.Langlands.ProbeUpper
public import OAI.NumberTheory.Langlands.Trails
public import OAI.NumberTheory.Langlands.Probe.Nursery
public import OAI.NumberTheory.Langlands.Spray
public import OAI.NumberTheory.Langlands.Probe.Comparison
public import OAI.NumberTheory.Langlands.Probe.KernelSeed
public import OAI.NumberTheory.Langlands.Probe.Rainbow
public import OAI.NumberTheory.Langlands.PeakProof
public import OAI.NumberTheory.Langlands.Probe.PusherProof
public import OAI.NumberTheory.Langlands.Probe.Fire
public import OAI.NumberTheory.Langlands.Probe.MillPrice
public import OAI.NumberTheory.Langlands.Probe.TowerClosure

/-!
# Probe geometry (conditional integration)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe.Bridge
open DG

attribute [scoped instance] curryAPI warpAPI boxAPI patchAPI regionAPI marchAPI orchidAPI boxedAPI
  rectangleAPI seedAPI

end OAI.NumberTheory.Langlands.Probe.Bridge

/-!
# Probe pricing (conditional integration)
-/

namespace OAI.NumberTheory.Langlands.Probe.Bridge
open DG Root

attribute [scoped instance] comparison meshAPI_of_forecast fundingAPI_of_forecast lampAPI rainbowAPI
  pusherAPI Price.diagPeakAPI

variable [MoritaLaw] [VertexLaw.{0}] [ShuffleLaw] [Price.Deformation]
  [Price.LinearDisk] [Price.RelationAPI]

scoped instance : ForecastAPI := Ready.api (fun d => (atlas firefly d).ready)
scoped instance [Price.Brody] : VerticalAPI := verticalAPI_of_atlas (atlas firefly)

end OAI.NumberTheory.Langlands.Probe.Bridge

namespace OAI.NumberTheory.Langlands.Probe.Bridge

scoped instance [Price.Brody] [Price.RelationAPI] [Price.DiagPeakAPI]
    [MarchAPI] [ForecastAPI] [BoxedAPI] : PricingAPI := pricingAPI tower

open DG in
theorem prices [MoritaLaw] [VertexLaw.{0}] [ShuffleLaw] [Price.Deformation]
    [Price.LinearDisk] [Price.RelationAPI] [Price.Brody] :
    ComparisonAPI ∧ ForecastAPI ∧ PricingAPI ∧ MeshAPI ∧ FundingAPI ∧ VerticalAPI := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> infer_instance

end OAI.NumberTheory.Langlands.Probe.Bridge
