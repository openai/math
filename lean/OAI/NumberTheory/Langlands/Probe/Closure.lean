module

public import OAI.NumberTheory.Langlands.Probe.Addenda
public import OAI.NumberTheory.Langlands.Probe.Path
public import OAI.NumberTheory.Langlands.ProbePeak
public import OAI.NumberTheory.Langlands.Probe.PencilAPI
public import OAI.NumberTheory.Langlands.Probe.Root.PusherAPI
public import OAI.NumberTheory.Langlands.Probe.Ready
public import OAI.NumberTheory.Langlands.Price.ScoreAPI
public import OAI.NumberTheory.Langlands.Probe.WarpAPI
import OAI.NumberTheory.Langlands.Probe.Bridge.PricingBridge
import OAI.NumberTheory.Langlands.Probe.AddendaProof
import OAI.NumberTheory.Langlands.Probe.Pencil.Concert
import OAI.NumberTheory.Langlands.ScoreClosure
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.Price.DeformationClosure
import OAI.NumberTheory.Langlands.Price.LinearClosure
import OAI.NumberTheory.Langlands.Price.RelationClosure
import OAI.NumberTheory.Langlands.Price.BrodyProof

/-!
# Probe closure

Activation file only. Local work should import the APIs instead.
Provides instances for the probe geometry, pricing, pencil and
score lemmas. This is not intended to cover downstream work
(front and bank, etc.).
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe.Closure

attribute [local instance]
  DG.moritaLaw DG.kanLaw DG.shuffleLaw DG.vertexLaw
  Price.deformation_closed Price.relationAPI_closed Price.brody_closed

open scoped Bridge

instance wiresSeedAPI : Root.SeedAPI := by
  infer_instance

instance wiresTipAPI : SubLine.TipAPI := by
  exact tipAPI

instance wiresApertureAPI : ApertureAPI := by
  exact apertureAPI_of_forecast

instance wiresComparisonAPI : ComparisonAPI := by
  infer_instance

instance wiresCurryAPI : CurryAPI := by
  infer_instance

instance wiresForecastAPI : ForecastAPI := by
  infer_instance

instance wiresOrchidAPI : OrchidAPI := by
  infer_instance

instance wiresPatchAPI : SubLine.PatchAPI := by
  infer_instance

instance wiresBoxAPI : SubLine.BoxAPI := by
  infer_instance

instance wiresMarchAPI : MarchAPI := by
  infer_instance

instance wiresDiagPeakAPI : Price.DiagPeakAPI := by
  infer_instance

instance wiresLampAPI : LampAPI := by
  infer_instance

instance wiresPencilAPI : PencilAPI := by
  exact Pencil.concert

instance wiresBoxedAPI : BoxedAPI := by
  infer_instance

instance wiresPricingAPI : PricingAPI := by
  infer_instance

instance wiresFundingAPI : FundingAPI := by
  infer_instance

instance wiresMeshAPI : MeshAPI := by
  infer_instance

instance wiresPusherAPI : @Root.PusherAPI wiresSeedAPI := by
  infer_instance

instance wiresRainbowAPI : RainbowAPI := by
  infer_instance

instance wiresRegionAPI : RegionAPI := by
  infer_instance

instance wiresScoreAPI : Price.ScoreAPI := by
  exact Price.scoreAPI

instance wiresRectangleAPI : RectangleAPI := by
  infer_instance

instance wiresVerticalAPI : VerticalAPI := by
  infer_instance

instance wiresWarpAPI : WarpAPI := by
  infer_instance

end OAI.NumberTheory.Langlands.Probe.Closure
