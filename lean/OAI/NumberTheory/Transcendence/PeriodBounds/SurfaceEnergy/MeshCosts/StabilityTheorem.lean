module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FaceLimitUniqueness
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.ClosedTotals
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.RefinementLimits
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FacewiseStability

/-!
# Lighting the flame
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

universe u v

theorem Flame.of_prerequisites
    [SweepEstimates.{u,v}] [RecoveryEstimates.{u,v}] [LimitExistence.{u,v}] [CuspComparison.{v}] [AreaApproximation.{max u v}]
    [Mint.{max u v}] [SurfaceValidity.{max u v}] [Pan.{v}] [Pan.{max u v}] [Comb.{v}]
    [Scale.{v,v}] [Scale.{max u v,max u v}] [Sealed.{max u v,max u v}] :
    Flame.{u,v} where
  light {κ X} _ _ _ _ _ _ {B} hB {U o} _ hU := by
    have up := SweepEstimates.up U o
    have := up.complete
    have := up.disk hU
    have := up.pure hU
    have k := RecoveryEstimates.light U o
    obtain ⟨C,c,p⟩ := LimitExistence.rise hB hU
    obtain ⟨d,s⟩ := p.smoke k
    obtain ⟨D,hD,eq⟩ := Mint.make (s.letter k p c)
    have burn := (s.congr (eq (s.stays k p.stage))).burns k hD.toLocal
    exact ⟨D,SurfaceValidity.valid hD,burn,fun _ h => burn.smolders.iff_mapsTo k hD.toLocal h.toLocal⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
