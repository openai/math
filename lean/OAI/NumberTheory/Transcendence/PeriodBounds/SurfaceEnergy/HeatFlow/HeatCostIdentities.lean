module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatLocalSemicontinuity
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.MetricChange
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.LipschitzFields

/-!
# Connections
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

universe u

theorem Glass.of_prerequisites (h : MetricVelocity.Foundations.{0,0}) : Glass := ⟨h⟩

theorem Rope.of_prerequisites : Rope.{u} where
  join hf hg _ ht _ := FieldRecovery.meet_local hf hg ht

theorem Ink.of_prerequisites [MeshCosts.CuspComparison.{u}] [MeshCosts.Scale.{u,u}] [MeshCosts.Sway.{u}] : Ink.{u} where
  turn hb i hi _ _ hu hv _ he ha hd _ _ hf hg hfg :=
    MeshCosts.change_flats hb hu hv hf hg he ha hd i.isometry hi hfg

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
