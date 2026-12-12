module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatLowerSemicontinuity
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatLocalDensities

/-!
# Assembly: local lower semicontinuity
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

/-- Instance-friendly version of `MetricVelocity.Foundations`. -/
class Glass : Prop where
  pulse : MetricVelocity.Foundations.{0,0}

universe u

theorem LocalLSC.of_prerequisites
    [Rope.{u}] [Glass] [Hull] [Ink.{u}] [MeshCosts.Wash.{u}]
    [FieldRecovery.PairedData.{u}] [FieldRecovery.Echo.{u}] [FieldRecovery.ExistenceOfSamples.{u}] :
    LocalLSC.{u} where
  lower := by
    intro S _ _ _ _ _ T _ _ _ g p hp hq X _ _ _ _ _ _ B ρ hb hm s hs
    have := hp.connected
    have ne (f : T → X) : Nonempty X := Nonempty.map f inferInstance
    exact {
      gap_apply := fun _ _ hf hh _ hx => hf.gap_eq hp hh hx
      integrable := fun _ _ hf hh _ hk hc => square_gap_on hp hq g hs hf hh hk hc
      cost := fun _ => drip hp hq hs hb.toLocal hm
      unique := fun f _ hf _ he _ _ hm hn =>
        letI := ne f
        CostOn.unique hp hs (CostOn.congr hp hs (ease hb.toLocal) hf he hm) hn
      global := fun f he hf =>
        letI := ne f
        ⟨⟨fun γ x _ => he γ x,fun c => (hf c).mono inter_subset_left⟩,
          fun c w hw hm' hj _ =>
            ((MeshCosts.Wash.bills hb.toLocal).hasPaste hp hq hm he hf).1 c w hw hm' hj⟩
      lower := fun _ h hf hh hl _ _ hm hn =>
        letI := ne h
        pay_lower Glass.pulse hb (ease hb.toLocal) hp hq hs hf hh hl hm hn
    }

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
