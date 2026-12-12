module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatRelaxation
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.UnramifiedCovers
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.BallEstimates

/-!
# Heat estimates from the coast
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

universe u

theorem fleet_coast [Hull] {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    {k : Kind} {p : k.Plane → S} {g : ConformalMetric S} (hp : Fleet k p) (hg : Fits k p g) : Coast g p := by
  refine ⟨Hull.model_reg hp.toModel,hp.hol,?_⟩
  cases k
  · exact Or.inl (hp.flat rfl)
  · exact Or.inr ⟨_,hp,hg⟩

theorem Harbor.of_prerequisites [Hull] [Lub] : Harbor where
  coast := fleet_coast
  finite hc := (Lub.sound hc).area
  scalar hc r f hs := by
    have := hc.reg.base_connected
    obtain ⟨s,grow⟩ := (hs.nonexp (F := fun x => |x|)
      (fun a b => abs_abs_sub_abs_le_abs_sub a b)).growth
    have cont : Continuous f := continuous_iff_continuousAt.mpr
      (fun x => (hs x).continuousAt continuousAt_id)
    refine ((Lub.sound hc).moment s).mono' (cont.pow 2).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (grow x) _

theorem Dry.of_prerequisites [Harbor] [GridBounds.{u}] : Dry.{u} where
  finite hr _ hf := by
    have := (GridBounds.solvent hr.coast hf).bill _ hr.valid.toLocal hr.preserves
    exact measure_lt_top _ _

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
