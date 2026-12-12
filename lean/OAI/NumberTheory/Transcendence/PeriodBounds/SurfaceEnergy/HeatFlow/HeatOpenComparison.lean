module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatUniformRegularity
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatComparisonPrinciple
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatSubcaloricComparison
import OAI.NumberTheory.Transcendence.Schanuel.CAT.Disk

/-!
# Comparison on open regions
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

variable {k : Kind}

lemma sketch {m : Face k} {s D}
    (h : Subcaloric (canvas m s) m.w (fun t => D t ∘ m.c)) :
    Sketch m s D := by
  refine ⟨h, ?_⟩
  intro K hs hk t ht
  let W := canvas m K
  have wm : MeasurableSet W := (coordinateImage_compact hk).measurableSet
  let μ := volume.restrict W
  let ν := μ.withDensity (m.g.dye m.c)
  have int : Integrable (D t ∘ m.c) ν := by
    have hd := ((m.g.dye_cont m.c).mono coordinateImage_source).aemeasurable wm (μ := volume)
    have he : ∀ᵐ z ∂μ, m.g.dye m.c z < ∞ := .of_forall fun _ => ENNReal.ofReal_lt_top
    have dw : ContinuousOn (fun z => (m.g.dye m.c z).toReal) W :=
      (m.w_cont.mono coordinateImage_source).congr (fun _ _ => ENNReal.toReal_ofReal (sq_nonneg _))
    apply (integrable_withDensity_iff_integrable_smul₀' hd he).mpr
    exact IntegrableOn.continuousOn_mul dw
      (h.slice (image_mono hs) (coordinateImage_compact hk) ht) (coordinateImage_compact hk)
  have e : m.g.area.restrict K = ν.map m.c :=
    by simpa only [W,Function.id_comp,coordinateImage_image] using
      m.g.tints_area.restrict_image continuous_id m.c wm coordinateImage_source
        (m.c.injOn.mono coordinateImage_source)
  have push : (m.g.area.restrict K).map m.ch = ν := by
    have ae : AEMeasurable m.c ν :=
      ((m.c.continuousOn.mono coordinateImage_source).aemeasurable wm (μ := volume)).mono_ac
        (withDensity_absolutelyContinuous ..)
    rw [e,AEMeasurable.map_map_of_aemeasurable m.continuous.measurable.aemeasurable ae]
    have w : ∀ᵐ z ∂ν, z ∈ W :=
      (withDensity_absolutelyContinuous ..).ae_le (ae_restrict_mem wm)
    exact (Measure.map_congr (show m.ch ∘ m.c =ᵐ[ν] id from
      w.mono fun _ hz => m.chc (coordinateImage_source hz))).trans Measure.map_id
  rw [←push] at int
  simpa [IntegrableOn,Function.comp_def] using int.comp_measurable m.continuous.measurable

lemma coordinateImage_open {m : Face k} {s} (hs : IsOpen s) : IsOpen (canvas m s) :=
  m.c.symm.isOpen_image_of_subset_source hs (fun _ _ => m.tch _)

universe u

@[expose] def Stands (m : Face k) {X : Type*} [MetricSpace X] [WSpace X] [Space X]
    (s) (F : ℝ → k.Plane → X) :=
  Warm (canvas m s) m.w (fun t => F t ∘ m.c)

variable
  {X : Type u} [MetricSpace X] [WSpace X] [Space X]
  [CompleteSpace X] [DiskSpace X] [PureSpace X]
  (m : Face k)

omit [CompleteSpace X] [DiskSpace X] [PureSpace X] in
lemma Stands.const {B : Form X} (hb : B.Valid) (z : X) (s) :
    Stands m s (fun _ _ => z) :=
  .stationary (WHolo.const _ _) (LocallyLipschitz.const _).locallyLipschitzOn
    (m.w_cont.mono coordinateImage_source) (fun _ hz => m.w_pos (coordinateImage_source hz)) hb

lemma Stands.sketch [Comparison.{u}] {m : Face k} {s} (hs : IsOpen s)
    {F G : ℝ → k.Plane → X} (h : Stands m s F) (g : Stands m s G) :
    Sketch m s (fun t x => dist (F t x) (G t x)^2) :=
  Heat.sketch (Comparison.compare (coordinateImage_open hs) h g)

variable [Keel]
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
  [IsSurface S] [BorelSpace S]
  {p : k.Plane → S} {g : ConformalMetric S}
  {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} (hr : Ready g B ρ)
  {f} (hf : Test g B ρ f) {F} (h : HeatPath g B ρ f F)
include hr hf h

lemma HeatPath.stands (s) : Stands m s F :=
  warm_sheet hr hf h m.c coordinateImage_source (fun _ hz =>
    (weight_sq m.c m.fits (coordinateImage_source hz)).symm)

lemma HeatPath.shift (a : k.Plane ≃ᵢ k.Plane) (ha : Hol a) (s) :
    Stands m s (fun t x => F t (a x)) := by
  obtain ⟨c,hc,eq,w⟩ := shift_sheet m.c a ha
  change Warm _ _ (fun t => F t ∘ a ∘ m.c)
  rw [←eq]
  exact warm_sheet hr hf h c (hc ▸ coordinateImage_source) (fun _ hz =>
    ((weight_sq m.c m.fits (coordinateImage_source hz)).symm.trans (w (coordinateImage_source hz))))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
