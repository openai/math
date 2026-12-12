module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.MeasureComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DiskStretch

/-!
# Surface area measure
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Topology Filter Set MeasureTheory
open scoped UpperHalfPlane ENNReal ContDiff Manifold

namespace ConformalMetric

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
variable (g : ConformalMetric S)

def dye : Dye S :=
  fun c z => ENNReal.ofReal (g.stretch c z ^ 2)

theorem dye_change : g.dye.Change id g.dye := by
  intro c d
  have hm : IsOpen (c.source ∩ (id ∘ c) ⁻¹' d.target) := (c.trans d.symm).open_source
  filter_upwards [ae_restrict_mem hm.measurableSet] with z hz
  unfold dye
  rw [g.compat c d hz.1 hz.2, mul_pow, ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
  rfl

theorem dye_cont (c : Tile S) : ContinuousOn (g.dye c) c.source :=
  ENNReal.continuous_ofReal.comp_continuousOn ((g.smooth c).continuousOn.pow 2)

theorem dye_meas : g.dye.Meas :=
  fun c => (g.dye_cont c).aemeasurable c.open_source.measurableSet

variable [MeasurableSpace S]

theorem isArea_iff (μ : Measure S) : g.IsArea μ ↔ g.dye.LocalMeasureDensity id μ := by
  constructor
  · exact fun h c s hs hi _ => h c hs hi
  · exact fun h c s hs hi => h c hs hi (c.injOn.mono hi)

variable [IsSurface S] [BorelSpace S]

theorem isArea : g.IsArea g.area :=
  Classical.epsilon_spec
    ⟨_, (g.isArea_iff _).mpr (Dye.change_id_measure g.dye_change)⟩

theorem tints_area : g.dye.LocalMeasureDensity id g.area :=
  (g.isArea_iff _).mp g.isArea

theorem area_unique {μ : Measure S} (h : g.IsArea μ) : μ = g.area :=
  ((g.isArea_iff μ).mp h).unique g.tints_area (Homeomorph.refl S).isLocalHomeomorph
    Function.surjective_id

instance : NullSingletonClass g.area := g.tints_area.nullSingleton Function.surjective_id

instance : IsLocallyFiniteMeasure g.area := by
  constructor
  intro x
  obtain ⟨c,hz,rfl⟩ := Tile.exists_center x
  obtain ⟨s,hs,h₀,hsc⟩ := exists_compact_subset c.open_source hz
  refine ⟨c '' s, ?_, ?_⟩
  · rw [← c.map_nhds_eq hz]; exact image_mem_map (mem_interior_iff_mem_nhds.mp h₀)
  · rw [g.isArea c hs.measurableSet hsc]
    exact ((((g.smooth c).continuousOn.pow 2).mono hsc).integrableOn_compact hs).lintegral_lt_top

theorem area_image_null (c : Tile S) {s : Set ℂ} (hs : MeasurableSet s) (hs' : s ⊆ c.source) :
    g.area (c '' s) = 0 ↔ volume s = 0 := by
  have hm : AEMeasurable (g.dye c) (volume.restrict s) :=
    ((g.dye_cont c).mono hs').aemeasurable hs
  change g.area ((id ∘ c) '' s) = 0 ↔ _
  rw [g.tints_area c hs hs' (c.injOn.mono hs'), lintegral_eq_zero_iff' hm]
  change (volume.restrict s) {z | g.dye c z ≠ 0} = 0 ↔ _
  have h : s ⊆ {z | g.dye c z ≠ 0} :=
    fun _ hz => (ENNReal.ofReal_pos.mpr (pow_pos (g.pos c (hs' hz)) 2)).ne'
  rw [Measure.restrict_apply' hs, inter_eq_self_of_subset_right h]

instance : g.area.IsOpenPosMeasure := by
  constructor
  rintro U hu ⟨x,hx⟩
  obtain ⟨c,hs,rfl,ht⟩ := Tile.exists_disk (hu.mem_nhds hx) one_pos
  have h := g.area_image_null c c.open_source.measurableSet .rfl
  have a : g.area (c '' c.source) ≠ 0 := mt h.mp
    (c.open_source.measure_pos volume (by rw [hs]; exact ⟨0, Metric.mem_ball_self one_pos⟩)).ne'
  exact fun e => a (measure_mono_null
    (image_subset_iff.mpr fun _ hz => ht (c.map_source hz)) e)

theorem area_lintegral (c : Tile S) {s : Set ℂ} (hs : MeasurableSet s) (hs' : s ⊆ c.source)
    {f : S → ℝ≥0∞} (hf : AEMeasurable f (g.area.restrict (c '' s))) :
    ∫⁻ x in c '' s, f x ∂(g.area) =
      ∫⁻ z in s, ENNReal.ofReal (g.stretch c z ^ 2) * f (c z) :=
  g.tints_area.lintegral_image continuous_id c hs hs' (c.injOn.mono hs')
    (((g.dye_cont c).mono hs').aemeasurable hs) hf

variable {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
  {g} {p : T → S} {h : ConformalMetric T}

theorem Pull.tints_area (a : h.Pull g p) (hp : Hol p) (he : IsLocalHomeomorph p) :
    h.dye.LocalMeasureDensity p g.area := by
  refine g.tints_area.pull he hp rfl fun c d e hs => ?_
  filter_upwards [ae_restrict_mem d.open_source.measurableSet] with z hz
  unfold dye
  rw [(pull_iff hp).mp a c z (hs hz), ← e, g.speed_stretch d hz]

variable [MeasurableSpace T] [BorelSpace T]

theorem Pull.area_eq (a : h.Pull g p) (hp : Hol p) (he : IsLocalHomeomorph p) :
    h.area = OAI.NumberTheory.Transcendence.Exponential.Flow.CountLift.lift p g.area := by
  have hi : IsLocalHomeomorph (id : T → T) := (Homeomorph.refl T).isLocalHomeomorph
  exact h.tints_area.unique ((a.tints_area hp he).lift hi he rfl) hi Function.surjective_id

theorem Pull.area_image (a : h.Pull g p) (hp : Hol p) (he : IsLocalHomeomorph p)
    {s : Set T} (hs : MeasurableSet s) (hj : InjOn p s) :
    g.area (p '' s) = h.area s := by
  rw [a.area_eq hp he]
  exact (OAI.NumberTheory.Transcendence.Exponential.Flow.CountLift.patch (countLift_split he) g.area hs hj).symm

end ConformalMetric

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
