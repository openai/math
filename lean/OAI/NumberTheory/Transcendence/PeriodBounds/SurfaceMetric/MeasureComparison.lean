module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.PastingDensities

/-!
# Comparing painted measures

Densities, change of variables, covering degrees.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Topology Filter Set MeasureTheory
open scoped UpperHalfPlane ENNReal ContDiff Manifold

section

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

theorem measure_le_patches [SecondCountableTopology Y] {μ ν : Measure Y}
    (h : ∀ y : Y, ∃ e : OpenPartialHomeomorph X Y, y ∈ e.target ∧
      ∀ s : Set X, MeasurableSet s → s ⊆ e.source → μ (e '' s) ≤ ν (e '' s)) :
    μ ≤ ν := by
  refine measure_le_local fun y => ?_
  obtain ⟨e,hy,h⟩ := h y
  refine ⟨_, e.open_target.mem_nhds hy, fun a ma ha => ?_⟩
  rw [← (e.symm.leftInvOn.mono ha).image_image]
  exact h _ (measurableSet_image e.symm ma ha)
    (image_subset_iff.mpr fun _ hx => e.map_target (ha hx))

end

variable {T S : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
  [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]

variable {p : T → S} {μ ν : Measure S}

theorem Tile.measurable_image (hp : IsLocalHomeomorph p) (c : Tile T)
    {s : Set ℂ} (hs : MeasurableSet s) (hs' : s ⊆ c.source) :
    MeasurableSet ((p ∘ c) '' s) := by
  borelize T
  rw [image_comp]
  exact (countLift_split hp).image (measurableSet_image c.toOpenPartialHomeomorph hs hs')

namespace Dye

def Meas (D : Dye T) : Prop := ∀ c : Tile T, AEMeasurable (D c) (volume.restrict c.source)

variable {D E : Dye T}

namespace LocalMeasureDensity

section
omit [IsSurface T]

theorem restrict_image (h : D.LocalMeasureDensity p μ) (hp : Continuous p) (c : Tile T)
    {s : Set ℂ} (hs : MeasurableSet s) (hs' : s ⊆ c.source) (hj : InjOn (p ∘ c) s) :
    μ.restrict ((p ∘ c) '' s) = ((volume.restrict s).withDensity (D c)).map (p ∘ c) := by
  have hc := hp.comp_continuousOn (c.continuousOn.mono hs')
  rw [← restrict_withDensity hs]
  ext a ha
  rw [Measure.restrict_apply ha, Measure.map_apply_of_aemeasurable (hc.aemeasurable hs) ha,
    Measure.restrict_apply' hs, inter_comm _ s]
  have hm : MeasurableSet (s ∩ (p ∘ c) ⁻¹' a) := by
    rw [← Subtype.image_preimage_val]
    exact (MeasurableEmbedding.subtype_coe hs).measurableSet_image'
      (hc.domRestrict.measurable ha)
  rw [withDensity_apply _ hm, ← h c hm (inter_subset_left.trans hs') (hj.mono inter_subset_left),
    image_inter_preimage, inter_comm]

theorem lintegral_image (h : D.LocalMeasureDensity p μ) (hp : Continuous p) (c : Tile T)
    {s : Set ℂ} (hs : MeasurableSet s) (hs' : s ⊆ c.source) (hj : InjOn (p ∘ c) s)
    (hd : AEMeasurable (D c) (volume.restrict s))
    {f : S → ℝ≥0∞} (hf : AEMeasurable f (μ.restrict ((p ∘ c) '' s))) :
    ∫⁻ x in (p ∘ c) '' s, f x ∂μ = ∫⁻ z in s, D c z * f (p (c z)) := by
  have hc : AEMeasurable (p ∘ c) ((volume.restrict s).withDensity (D c)) := by
    rw [← restrict_withDensity hs]
    exact (hp.comp_continuousOn (c.continuousOn.mono hs')).aemeasurable hs
  rw [h.restrict_image hp c hs hs' hj] at hf ⊢
  exact (lintegral_map' hf hc).trans (lintegral_withDensity_eq_lintegral_mul₀' hd
    (hf.comp_aemeasurable hc))

end

theorem withDensity (h : D.LocalMeasureDensity p μ) (hp : IsLocalHomeomorph p) (hd : D.Meas)
    {f : S → ℝ≥0∞} (hf : AEMeasurable f μ) :
    LocalMeasureDensity (fun c z => D c z * f (p (c z))) p (μ.withDensity f) := by
  intro c s hs hs' hj
  rw [withDensity_apply _ (c.measurable_image hp hs hs')]
  exact h.lintegral_image hp.continuous c hs hs' hj
    ((hd c).mono_measure (Measure.restrict_mono hs' le_rfl)) hf.restrict

omit [TopologicalSpace S] [BorelSpace S] in
theorem nullSingleton (h : D.LocalMeasureDensity p μ) (hsurj : Function.Surjective p) :
    NullSingletonClass μ := by
  constructor
  intro x
  obtain ⟨y,rfl⟩ := hsurj x
  obtain ⟨c,hz,rfl⟩ := Tile.exists_center y
  simpa using h c (measurableSet_singleton 0) (singleton_subset_iff.mpr hz)
    (injOn_singleton ..)

variable [SecondCountableTopology S]

theorem mono (h : D.LocalMeasureDensity p μ) (k : E.LocalMeasureDensity p ν)
    (hp : IsLocalHomeomorph p) (hsurj : Function.Surjective p)
    (hle : ∀ c : Tile T, D c ≤ᵐ[volume.restrict c.source] E c) : μ ≤ ν := by
  apply measure_le_patches (X := ℂ)
  intro y
  obtain ⟨i,hy⟩ := Port.exists_mem hp hsurj y
  refine ⟨i.e, hy, fun s hs hs' => ?_⟩
  rw [h.port i hs hs', k.port i hs hs']
  exact lintegral_mono_ae (ae_restrict_of_ae_restrict_of_subset (hs'.trans i.sub) (hle i.c))

theorem unique (h : D.LocalMeasureDensity p μ) (k : D.LocalMeasureDensity p ν)
    (hp : IsLocalHomeomorph p) (hsurj : Function.Surjective p) : μ = ν :=
  le_antisymm
    (h.mono k hp hsurj fun _ => Eventually.of_forall fun _ => le_rfl)
    (k.mono h hp hsurj fun _ => Eventually.of_forall fun _ => le_rfl)

theorem eq_measure (h : D.LocalMeasureDensity p μ)
    (hp : IsLocalHomeomorph p) (hsurj : Function.Surjective p) :
    μ = D.measure p :=
  h.unique (Classical.epsilon_spec (p := D.LocalMeasureDensity p) ⟨μ,h⟩) hp hsurj

end LocalMeasureDensity

end Dye

namespace Dye

section Pull

variable {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
  {D : Dye T} {E : Dye U} {f : T → U} {q : U → S}

/-- Simple criterion: agree literally on tiles. -/
theorem LocalMeasureDensity.pull (h : E.LocalMeasureDensity q μ) (hp : IsLocalHomeomorph p)
    (hf : Hol f) (he : p = q ∘ f)
    (hd : ∀ (c : Tile T) (d : Tile U) (_ : ⇑d = f ∘ c) (_ : d.source ⊆ c.source),
      D c =ᵐ[volume.restrict d.source] E d) :
    D.LocalMeasureDensity p μ := by
  subst p
  refine tints_of_port hp fun i s hs hs' => ?_
  have hj : InjOn (q ∘ f ∘ i.c) i.e.source := by
    rw [← Function.comp_assoc, ← i.coe]
    exact i.e.injOn
  let d : Tile U := .ofInjOn (f ∘ i.c) i.e.source i.e.open_source
    (fun _ hz _ hw eq => hj hz hw (congrArg q eq))
    (fun z hz => (hf _).comp _ (i.c.hol (i.sub hz)))
  rw [i.coe, show (q ∘ f) ∘ i.c = q ∘ d from rfl, h d hs hs' (hj.mono hs')]
  symm
  exact lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset hs' (hd i.c d rfl i.sub))

end Pull

end Dye

open OAI.NumberTheory.Transcendence.Exponential.Flow

theorem countLift_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {b : X → Y} (hs : CountLift.Split b) (hb : Measurable b) (ν : Measure Y) :
    (CountLift.lift b ν).map b =
      ν.withDensity (fun y => (b ⁻¹' {y}).encard) := by
  ext a ha
  rw [Measure.map_apply hb ha, withDensity_apply _ ha, CountLift.lift_apply hs ν (hb ha),
    ← lintegral_indicator ha]
  refine lintegral_congr fun y => ?_
  rw [CountLift.fiber, Measure.restrict_apply (hb ha), ← preimage_inter]
  by_cases hy : y ∈ a
  · rw [inter_eq_self_of_subset_right (singleton_subset_iff.mpr hy), indicator_of_mem hy]
    exact Measure.count_apply (hb (measurableSet_singleton y))
  · simp [hy]

variable [SecondCountableTopology S] [T1Space S]
  {N : Type} [TopologicalSpace N] [MeasurableSpace N] [BorelSpace N]
  {b : S → N} {q : T → N} {ν' : Measure N} {D : Dye T}

namespace Dye.LocalMeasureDensity

theorem lift (h : D.LocalMeasureDensity q ν') (hp : IsLocalHomeomorph p) (hb : IsLocalHomeomorph b)
    (he : q = b ∘ p) :
    D.LocalMeasureDensity p (CountLift.lift b ν') := by
  subst q
  refine tints_of_local hp fun c z hz => ?_
  obtain ⟨U,hU,hu,hj⟩ := hb.isLocallyInjective (p (c z))
  refine ⟨_, ((hp.continuous.continuousAt.comp (c.continuousAt hz)) (hU.mem_nhds hu)), ?_⟩
  intro s hs hs' hjs
  have bi : InjOn b ((p ∘ c) '' s) :=
    hj.mono (image_subset_iff.mpr (hs'.trans inter_subset_right))
  rw [CountLift.patch (countLift_split hb) ν'
    (c.measurable_image hp hs (hs'.trans inter_subset_left)) bi, ← image_comp]
  exact h c hs (hs'.trans inter_subset_left) (bi.comp hjs (mapsTo_image ..))

/-- Scaling by the degree (even if only a.e. fixed). -/
theorem map_degree [T1Space N] (h : D.LocalMeasureDensity p μ) (k : D.LocalMeasureDensity q ν')
    (hp : IsLocalHomeomorph p) (hsurj : Function.Surjective p)
    (hb : IsLocalHomeomorph b) (he : q = b ∘ p)
    {d : ℕ∞} (hd : ∀ᵐ x ∂ν', (b ⁻¹' {x}).encard = d) :
    μ.map b = (d : ℝ≥0∞) • ν' := by
  rw [h.unique (k.lift hp hb he) hp hsurj,
    countLift_map (countLift_split hb) hb.continuous.measurable, ← withDensity_const]
  exact withDensity_congr_ae (hd.mono fun _ e => congrArg ENat.toENNReal e)

end Dye.LocalMeasureDensity

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
