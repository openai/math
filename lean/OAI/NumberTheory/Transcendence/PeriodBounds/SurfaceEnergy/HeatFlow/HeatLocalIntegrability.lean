module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatL2Distance
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatCompactRestrictions

/-!
# TiltedLaw on a page
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

universe u
variable
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
  [IsSurface S] [BorelSpace S]
  {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
  {p : T → S} {g : ConformalMetric S}
  {X : Type u} [MetricSpace X] {ρ : deck p →* (X ≃ᵢ X)}
  {f h : T → X} {K : Set ℂ}
  (i : Page p) (hc : Coast g p)

omit [IsSurface T] in
lemma Square.seen (hf : Square g ρ f) :
    AEStronglyMeasurable (f ∘ i.c) (volume.restrict i.t.source) := by
  have ht := hf.patch i.t.target i.t.open_target (i.c ∘ i.t.symm)
    (i.c.continuousOn.comp i.t.continuousOn_symm (fun _ hx => i.sub (i.t.map_target hx)))
    (fun x hx => (i.value _).symm.trans (i.t.right_inv hx))
  let μ := volume.restrict i.t.source
  let ν := μ.withDensity (g.dye i.t)
  have hm := i.t.open_source.measurableSet
  have hae : AEMeasurable i.t ν :=
    (i.t.continuousOn.aemeasurable hm).mono_ac (withDensity_absolutelyContinuous _ _)
  have hc : g.area.restrict i.t.target = ν.map i.t := by
    rw [← i.t.image_source_eq_target]
    exact g.tints_area.restrict_image continuous_id i.t hm .rfl i.t.injOn
  rw [hc] at ht
  have hv : μ ≪ ν := by
    refine withDensity_absolutelyContinuous' ((g.dye_cont i.t).aemeasurable hm)
      ((ae_restrict_mem hm).mono fun z hz => ?_)
    exact (ENNReal.ofReal_pos.mpr (pow_pos (g.pos i.t hz) _)).ne'
  apply ((ht.comp_aemeasurable hae).mono_ac hv).congr
  filter_upwards [ae_restrict_mem hm] with z hz
  simp [i.t.left_inv hz]

include hc
omit [IsSurface S] [BorelSpace S] [IsSurface T] in
lemma Square.apart (hf : Square g ρ f) (hh : Square g ρ h) :
    apart (f ∘ i.c) (h ∘ i.c) = fun z => gap p f h (i.t z) ^ 2 := by
  ext z
  rw [i.value, gap_apply hc.reg hf.eqv hh.eqv]
  rfl

omit [IsSurface T] in
lemma Square.fog (hf : Square g ρ f) (hk : IsCompact K) (hs : K ⊆ i.t.source) :
    TiltedLaw K (f ∘ i.c) := by
  obtain ⟨h,hh,j⟩ := hf.reference
  apply (Heat.fog hk ((hh.continuous hc.reg.cover.continuous).comp_continuousOn
    (i.c.continuousOn.mono (hs.trans i.sub)))).close ((hf.seen i).mono_set hs)
  rw [hf.apart i hc (adm_square hc.reg.cover.continuous hh)]
  obtain ⟨_,_,h⟩ := unweigh i.t g hs hk
  exact (h _ j.integrableOn (fun _ => sq_nonneg _)).1

lemma Square.lifted [Window.{u}] {ι : Type*} {l : Filter ι} {F : ι → T → X}
    (hf : Square g ρ f) (ha : ∀ᶠ a in l, Square g ρ (F a))
    (hl : Tendsto (fun a => d₂ g p (F a) f) l (𝓝 0)) (hk : IsCompact K) (hs : K ⊆ i.t.source) :
    Lifted K l (fun a => F a ∘ i.c) (f ∘ i.c) := by
  obtain ⟨C,hC,h⟩ := unweigh i.t g hs hk
  refine ⟨hf.fog i hc hk hs, ha.mono fun _ h => h.fog i hc hk hs, ?_⟩
  have t : Tendsto (fun a => C * d₂ g p (F a) f ^ 2) l (𝓝 0) := by
    simpa using (hl.pow 2).const_mul C
  refine squeeze_zero' (.of_forall fun a => integral_nonneg fun _ => sq_nonneg _) ?_ t
  filter_upwards [ha] with a ha
  rw [ha.apart i hc hf, d₂_sq]
  have hf := ha.gap_int hc hf
  exact (h _ hf.integrableOn (fun _ => sq_nonneg _)).2.trans
    (mul_le_mul_of_nonneg_left (setIntegral_le_integral hf (.of_forall fun _ => sq_nonneg _)) hC)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
