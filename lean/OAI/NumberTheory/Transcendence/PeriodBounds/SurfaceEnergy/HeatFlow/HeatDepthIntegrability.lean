module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatL2Distance

/-!
# First uses of depth integrability
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

universe u

class Harbor : Prop where
  coast
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
      [IsSurface S] [BorelSpace S]
      {k : Kind} {p : k.Plane → S} {g : ConformalMetric S}
      (hp : Fleet k p) (hg : Fits k p g) :
    Coast g p
  finite
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
      [IsSurface S] [BorelSpace S]
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {p : T → S} {g : ConformalMetric S} (hc : Coast g p) :
    IsFiniteMeasure g.area
  scalar
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
      [IsSurface S] [BorelSpace S]
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {p : T → S} {g : ConformalMetric S} (hc : Coast g p)
      (r : Depth S) {f : S → ℝ} (hs : r.Span g id f) :
    Integrable (fun x => f x ^ 2) g.area

section

variable
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
  [IsSurface S] [BorelSpace S]
  {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
  {p : T → S} {g : ConformalMetric S}
  {X : Type*} [MetricSpace X] {ρ : deck p →* (X ≃ᵢ X)}

omit [MeasurableSpace S] [BorelSpace S] [ChartedSpace ℂ T] [IsSurface T] in
lemma gap_span (hp : Reg p)
    {f h : T → X} (hf : Admissible g ρ f) (hh : Admissible g ρ h) :
    ∃ r : Depth S, r.Span g id (gap p f h) := by
  obtain ⟨r,hr⟩ := hf.span
  obtain ⟨s,hs⟩ := hh.span
  have := hp.base_connected
  obtain ⟨t,ht⟩ := r.exists_add s g
  refine ⟨t,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := hp.surj x
  rw [← ConformalMetric.tension_pre_iff (hp.cover.isLocalHomeomorph.map_nhds_eq y),
    show gap p f h ∘ p = fun z => dist (f z) (h z) from funext (gap_apply hp hf.eqv hh.eqv)]
  exact ((hr y).to_dist (hs y)).mono (ht _)

lemma uniform_l2 [Harbor] (hc : Coast g p)
    {f : ℕ → T → X} (hf : ∀ i, Square g ρ (f i)) {h : T → X} (hh : TendstoUniformly f h atTop) :
    Square g ρ h ∧ Tendsto (fun i => d₂ g p (f i) h) atTop (𝓝 0) := by
  have v : Visible g ρ h := {
    eqv := fun γ y => tendsto_nhds_unique (hh.tendsto_at _)
      ((((ρ γ).continuous.tendsto _).comp (hh.tendsto_at _)).congr'
        (.of_forall fun i => ((hf i).eqv γ y).symm))
    patch := fun s hs c he hl => aestronglyMeasurable_of_tendsto_ae atTop
      (fun i => (hf i).patch s hs c he hl) (.of_forall fun x => hh.tendsto_at (c x))
  }
  have d : ∀ᶠ i in atTop, ∀ x, gap p h (f i) x ≤ 1 := by
    filter_upwards [Metric.tendstoUniformly_iff.mp hh 1 zero_lt_one] with i hi x
    obtain ⟨y,rfl⟩ := hc.reg.surj x
    rw [gap_apply hc.reg v.eqv (hf i).eqv]
    exact (hi y).le
  have := Harbor.finite hc
  constructor
  · obtain ⟨i,di⟩ := d.exists
    exact v.square hc.reg (hf i)
      (v.gap_dom hc.reg (hf i).visible (memLp_const 1) di)
  · have l : Tendsto (fun i => ∫ x, gap p h (f i) x ^ 2 ∂g.area) atTop (𝓝 0) := by
      rw [← show (∫ _ : S, (0:ℝ) ∂g.area) = 0 by simp]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
        (.of_forall fun i => (v.gap_meas hc.reg (hf i).visible).pow _) ?_
        (integrable_const _) (.of_forall fun x => ?_)
      · exact d.mono fun i di => .of_forall fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_one₀ (gap_nonneg ..) (di x)
      · obtain ⟨y,rfl⟩ := hc.reg.surj x
        simp_rw [fun i => gap_apply hc.reg v.eqv (hf i).eqv]
        simpa using ((tendsto_const_nhds (x := h y)).dist (hh.tendsto_at y)).pow 2
    simp_rw [fun i => d₂_comm g p (f i) h, d₂]
    simpa using l.sqrt

end

lemma relax_le
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
    {k : Kind} {p : k.Plane → S} {g : ConformalMetric S}
    {X : Type*} [MetricSpace X] {B : Form X} {ρ : deck p →* (X ≃ᵢ X)}
    {f : ℕ → k.Plane → X} (hf : ∀ i, Admissible g ρ (f i)) {h}
    (hd : Tendsto (fun i => d₂ g p (f i) h) atTop (𝓝 0)) :
    relax g B ρ h ≤ liminf (fun i => B.bill p (f i) univ) atTop :=
  iInf_le_of_le f (iInf_le_of_le hf (iInf_le_of_le hd le_rfl))

theorem Window.of_prerequisites [Harbor] : Window.{u} where
  integrable hc _ _ hf hh := by
    obtain ⟨r,hr⟩ := gap_span hc.reg hf hh
    exact Harbor.scalar hc r hr
  chord_adm hc _ _ := adm_mix hc.reg
  test_of_approx hp hg _ hf _ hh _ hb hfin := by
    have hc := Harbor.coast hp hg
    obtain ⟨hs,hd⟩ := uniform_l2 hc
      (fun i => adm_square hc.reg.cover.continuous (hf i)) hh
    have he := (relax_le hf hd).trans_eq hb.liminf_eq
    exact ⟨⟨hs,he.trans_lt hfin⟩,he⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
