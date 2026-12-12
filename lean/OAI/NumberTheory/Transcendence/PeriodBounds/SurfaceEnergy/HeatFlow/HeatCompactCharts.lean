module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Area
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatLocalLowerBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatFieldDistance

/-!
# Reading on compact tile regions
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

section
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
  [IsSurface S] [BorelSpace S]
  (t : Tile S) (g : ConformalMetric S) {K : Set ℂ}

lemma weigh (hm : MeasurableSet K) (hk : K ⊆ t.source) {f : S → ℝ}
    (hf : IntegrableOn f (t '' K) g.area) :
    IntegrableOn (fun z => g.stretch t z ^ 2 * f (t z)) K ∧
    (∫ x in t '' K, f x ∂g.area) = ∫ z in K, g.stretch t z ^ 2 * f (t z) := by
  let μ := (volume.restrict K).withDensity (g.dye t)
  have e : g.area.restrict (t '' K) = μ.map t :=
    g.tints_area.restrict_image continuous_id t hm hk (t.injOn.mono hk)
  have ht : AEMeasurable t μ := by
    unfold μ
    rw [← restrict_withDensity hm]
    exact (t.continuousOn.mono hk).aemeasurable hm
  have hi : Integrable f (μ.map t) := e ▸ hf
  have hd := ((g.dye_cont t).mono hk).aemeasurable hm (μ := volume)
  have he : ∀ᵐ z ∂volume.restrict K, g.dye t z < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have sq z : (g.dye t z).toReal = g.stretch t z ^ 2 := ENNReal.toReal_ofReal (sq_nonneg _)
  constructor
  · simpa only [IntegrableOn, Function.comp_apply, sq, smul_eq_mul] using
      ((integrable_withDensity_iff_integrable_smul₀' hd he).mp (hi.comp_aemeasurable ht))
  · rw [e, integral_map ht hi.aestronglyMeasurable]
    unfold μ
    rw [integral_withDensity_eq_integral_toReal_smul₀ hd he]
    simp only [sq, smul_eq_mul]

lemma unweigh (hk : K ⊆ t.source) (hc : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : S → ℝ, IntegrableOn f (t '' K) g.area →
      (∀ x, 0 ≤ f x) →
      IntegrableOn (f ∘ t) K ∧ (∫ z in K, f (t z)) ≤ C * (∫ x in t '' K, f x ∂g.area) := by
  let d (z : ℂ) := g.stretch t z ^ 2
  have hp z (hz : z ∈ K) : 0 < d z := pow_pos (g.pos t (hk hz)) _
  have hw : ContinuousOn (fun z => (d z)⁻¹) K :=
    (((g.smooth t).continuousOn.pow 2).mono hk).inv₀ fun z hz => (hp z hz).ne'
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hw
  refine ⟨max C 0, le_max_right _ _, fun f hi hf => ?_⟩
  obtain ⟨hj, e⟩ := weigh t g hc.measurableSet hk hi
  change IntegrableOn (fun z => d z * f (t z)) K at hj
  have int : IntegrableOn (f ∘ t) K := by
    apply (hj.mul_continuousOn hw hc).congr_fun _ hc.measurableSet
    intro z hz; dsimp only [Function.comp_apply]; field_simp [(hp z hz).ne']
  refine ⟨int, ?_⟩
  rw [e, ← integral_const_mul]
  refine setIntegral_mono_on int (Integrable.const_mul hj _) hc.measurableSet (fun z hz => ?_)
  change f (t z) ≤ max C 0 * (d z * f (t z))
  rw [← mul_assoc]
  refine le_mul_of_one_le_left (hf _) ?_
  rw [← div_le_iff₀ (hp z hz), one_div]
  exact (le_abs_self _).trans ((hC z hz).trans (le_max_left ..))

end

section
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]

/-- A tile with a chosen lift. -/
structure Page (p : T → S) where
  c : Tile T
  t : Tile S
  sub : t.source ⊆ c.source
  coe : ⇑t = p ∘ c

namespace Page

variable {p : T → S} (i : Page p)

lemma value (z) : i.t z = p (i.c z) := congrFun i.coe z

variable [IsSurface S] [IsSurface T]

lemma cover (hp : Reg p) (hq : Hol p) (x : S) : ∃ i : Page p, x ∈ i.t.target := by
  obtain ⟨i, hx⟩ := SurfaceMetric.Port.exists_mem hp.cover.isLocalHomeomorph hp.surj x
  have h z (hz : z ∈ i.e.source) : HolAt i.e z := by
    rw [i.coe]
    exact (hq _).comp z (i.c.hol (i.sub hz))
  exact ⟨⟨i.c, Tile.ofHol i.e h, i.sub, i.coe⟩, hx⟩

end Page
end

section
variable
  {S : Type} [TopologicalSpace S]
  {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
  {p : T → S}
  {X : Type*} [MetricSpace X] {B : Form X} {ρ : deck p →* (X ≃ᵢ X)}
  {f h : T → X} {s : Set S}

lemma FieldOn.gap_eq (hf : FieldOn ρ s f) (hp : Reg p) (hh : FieldOn ρ s h)
    {x : T} (hx : p x ∈ s) :
    gap p f h (p x) = dist (f x) (h x) :=
  gap_apply_of hp x (fun γ => hf.eqv γ x hx) (fun γ => hh.eqv γ x hx)

variable [ChartedSpace ℂ S] (i : Page p)

lemma Page.gap (hp : Reg p) (hf : FieldOn ρ s f) (hh : FieldOn ρ s h)
    {z} (hz : i.t z ∈ s) : gap p f h (i.t z) = dist (f (i.c z)) (h (i.c z)) := by
  rw [i.value] at hz ⊢
  exact hf.gap_eq hp hh hz

lemma FieldOn.page {U} (hs : U ⊆ i.t.source) (hm : MapsTo i.t U s) (hf : FieldOn ρ s f) :
    LocallyLipschitzOn U (f ∘ i.c) := by
  rw [i.coe] at hm
  exact (hf.lip i.c).mono (subset_inter (hs.trans i.sub) hm)

lemma CostOn.page [MeasurableSpace S] {μ} (hc : CostOn B p s f μ)
    {K} (hk : K ⊆ i.t.source) (hw : MeasurableSet K) (hm : MapsTo i.t K s) :
    μ (i.t '' K) = ∫⁻ z in K, ENNReal.ofReal (B.cost (f ∘ i.c) z) := by
  have hj := i.t.injOn.mono hk
  rw [i.coe] at hm hj ⊢
  exact hc _ _ (hk.trans i.sub) hw hj hm

variable [IsSurface S] [IsSurface T]

lemma gap_cont_local (hp : Reg p) (hq : Hol p) (hs : IsOpen s)
    (hf : FieldOn ρ s f) (hh : FieldOn ρ s h) : ContinuousOn (gap p f h) s := by
  intro x hx
  obtain ⟨i, hi⟩ := Page.cover hp hq x
  apply ContinuousAt.continuousWithinAt
  apply (i.t.continuousAt_iff_continuousAt_comp_right hi).mpr
  have hn : i.t.source ∩ i.t ⁻¹' s ∈ 𝓝 (i.t.symm x) := by
    have hz := i.t.map_target hi
    exact inter_mem (i.t.open_source.mem_nhds hz)
      ((i.t.continuousAt hz) (hs.mem_nhds (by rwa [i.t.right_inv hi])))
  have hc : ContinuousAt (fun z => dist ((f ∘ i.c) z) ((h ∘ i.c) z)) (i.t.symm x) :=
    Tendsto.dist ((hf.page i inter_subset_left inter_subset_right).continuousOn.continuousAt hn)
      ((hh.page i inter_subset_left inter_subset_right).continuousOn.continuousAt hn)
  exact hc.congr (eventually_of_mem hn fun _ hz => (i.gap hp hf hh hz.2).symm)

end

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
