module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatCompactCharts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatPlaneEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.UnramifiedCovers
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SurfaceMeasures

/-!
# Local densities
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

universe u

/-- Plane change-of-variables, including changing sheet. -/
class Ink : Prop where
  turn {X : Type u} [MetricSpace X] [Space X] [CompleteSpace X] [Nonempty X]
      {B : Form X} (hb : B.Local) (i : X ≃ᵢ X) (hi : B.MapsTo B i)
      {U V : Set ℂ} (hu : IsOpen U) (hv : IsOpen V)
      (e : ℂ → ℂ) (he : MapsTo e U V) (ha : AnalyticOnNhd ℂ e U)
      (hd : ∀ z ∈ U, deriv e z ≠ 0)
      {f g : ℂ → X} (hf : LocallyLipschitzOn U f) (hg : LocallyLipschitzOn V g)
      (hfg : EqOn (i ∘ f) (g ∘ e) U) :
    ∀ᵐ z ∂volume.restrict U, B.cost f z = ‖deriv e z‖ ^ 2 * B.cost g (e z)

lemma switch_loc {A X : Type*} [PseudoMetricSpace A] [PseudoMetricSpace X]
    {U : Set A} {f g : A → X} (hf : LocallyLipschitzOn U f) (he : EqOn f g U) :
    LocallyLipschitzOn U g := by
  intro x hx
  obtain ⟨K,t,ht,h⟩ := hf hx
  refine ⟨K,t ∩ U,inter_mem ht self_mem_nhdsWithin, fun a ha b hb => ?_⟩
  rw [← he ha.2, ← he hb.2]
  exact h ha.1 hb.1

section
variable {X : Type u} [MetricSpace X] [Space X] [CompleteSpace X] [Nonempty X] {B : Form X}

lemma ease [Ink.{u}] [MeshCosts.Wash.{u}] (hb : B.Local) : LocalCostLaws B where
  eq hu hf he := by
    have k := Ink.turn hb (IsometryEquiv.refl X)
      (fun _ _ _ _ => .of_forall fun _ => rfl) hu hu id (mapsTo_id _)
      (fun _ _ => analyticAt_id) (by simp) hf (switch_loc hf he) he
    simpa [EventuallyEq] using k
  integr hm _ hf :=
    ((MeshCosts.Wash.bills hb).integral hm.op hf).integrableOn_compact_subset hm.sub hm.cp
  sign hm _ hf := (ae_restrict_of_ae_restrict_of_subset hm.sub
    ((MeshCosts.Wash.bills hb).range hm.op hf)).mono fun _ hx => hx.1

end

section

variable {S : Type} [TopologicalSpace S] {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
  {p : T → S} {X : Type u} [MetricSpace X] {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} {s : Set S} {f h : T → X}

def wash (B : Form X) (p : T → S) (s : Set S) (f : T → X) : Dye T := fun c =>
  (c.source ∩ (p ∘ c) ⁻¹' s).indicator fun z => ENNReal.ofReal (B.cost (f ∘ c) z)

lemma drip_open (hp : Reg p) (hs : IsOpen s) (c : Tile T) :
    IsOpen (c.source ∩ (p ∘ c) ⁻¹' s) :=
  (hp.cover.continuous.comp_continuousOn c.continuousOn).isOpen_inter_preimage c.open_source hs

lemma drip_deep [ChartedSpace ℂ S] [IsSurface S] [IsSurface T] [Space X] [CompleteSpace X]
    [Hull] [Ink.{u}]
    (hp : Reg p) (hq : Hol p) (hs : IsOpen s)
    (hb : B.Local) (hm : ∀ γ, B.MapsTo B (ρ γ)) (hf : FieldOn ρ s f) :
    (wash B p s f).Deep p := by
  intro x y hxy
  have : Nonempty X := ⟨f x⟩
  obtain ⟨γ,hγ⟩ := hp.transitive hxy
  have hol := Hull.deck_hol hq hp.cover γ
  refine ⟨γ,hγ,hol,fun c d => ?_⟩
  let e := d.symm ∘ γ.val ∘ c
  let a (c : Tile T) := c.source ∩ (p ∘ c) ⁻¹' s
  let W := c.source ∩ (γ.val ∘ c) ⁻¹' d.target
  have hw : IsOpen W := (γ.val.continuous.comp_continuousOn c.continuousOn).isOpen_inter_preimage
    c.open_source d.open_target
  have h (z : ℂ) (hz : z ∈ W) : d (e z) = γ.val (c z) := d.right_inv hz.2
  have k (z : ℂ) (hz : z ∈ W) : z ∈ a c ↔ e z ∈ a d := by
    have hd : e z ∈ d.source := d.map_target hz.2
    simp only [a, mem_inter_iff, mem_preimage, Function.comp_apply, hz.1, hd, h z hz, deck_act]
  have t := Ink.turn hb (ρ γ) (hm γ) (hw.inter (drip_open hp hs c)) (drip_open hp hs d) e
    (fun z hz => (k z hz.1).mp hz.2)
    (fun z hz => c.analytic d hz.1.1 (hol _) hz.1.2)
    (fun z hz => Hull.deriv_ne (hol _) hz.1.1 hz.1.2 ⟨_,univ_mem,γ.val.injective.injOn⟩)
    ((hf.lip c).mono inter_subset_right) (hf.lip d)
    (fun z hz => by rw [Function.comp_apply, Function.comp_apply, Function.comp_apply,
      Function.comp_apply, h z hz.1, hf.eqv _ _ hz.2.2])
  rw [ae_restrict_iff' (hw.inter (drip_open hp hs c)).measurableSet] at t
  rw [ae_restrict_iff' hw.measurableSet]
  filter_upwards [t] with z hz zw
  unfold wash
  rw [show d.symm (γ.val (c z)) = e z from rfl]
  by_cases zm : z ∈ a c
  · rw [indicator_of_mem zm, indicator_of_mem ((k z zw).mp zm), hz ⟨zw,zm⟩,
      ENNReal.ofReal_mul (sq_nonneg _)]
  · rw [indicator_of_notMem zm, indicator_of_notMem ((k z zw).not.mp zm), mul_zero]

variable [MeasurableSpace S]

lemma CostOn.congr (hp : Reg p) (hs : IsOpen s) (hb : LocalCostLaws B)
    (hf : FieldOn ρ s f) (he : EqOn f h (p ⁻¹' s)) {μ} (hμ : CostOn B p s f μ) :
    CostOn B p s h μ := by
  intro c w hw hm hj hr
  rw [hμ c w hw hm hj hr]
  apply lintegral_congr_ae
  have sub : w ⊆ c.source ∩ (p ∘ c) ⁻¹' s := subset_inter hw hr
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sub
    (hb.eq (g := h ∘ c) (drip_open hp hs c) (hf.lip c) (fun _ hz => he hz.2))] with z hz
  rw [hz]

variable [BorelSpace S]

lemma CostOn.tint (hp : Reg p) (hs : IsOpen s) {μ} (hμ : CostOn B p s f μ) :
    (wash B p s f).LocalMeasureDensity p (μ.restrict s) := by
  intro c w hm hw hj
  unfold wash
  let a := c.source ∩ (p ∘ c) ⁻¹' s
  have hm' := (drip_open hp hs c).measurableSet
  rw [lintegral_indicator hm', Measure.restrict_restrict hm', inter_comm,
    Measure.restrict_apply' hs.measurableSet, ← image_inter_preimage,
    show w ∩ (p ∘ c) ⁻¹' s = w ∩ a from by rw [show a = _ ∩ _ from rfl,
      ← inter_assoc, inter_eq_self_of_subset_left hw]]
  exact hμ _ _ (inter_subset_left.trans hw) (hm.inter hm')
    (hj.mono inter_subset_left) (fun _ hz => hz.2.2)

variable [ChartedSpace ℂ S] [IsSurface S] [IsSurface T]

lemma CostOn.unique (hp : Reg p) (hs : IsOpen s) {μ ν}
    (hμ : CostOn B p s f μ) (hν : CostOn B p s f ν) :
    μ.restrict s = ν.restrict s :=
  (hμ.tint hp hs).unique (hν.tint hp hs) hp.cover.isLocalHomeomorph hp.surj

lemma drip [Space X] [CompleteSpace X] [Hull] [Ink.{u}]
    (hp : Reg p) (hq : Hol p) (hs : IsOpen s)
    (hb : B.Local) (hm : ∀ γ, B.MapsTo B (ρ γ)) (hf : FieldOn ρ s f) :
    ∃ μ, CostOn B p s f μ := by
  have ht := Dye.tints_measure hp.cover.isLocalHomeomorph (drip_deep hp hq hs hb hm hf)
  refine ⟨_,fun c w hw hm hj hr => (ht c hm hw hj).trans (lintegral_congr_ae ?_)⟩
  filter_upwards [ae_restrict_mem hm] with z hz
  exact indicator_of_mem (mem_inter (hw hz) (mem_preimage.mpr (hr hz))) _

end

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
