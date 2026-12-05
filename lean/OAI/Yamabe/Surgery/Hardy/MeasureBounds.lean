module

public import OAI.Yamabe.Localization.PropagationDefs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.Unique

namespace OAI

/-!
# Measure tools for Hardy transfer

Splitting a measure into two blocks. Uniform distribution in a short cuff
rectangle with two angles and two positive momenta; one momentum (normal to
the seam) will become the path parameter, and we sample the other three
coordinates uniformly. Joining into bridges.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Yamabe.Surgery.Hardy

open MeasureTheory Set Filter
open scoped ENNReal

open Measure

/-! ## Two-volume decomposition -/

section SumPush

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- A measure is pushed from two copies. -/
structure MeasureDecomposition (μ : Measure α) (F : Bool → α → β) (ν : Measure β) : Prop where
  measurable (b : Bool) : AEMeasurable (F b) μ
  eq : ν = μ.map (F false) + μ.map (F true)

namespace MeasureDecomposition

variable {μ : Measure α} {F : Bool → α → β} {ν : Measure β}

theorem of_partition {I : Bool → Set β} (hm : ∀ b, MeasurableSet (I b))
    (hd : Disjoint (I false) (I true)) (hc : ∀ᵐ x ∂ν, x ∈ I false ∪ I true)
    (hf : ∀ b, AEMeasurable (F b) μ)
    (hp : ∀ b, μ.map (F b) = ν.restrict (I b)) :
    MeasureDecomposition μ F ν where
  measurable := hf
  eq := by rw [hp, hp, ← restrict_union hd (hm true), restrict_eq_self_of_ae_mem hc]

theorem comp (h : MeasureDecomposition μ F ν) {φ : Bool → α → α}
    (hp : ∀ b, MeasurePreserving (φ b) μ μ) :
    MeasureDecomposition μ (fun b ↦ F b ∘ φ b) ν where
  measurable b := (h.measurable b).comp_quasiMeasurePreserving (hp b).quasiMeasurePreserving
  eq := by
    have he b : μ.map (F b ∘ φ b) = μ.map (F b) := by
      have hm : AEMeasurable (F b) (μ.map (φ b)) := (hp b).map_eq.symm ▸ h.measurable b
      rw [← hm.map_map_of_aemeasurable (hp b).measurable.aemeasurable, (hp b).map_eq]
    rw [he, he, ← h.eq]

theorem univ_eq (h : MeasureDecomposition μ F ν) : ν univ = μ univ + μ univ := by
  rw [h.eq, add_apply,
    map_apply_of_aemeasurable (h.measurable false) MeasurableSet.univ,
    map_apply_of_aemeasurable (h.measurable true) MeasurableSet.univ,
    preimage_univ, preimage_univ]

theorem integral_eq [TopologicalSpace β] [OpensMeasurableSpace β] [CompactSpace β]
    [IsFiniteMeasure μ] {f : β → ℝ} {g : Bool → α → ℝ}
    (h : MeasureDecomposition μ F ν) (hf : Continuous f)
    (he : ∀ b, ∀ᵐ x ∂μ, g b x = f (F b x)) :
    ∫ x, f x ∂ν = (∫ x, g false x ∂μ) + ∫ x, g true x ∂μ := by
  have hi (b : Bool) : Integrable f (μ.map (F b)) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he' (b : Bool) : ∫ x, f x ∂(μ.map (F b)) = ∫ x, g b x ∂μ := by
    rw [integral_map (h.measurable b) (hi b).aestronglyMeasurable]
    exact (integral_congr_ae (he b)).symm
  rw [h.eq, integral_add_measure (hi false) (hi true), he', he']

end MeasureDecomposition
end SumPush

/-! ## Carrying with mass bounds -/

theorem map_prod_map₀
    {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {f : α → γ} {g : β → δ}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g ν) :
    (μ.map f).prod (ν.map g) = (μ.prod ν).map (Prod.map f g) := by
  rw [Measure.map_congr hf.ae_eq_mk, Measure.map_congr hg.ae_eq_mk, map_prod_map _ _
    hf.measurable_mk hg.measurable_mk]
  apply Measure.map_congr
  filter_upwards [quasiMeasurePreserving_fst.ae hf.ae_eq_mk,
    quasiMeasurePreserving_snd.ae hg.ae_eq_mk] with x h₁ h₂
  exact Prod.ext h₁.symm h₂.symm

/-- Map with measure upper bound. -/
def Carries {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : α → β) (μ : Measure α) (ν : Measure β) : Prop :=
  AEMeasurable f μ ∧ μ.map f ≤ ν

namespace Carries

variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ]
    {μ : Measure α} {ν : Measure β} {ρ : Measure γ} {σ : Measure δ}
    {f : α → β}

theorem of_mp (hf : MeasurePreserving f μ ν) : Carries f μ ν :=
  ⟨hf.measurable.aemeasurable, hf.map_eq.le⟩

theorem smul (hf : Carries f μ ν) (c : ℝ≥0∞) : Carries f (c • μ) (c • ν) :=
  ⟨hf.1.smul_measure _, by rw [Measure.map_smul c hf.1]; exact fun s ↦ mul_le_mul_right (hf.2 s) _⟩

theorem comp {g : β → γ} (hg : Carries g ν ρ) (hf : Carries f μ ν) :
    Carries (g ∘ f) μ ρ := by
  have hm := hg.1.mono_measure hf.2
  refine ⟨hm.comp_aemeasurable hf.1, ?_⟩
  rw [← hm.map_map_of_aemeasurable hf.1]
  exact (map_mono_of_aemeasurable hf.2 hg.1).trans hg.2

theorem prod {g : γ → δ} [SFinite μ] [SFinite ρ] [SFinite σ]
    (hf : Carries f μ ν) (hg : Carries g ρ σ) :
    Carries (Prod.map f g) (μ.prod ρ) (ν.prod σ) := by
  constructor
  · exact (hf.1.comp_quasiMeasurePreserving quasiMeasurePreserving_fst).prodMk <|
      hg.1.comp_quasiMeasurePreserving quasiMeasurePreserving_snd
  · rw [← map_prod_map₀ hf.1 hg.1]
    exact prod_mono hf.2 hg.2

theorem of_image_le [TopologicalSpace α] [TopologicalSpace β]
    [OpensMeasurableSpace α] [BorelSpace β]
    {s : Set α} (hs : MeasurableSet s) (hf : ContinuousOn f s)
    (hle : ∀ t ⊆ s, MeasurableSet t → μ t ≤ ν (f '' t)) :
    Carries f (μ.restrict s) ν := by
  refine ⟨hf.aemeasurable hs, ?_⟩
  rw [Measure.le_iff]
  intro t ht
  have hm : MeasurableSet (s ∩ f ⁻¹' t) := by
    rw [← Subtype.image_preimage_coe]
    exact (MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr
      (ht.preimage hf.domRestrict.measurable)
  rw [map_apply_of_aemeasurable (hf.aemeasurable hs) ht, restrict_apply' hs, inter_comm]
  refine (hle _ inter_subset_left hm).trans (measure_mono ?_)
  rintro _ ⟨_, ⟨_, hx⟩, rfl⟩
  exact hx

end Carries

/-! ## Ribbon parameters -/

section

abbrev CuffCoords := ℝ × UnitAddCircle

def intervalMeasure (a : ℝ) : Measure ℝ := volume.restrict (Ioo 0 a)

def cuffMeasure (a : ℝ) : Measure CuffCoords := (intervalMeasure a).prod volume

/-- Angle normal to seam and location in transverse cuff. -/
abbrev Params := UnitAddCircle × CuffCoords

def distribution (r : ℝ) : Measure Params :=
  ENNReal.ofReal (r⁻¹) • volume.prod (cuffMeasure r)

def ribbons (r L : ℝ) : Measure (Params × ℝ) :=
  (distribution r).prod (intervalMeasure L)

/-- Either order of coordinates. -/
def order {α : Type*} : Bool → α × α → α × α
  | false => id
  | true => Prod.swap

def pairCuffs (zt : Params × ℝ) : CuffCoords × CuffCoords :=
  ((zt.2, zt.1.1), zt.1.2)

def across : Bool → Params → Params
  | false, (a, u) => (-a, u)
  | true, (a, s, θ) => (a + (↑((1:ℝ)/2) : UnitAddCircle), s, -θ)

instance (a : ℝ) : SFinite (intervalMeasure a) := by
  unfold intervalMeasure
  infer_instance

instance (a : ℝ) : SFinite (cuffMeasure a) := by
  unfold cuffMeasure
  infer_instance

variable {r L : ℝ}

theorem distribution_prob (hr : 0 < r) : IsProbabilityMeasure (distribution r) := by
  constructor
  rw [distribution, Measure.smul_apply, ← univ_prod_univ, prod_prod,
    cuffMeasure, ← univ_prod_univ, prod_prod,
    UnitAddCircle.measure_univ, one_mul, mul_one, smul_eq_mul,
    intervalMeasure, restrict_apply_univ, Real.volume_Ioo, sub_zero,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le),
    inv_mul_cancel₀ hr.ne', ENNReal.ofReal_one]

theorem ae_distribution : ∀ᵐ z ∂distribution r, z.2.1 ∈ Ioo 0 r := by
  unfold distribution cuffMeasure
  exact ae_smul_measure
    ((quasiMeasurePreserving_fst.comp quasiMeasurePreserving_snd).ae
      (ae_restrict_mem measurableSet_Ioo)) _

theorem across_snd (b : Bool) (z : Params) : (across b z).2.1 = z.2.1 := by
  cases b <;> rfl

theorem mp_across (b : Bool) :
    MeasurePreserving (across b) (distribution r) (distribution r) := by
  unfold distribution cuffMeasure
  apply MeasurePreserving.smul_measure
  cases b
  · exact (measurePreserving_neg _).prod (MeasurePreserving.id _)
  · exact (measurePreserving_add_right _ _).prod <|
      (MeasurePreserving.id _).prod (measurePreserving_neg _)

theorem mp_order {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (b : Bool) : MeasurePreserving (order b) (μ.prod μ) (μ.prod μ) := by
  cases b
  · exact MeasurePreserving.id _
  · exact measurePreserving_swap

theorem mp_pairCuffs :
    MeasurePreserving pairCuffs (ribbons r L)
      (ENNReal.ofReal (r⁻¹) • (cuffMeasure L).prod (cuffMeasure r)) := by
  rw [ribbons, distribution, prod_smul_left]
  exact (((measurePreserving_prodAssoc (intervalMeasure L) volume (cuffMeasure r)).symm _).comp
      measurePreserving_swap).smul_measure _

/-- Sample both cuffs (then follow their cuff parametrizations). The first
cuff's depth is the path parameter. `b` controls target coordinate order. -/
def pairPath {P : Type*} (cuff : CuffCoords → P) (b : Bool) : Params × ℝ → P × P :=
  order b ∘ Prod.map cuff cuff ∘ pairCuffs

variable {P : Type*} [MeasurableSpace P] {cuff : CuffCoords → P} {μ : Measure P} [SFinite μ]

theorem carries_pairPath
    (hL : Carries cuff (cuffMeasure L) μ)
    (hr : Carries cuff (cuffMeasure r) μ) (b : Bool) :
    Carries (pairPath cuff b) (ribbons r L)
      (ENNReal.ofReal (r⁻¹) • μ.prod μ) := by
  exact ((Carries.of_mp <| mp_order μ b).smul _).comp <|
    ((hL.prod hr).smul _).comp <| Carries.of_mp mp_pairCuffs

end

/-! ## Gluing seams for the propagation inequality -/

section
open Localization.Propagation

variable {P : Type} [MeasurableSpace P] {μ : Measure P}
  {f e g d : P × P → ℝ} {A L s : ℝ}

theorem bridge_of_match
    {Z : Type} [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
    {γ γ' : Z × ℝ → P × P} {w w' : Z → ℝ} {φ : Z → Z}
    (h : GoodSide μ A L f e ν γ w)
    (h' : GoodSide μ A L g d ν γ' w')
    (hp : MeasurePreserving φ ν ν)
    (he : ∀ᵐ z ∂ν, w' (φ z) = s * w z) :
    GoodBridge μ A L f e g d s := by
  refine ⟨Z, inferInstance, ν, γ, γ' ∘ Prod.map φ id, w, inferInstance, h, ?_⟩
  have hm := Carries.comp ⟨h'.measurableOn, h'.mass⟩
    (Carries.of_mp (hp.prod (MeasurePreserving.id _)))
  refine ⟨hm.1, hm.2, ?_⟩
  filter_upwards [he, hp.quasiMeasurePreserving.ae h'.good] with z hz hg
  rw [hz] at hg
  exact hg

theorem bridge_symm (hs : s * s = 1) (h : GoodBridge μ A L f e g d s) :
    GoodBridge μ A L g d f e s := by
  rcases h with ⟨Z, mZ, ν, γ, γ', w, hp, h, h'⟩
  refine ⟨Z, mZ, ν, γ', γ, (fun z ↦ s * w z), hp, h', ?_⟩
  simpa only [← mul_assoc, hs, one_mul] using h

end

end Yamabe.Surgery.Hardy

end

end

end OAI
