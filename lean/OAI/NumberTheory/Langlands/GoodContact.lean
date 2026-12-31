module

public import OAI.NumberTheory.Langlands.TimeGroup.Scale
public import OAI.NumberTheory.Langlands.TimeGroup.Measure
public import OAI.NumberTheory.Langlands.FiniteOffOne
public import OAI.MeasureTheory.Langlands.MapOrZero
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Basic contract for a local contact (P2)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory.Langlands

open _root_.MeasureTheory Set Topology
open scoped ENNReal Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- Basic contact properties at a point whose stabilizer has carrier `D`.
The measure lives on the punctured stabilizer but we keep it as a measure on the
whole space, with zero mass at 1.

P2 (20.3), especially Product inequality, Support and sum of contacts. -/
structure GoodContact (D : Set (TimeGroup G)) (μ : Measure (TimeGroup G)) : Prop where
  finite : FiniteOffOne μ
  support : ∀ {x}, x ≠ 1 → (x ∈ μ.support ↔ x ∈ D)
  inv_mapOrZero : mapOrZero (·⁻¹) μ = μ.withDensity (fun z => ENNReal.ofReal ((TimeGroup.scale z)⁻¹))
  conj_mapOrZero : ∀ z ∈ D, mapOrZero (fun x => z * x * z⁻¹) μ = μ
  triangle : ∀ {I J : Set (TimeGroup G)} {r : ℝ},
    IsCompact I → IsCompact J → 1 ∉ I → 1 ∉ J → 1 ∉ I * J →
    (∀ x ∈ I, r ≤ TimeGroup.scale x) →
    min (μ I) (ENNReal.ofReal r * μ J) ≤ μ (I * J)

namespace GoodContact

variable {D : Set (TimeGroup G)} {μ : Measure (TimeGroup G)}

lemma inv (h : GoodContact D μ) (hm : AEMeasurable (·⁻¹) μ := by fun_prop) :
    μ.map (·⁻¹) = μ.withDensity (fun z => ENNReal.ofReal ((TimeGroup.scale z)⁻¹)) :=
  (mapOrZero_eq_map hm).symm.trans h.inv_mapOrZero

lemma conj (h : GoodContact D μ) (z) (hz : z ∈ D)
    (hm : AEMeasurable (fun x => z * x * z⁻¹) μ := by fun_prop) :
    μ.map (fun x => z * x * z⁻¹) = μ :=
  (mapOrZero_eq_map hm).symm.trans (h.conj_mapOrZero z hz)

lemma ae_mem [SecondCountableTopology G] (h : GoodContact D μ) : ∀ᵐ x ∂μ, x ∈ D := by
  have hne : ∀ᵐ x ∂μ, x ≠ 1 := by simpa [ae_iff] using h.finite.zero
  have hs : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae
  filter_upwards [hne, hs] with x hx hs
  exact (h.support hx).mp hs

lemma pos (h : GoodContact D μ) {x} (hx : x ∈ D) (hne : x ≠ 1)
    {U} (hU : U ∈ 𝓝 x) : 0 < μ U :=
  (Measure.mem_support_iff_forall x).mp ((h.support hne).mpr hx) _ hU

section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

lemma withDensity_map (ν : Measure X) {f : X → Y} {g : Y → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (ν.map f).withDensity g = (ν.withDensity (g ∘ f)).map f := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply hf hs, withDensity_apply _ (hf hs),
    Measure.restrict_map hf hs, lintegral_map hg hf]
  rfl

lemma support_map [TopologicalSpace X] [TopologicalSpace Y] [OpensMeasurableSpace X]
    [HereditarilyLindelofSpace X] [BorelSpace Y] (ν : Measure X) {f : X → Y}
    (hf : IsProperMap f) : (ν.map f).support = f '' ν.support := by
  apply le_antisymm
  · have hc := hf.isClosedMap _ (Measure.isClosed_support (μ := ν))
    apply Measure.support_subset_of_isClosed hc
    apply (ae_map_iff hf.continuous.measurable.aemeasurable hc.measurableSet).mpr
    have hs : ∀ᵐ x ∂ν, x ∈ ν.support := Measure.support_mem_ae
    exact hs.mono (fun _ => mem_image_of_mem f)
  · rintro _ ⟨x, hx, rfl⟩
    rw [Measure.mem_support_iff_forall]
    intro U hU
    apply lt_of_lt_of_le _ (measure_mono (interior_subset (s := U)))
    rw [Measure.map_apply hf.continuous.measurable isOpen_interior.measurableSet]
    exact (Measure.mem_support_iff_forall x).mp hx _
      ((hf.continuous.tendsto x) (interior_mem_nhds.mpr hU))

lemma map_restrict_compl [One X] [MeasurableSingletonClass X] (ν : Measure X) {f : X → X}
    (hf : Measurable f) (hne : ∀ x, f x = 1 ↔ x = 1) :
    (ν.restrict {1}ᶜ).map f = (ν.map f).restrict {1}ᶜ := by
  have : f ⁻¹' {1}ᶜ = {1}ᶜ := by ext x; exact not_congr (hne x)
  rw [Measure.restrict_map hf (measurableSet_singleton _).compl, this]

lemma support_restrict_compl [One X] [TopologicalSpace X] [T1Space X] [OpensMeasurableSpace X]
    (ν : Measure X) {x} (hne : x ≠ 1) :
    x ∈ (ν.restrict {1}ᶜ).support ↔ x ∈ ν.support :=
  ⟨fun h => (Measure.support_restrict_subset h).2, fun h =>
    Measure.interior_inter_support ⟨by rwa [isOpen_compl_singleton.interior_eq], h⟩⟩

end

variable [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  [SecondCountableTopology G]

variable {H : Type*} [Group H] [TopologicalSpace H] [MeasurableSpace H]
  [IsTopologicalGroup H] [T2Space H] [BorelSpace H] [SecondCountableTopology H]

theorem push (q : G →ₜ* H) (h : GoodContact D μ) :
    GoodContact (TimeGroup.map q '' D) (mapOffOne (TimeGroup.map q) μ) := by
  let f := TimeGroup.map q
  have fm : Measurable f := f.continuous.measurable
  have hp : IsProperMap f := isProperMap_id.prodMap q.continuous.isProperMap
  change GoodContact (f '' D) (mapOffOne f μ)
  constructor
  · exact h.finite.push hp (map_one f)
  · intro x hx
    rw [mapOffOne_eq_restrict_map fm.aemeasurable, support_restrict_compl _ hx, support_map _ hp]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, (h.support (by rintro rfl; exact hx (map_one _))).mp hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, (h.support (by rintro rfl; exact hx (map_one _))).mpr hy, rfl⟩
  · rw [mapOffOne_eq_restrict_map fm.aemeasurable, mapOrZero_eq_map measurable_inv.aemeasurable,
      map_restrict_compl _ measurable_inv (by simp), ← restrict_withDensity
        (measurableSet_singleton _).compl, withDensity_map μ (g := fun z => ENNReal.ofReal ((TimeGroup.scale z)⁻¹)) fm
        (TimeGroup.continuous_scale.measurable.inv.ennreal_ofReal)]
    congr 1
    rw [Measure.map_map measurable_inv fm, show Inv.inv ∘ f = f ∘ Inv.inv by funext; simp,
        ← Measure.map_map fm measurable_inv, h.inv]
    rfl
  · rintro _ ⟨y, hy, rfl⟩
    have hm : Measurable (fun x => f y * x * (f y)⁻¹) := by fun_prop
    have hm' : Measurable (fun x => y * x * y⁻¹) := by fun_prop
    have he : (fun x => f y * x * (f y)⁻¹) ∘ f = f ∘ (fun x => y * x * y⁻¹) := by
      funext x; simp
    rw [mapOffOne_eq_restrict_map fm.aemeasurable, mapOrZero_eq_map hm.aemeasurable,
      map_restrict_compl _ hm (by simp [mul_inv_eq_one]), Measure.map_map hm fm, he,
      ← Measure.map_map fm hm', h.conj y hy]
  · intro I J r hi hj hi1 hj1 hij1 hr
    rw [mapOffOne_apply fm hi.measurableSet hi1,
        mapOffOne_apply fm hj.measurableSet hj1,
        mapOffOne_apply fm (hi.mul hj).measurableSet hij1]
    have hs : (f ⁻¹' I) * (f ⁻¹' J) ⊆ f ⁻¹' (I * J) := by
      rintro _ ⟨x,hx,y,hy,rfl⟩
      rw [mem_preimage, map_mul]
      exact mul_mem_mul hx hy
    have hne : ∀ {A : Set (TimeGroup H)}, 1 ∉ A → 1 ∉ f ⁻¹' A := by simp
    exact (h.triangle (hp.isCompact_preimage hi) (hp.isCompact_preimage hj)
      (hne hi1) (hne hj1) (fun h => hne hij1 (hs h)) (fun x hx => hr (f x) hx)).trans (measure_mono hs)

end GoodContact
end OAI.NumberTheory.Langlands
