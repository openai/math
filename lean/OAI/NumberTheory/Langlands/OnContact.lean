module

public import OAI.NumberTheory.Langlands.GoodContact
public import OAI.Topology.Langlands.ClosedSubgroup

/-! Contact as measure on its stabilizer subgroup. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Set

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- Measure on a subgroup by comap. -/
def TimeGroup.onSubgroup (D : ClosedSubgroup (TimeGroup G)) (μ : Measure (TimeGroup G)) :
    Measure D := μ.comap Subtype.val

namespace GoodContact

open TimeGroup

variable [BorelSpace G] [SecondCountableTopology G]
    {D : ClosedSubgroup (TimeGroup G)} {μ : Measure (TimeGroup G)} (h : GoodContact D μ)

lemma _root_.OAI.NumberTheory.Langlands.TimeGroup.measEmbedding (D : ClosedSubgroup (TimeGroup G)) :
    MeasurableEmbedding (Subtype.val : D → _) :=
  MeasurableEmbedding.subtype_coe D.isClosed'.measurableSet

include h

lemma preserving_subtype : MeasurePreserving (Subtype.val : D → _) (onSubgroup D μ) μ :=
  ⟨measurable_subtype_coe, by
    erw [(measEmbedding D).map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem h.ae_mem⟩

lemma finite_onSubgroup : FiniteOffOne (onSubgroup D μ) := by
  constructor
  · erw [(measEmbedding D).comap_apply, image_singleton]
    exact h.finite.zero
  · intro s hs h1
    erw [(measEmbedding D).comap_apply]
    apply h.finite.lt_top (hs.image continuous_subtype_val)
    rintro ⟨x,hx,e⟩
    exact h1 ((show x = 1 from Subtype.ext e) ▸ hx)

lemma inv_onSubgroup [IsTopologicalGroup G] :
    (onSubgroup D μ).map Inv.inv = (onSubgroup D μ).withDensity
      (fun x => ENNReal.ofReal ((TimeGroup.scale (x : TimeGroup G))⁻¹)) := by
  apply (measEmbedding D).map_injective
  have hm : Measurable (Subtype.val : D → _) := measurable_subtype_coe
  rw [Measure.map_map hm measurable_inv,
      show Subtype.val ∘ Inv.inv = Inv.inv ∘ (Subtype.val : D → _) from rfl,
      ← Measure.map_map measurable_inv hm, h.preserving_subtype.map_eq, h.inv]
  conv_lhs => rw [← h.preserving_subtype.map_eq]
  exact withDensity_map _ hm (continuous_scale.measurable.inv.ennreal_ofReal)

lemma push_onSubgroup
    {H : Type*} [Group H] [TopologicalSpace H] [T2Space H] [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H]
    {E : ClosedSubgroup (TimeGroup H)}
    (q : G →ₜ* H) (p : D →ₜ* E)
    (he : ∀ x, TimeGroup.map q x.val = (p x : TimeGroup H)) :
    mapOffOne p (onSubgroup D μ) = onSubgroup E (mapOffOne (TimeGroup.map q) μ) := by
  apply ext_offOne
  · erw [(measEmbedding E).comap_apply, image_singleton]
    change _ = mapOffOne (TimeGroup.map q) μ {1}
    simp
  intro s hs h1
  have mq : Measurable (TimeGroup.map q) := (TimeGroup.map q).continuous.measurable
  rw [mapOffOne_apply (f := p) p.continuous.measurable hs h1]
  erw [(measEmbedding E).comap_apply]
  have hs' := (measEmbedding E).measurableSet_image' hs
  have h1' : 1 ∉ Subtype.val '' s := by
    rintro ⟨x,hx,e⟩; exact h1 ((show x = 1 from Subtype.ext e) ▸ hx)
  rw [mapOffOne_apply mq hs' h1',
    ← h.preserving_subtype.measure_preimage
      (mq hs').nullMeasurableSet]
  congr 1
  ext x
  change p x ∈ s ↔ TimeGroup.map q _ ∈ Subtype.val '' s
  rw [he]
  exact ((measEmbedding E).injective.mem_set_image).symm

end GoodContact
end OAI.NumberTheory.Langlands
