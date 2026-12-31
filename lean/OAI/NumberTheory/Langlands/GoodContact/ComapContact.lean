module

public import OAI.NumberTheory.Langlands.GoodContact

/-! Good contact is preserved by passage to an open subgroup and positive scaling. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GoodContact

open MeasureTheory.Langlands

open _root_.MeasureTheory Set Topology
open scoped ENNReal Pointwise

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [MeasurableSpace G] [MeasurableSpace H]

variable {D : Set (TimeGroup G)} {μ : Measure (TimeGroup G)}

lemma smul (h : GoodContact D μ) {c : ℝ≥0∞} (hc : c ≠ 0) (hf : c ≠ ⊤) :
    GoodContact D (c • μ) where
  finite := by
    constructor
    · simp [h.finite.zero]
    · intro s hs hs1
      exact ENNReal.mul_lt_top hf.lt_top (h.finite.lt_top hs hs1)
  support := by
    intro x hx
    rw [← h.support hx, Measure.mem_support_iff_forall, Measure.mem_support_iff_forall]
    simp [pos_iff_ne_zero, hc]
  inv_mapOrZero := by rw [mapOrZero_smul, h.inv_mapOrZero, withDensity_smul_measure]
  conj_mapOrZero := by
    intro z hz
    rw [mapOrZero_smul, h.conj_mapOrZero z hz]
  triangle := by
    intro I J r hi hj hi1 hj1 hij1 hr
    simp only [Measure.smul_apply, smul_eq_mul]
    rw [mul_left_comm (ENNReal.ofReal _) c, ← mul_min_of_nonneg _ _ bot_le]
    exact mul_le_mul_right (h.triangle hi hj hi1 hj1 hij1 hr) _

lemma nsmul (h : GoodContact D μ) {n : ℕ} (hn : 0 < n) :
    GoodContact D (n • μ) := by
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞]
  exact h.smul (by exact_mod_cast hn.ne') (by simp)

variable [IsTopologicalGroup G] [BorelSpace G] [SecondCountableTopology G]
  [IsTopologicalGroup H] [BorelSpace H] [SecondCountableTopology H]

theorem comap (h : GoodContact D μ) (q : H →ₜ* G) (hq : IsOpenEmbedding q) :
    GoodContact (TimeGroup.map q ⁻¹' D) (μ.comap (TimeGroup.map q)) := by
  let f := TimeGroup.map q
  have hf : IsOpenEmbedding f := IsOpenEmbedding.id.prodMap hq
  have hm := hf.measurableEmbedding
  have hr := hm.measurableSet_range
  have he (x) (e : f x = 1) : x = 1 := hf.injective (e.trans (map_one _).symm)
  have ho {s} (hs : 1 ∉ s) : 1 ∉ f '' s := by
    rintro ⟨x,hx,e⟩; exact hs (he x e ▸ hx)
  change GoodContact (f ⁻¹' D) (μ.comap f)
  constructor
  · constructor
    · rw [hm.comap_apply, image_singleton, map_one, h.finite.zero]
    · intro s hs hs1
      rw [hm.comap_apply]
      exact h.finite.lt_top (hs.image hf.continuous) (ho hs1)
  · intro x hx
    rw [mem_preimage, ← h.support (mt (he x) hx),
      Measure.mem_support_iff_forall, Measure.mem_support_iff_forall]
    constructor
    · intro hpos U hU
      have hp := hpos _ ((hf.continuous.tendsto x) hU)
      rw [hm.comap_apply] at hp
      exact hp.trans_le (measure_mono (image_preimage_subset _ _))
    · intro hpos U hU
      rw [hm.comap_apply]
      exact hpos _ (hf.isOpenMap.image_mem_nhds hU)
  · rw [mapOrZero_eq_map measurable_inv.aemeasurable]
    apply hm.map_injective
    have he : f ∘ Inv.inv = Inv.inv ∘ f := funext (map_inv f)
    have hr' : Inv.inv ⁻¹' range f = range f := by
      ext x; rw [mem_preimage]; constructor
      · rintro ⟨y,hy⟩; exact ⟨y⁻¹, by simp [hy]⟩
      · rintro ⟨y,rfl⟩; exact ⟨y⁻¹, by simp⟩
    have hmr := Measure.restrict_map (μ := μ) measurable_inv hr
    rw [hr'] at hmr
    rw [Measure.map_map hm.measurable measurable_inv, he, ← Measure.map_map measurable_inv hm.measurable,
      hm.map_comap, ← hmr, h.inv, restrict_withDensity hr, ← hm.map_comap]
    exact withDensity_map (μ.comap f) hm.measurable
      (TimeGroup.continuous_scale.measurable.inv.ennreal_ofReal)
  · intro z hz
    rw [mapOrZero_eq_map (by fun_prop)]
    apply hm.map_injective
    have he : f ∘ (fun x => z*x*z⁻¹) = (fun x => f z * x * (f z)⁻¹) ∘ f := by
      funext x; simp
    have hr' : (fun x => f z * x * (f z)⁻¹) ⁻¹' range f = range f := by
      ext x; rw [mem_preimage]; constructor
      · rintro ⟨y,hy⟩
        refine ⟨z⁻¹*y*z, ?_⟩
        simp only [map_mul, map_inv, hy, mul_assoc]
        simp
      · rintro ⟨y,rfl⟩
        exact ⟨z*y*z⁻¹, by simp⟩
    have hm' : Measurable (fun x => f z * x * (f z)⁻¹) := by fun_prop
    have hmr := Measure.restrict_map (μ := μ) hm' hr
    rw [hr'] at hmr
    rw [Measure.map_map hm.measurable (by fun_prop), he, ← Measure.map_map hm' hm.measurable,
      hm.map_comap, ← hmr, h.conj _ hz]
  · intro I J r hi hj hi1 hj1 hij1 hR
    rw [hm.comap_apply, hm.comap_apply, hm.comap_apply, image_mul]
    exact h.triangle (hi.image hf.continuous) (hj.image hf.continuous)
      (ho hi1) (ho hj1) (by rw [← image_mul]; exact ho hij1)
      (by rintro _ ⟨x,hx,rfl⟩; exact hR x hx)

end OAI.NumberTheory.Langlands.GoodContact
