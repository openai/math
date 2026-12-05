module

public import OAI.Yamabe.Manifolds.DensityChangeOfVariables
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace OAI

/-! Elementary calculus of change-of-variable `ChangeOfVariables`.

* Pass to measurable subsets/image subsets.
* Convert to equality of measures.
* Integrals on images, no regularity on integrand required.
* Composition. -/

@[expose] public section
noncomputable section

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal NNReal

namespace Yamabe.Manifolds

namespace ChangeOfVariables

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Y} {κ : Measure Z} {f : X → Y} {g : Y → Z}
  {s t : Set X} {u : Set Y} {w : X → ℝ} {v : Y → ℝ}
variable (h : ChangeOfVariables μ ν f s w)

lemma embedding_cancel (hg : MeasurableEmbedding g) (hgf : MeasurableEmbedding (g ∘ f)) :
    MeasurableEmbedding f :=
  ⟨hgf.injective.of_comp, hg.measurable_comp_iff.mp hgf.measurable, fun _ hs => by
    rw [←hg.measurableSet_image, ←image_comp]; exact hgf.measurableSet_image' hs⟩

lemma embedding_inclusion (ht : MeasurableSet t) (hs : MeasurableSet s) (hts : t ⊆ s) :
    MeasurableEmbedding (inclusion hts) :=
  embedding_cancel (.subtype_coe hs) (.subtype_coe ht)

include h

lemma subtype : MeasurableEmbedding (Subtype.val : s → X) := .subtype_coe h.measurableSet
lemma injOn : InjOn f s := injOn_iff_injective.mpr h.embedding.injective
lemma measurableSet_image : MeasurableSet (f '' s) := by
  rw [←range_domRestrict]; exact h.embedding.measurableSet_range
lemma measure_image : ν (f '' s) = ∫⁻ x in s, ENNReal.ofReal (w x) ∂μ :=
  h.mass s Subset.rfl h.measurableSet

lemma aemeasurable : AEMeasurable w (μ.restrict s) :=
  aemeasurable_restrict_of_measurable_subtype h.measurableSet h.measurable
lemma aemeasurable_map {μ' : Measure X} : AEMeasurable f (μ'.restrict s) :=
  aemeasurable_restrict_of_measurable_subtype h.measurableSet h.embedding.measurable

lemma mono (hts : t ⊆ s) (ht : MeasurableSet t) : ChangeOfVariables μ ν f t w :=
  ⟨ht, h.embedding.comp (embedding_inclusion ht h.measurableSet hts),
    h.measurable.comp (measurable_inclusion hts), fun x hx => h.nonneg x (hts hx),
    fun z hz => h.mass z (hz.trans hts)⟩

lemma congr {f' : X → Y} {w' : X → ℝ} (hf : EqOn f f' s) (hw : EqOn w w' s) :
    ChangeOfVariables μ ν f' s w' := by
  have hf' : s.domRestrict f' = s.domRestrict f := funext fun x => (hf x.prop).symm
  have hw' : s.domRestrict w' = s.domRestrict w := funext fun x => (hw x.prop).symm
  refine ⟨h.measurableSet, hf' ▸ h.embedding, hw' ▸ h.measurable,
    fun x hx => hw hx ▸ h.nonneg x hx, fun t ht mt => ?_⟩
  rw [←(hf.mono ht).image_eq, h.mass t ht mt]
  exact setLIntegral_congr_fun mt fun x hx => congrArg _ (hw (ht hx))

lemma congr_weight {w' : X → ℝ} (hw : EqOn w w' s) : ChangeOfVariables μ ν f s w' :=
    h.congr (fun _ _ => rfl) hw

lemma comap :
    ν.comap (s.domRestrict f) =
    (μ.withDensity fun x => ENNReal.ofReal (w x)).comap (Subtype.val : s → X) := by
  ext b hb
  have hm := h.subtype.measurableSet_image' hb
  rw [h.embedding.comap_apply, h.subtype.comap_apply, withDensity_apply _ hm,
    domRestrict_eq, image_comp]
  exact h.mass _ image_val_subset hm

lemma restrict_image :
    ν.restrict (f '' s) =
    ((μ.withDensity fun x => ENNReal.ofReal (w x)).comap Subtype.val).map (s.domRestrict f) := by
  rw [←h.comap, h.embedding.map_comap, range_domRestrict]

omit h in
lemma map_restrict_subtype (hs : MeasurableSet s) (hf : Measurable (s.domRestrict f)) :
    (μ.restrict s).map f = (μ.comap Subtype.val).map (s.domRestrict f) := by
  rw [←map_comap_subtype_coe hs]
  exact AEMeasurable.map_map_of_aemeasurable (by
    rw [map_comap_subtype_coe hs]
    exact aemeasurable_restrict_of_measurable_subtype hs hf)
    measurable_subtype_coe.aemeasurable

/-- Pushforward form. Essential even if `f` not globally measurable. -/
lemma map_restrict :
    ((μ.withDensity fun x => ENNReal.ofReal (w x)).restrict s).map f = ν.restrict (f '' s) := by
  rw [map_restrict_subtype h.measurableSet h.embedding.measurable, ←h.restrict_image]

omit h in
lemma of_map_restrict (hs : MeasurableSet s) (hf : MeasurableEmbedding (s.domRestrict f))
    (hm : Measurable (s.domRestrict w)) (hw : ∀ x ∈ s, 0 ≤ w x)
    (hmap : ((μ.withDensity fun x => ENNReal.ofReal (w x)).restrict s).map f =
      ν.restrict (f '' s)) :
    ChangeOfVariables μ ν f s w := by
  refine ⟨hs, hf, hm, hw, fun t ht mt => ?_⟩
  have hft : MeasurableEmbedding (t.domRestrict f) := hf.comp (embedding_inclusion mt hs ht)
  have mft := (range_domRestrict .. ▸ hft.measurableSet_range : MeasurableSet (f '' t))
  have i := injOn_iff_injective.mpr hf.injective
  have e : ν.restrict (f '' s) (f '' t) = ν (f '' t) := by
    rw [Measure.restrict_apply mft, inter_eq_self_of_subset_left (image_mono ht)]
  rw [←e, ←hmap, Measure.map_apply_of_aemeasurable
    (aemeasurable_restrict_of_measurable_subtype hs hf.measurable) mft, Measure.restrict_apply' hs,
    i.preimage_image_inter ht, withDensity_apply _ mt]

lemma target_congr {ν' : Measure Y} (he : ν.restrict (f '' s) = ν'.restrict (f '' s)) :
    ChangeOfVariables μ ν' f s w :=
  of_map_restrict h.measurableSet h.embedding h.measurable h.nonneg (h.map_restrict.trans he)

lemma lintegral_image (g : Y → ℝ≥0∞) :
    ∫⁻ y in f '' s, g y ∂ν = ∫⁻ x in s, ENNReal.ofReal (w x) * g (f x) ∂μ := by
  trans ∫⁻ x in s, g (f x) ∂(μ.withDensity fun x => ENNReal.ofReal (w x))
  · rw [h.restrict_image, h.embedding.lintegral_map,
      ←map_comap_subtype_coe h.measurableSet, h.subtype.lintegral_map]
    rfl
  · exact setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ _
      h.aemeasurable.ennreal_ofReal _ h.measurableSet (.of_forall fun _ => ENNReal.ofReal_lt_top)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma integral_image (g : Y → V) :
    ∫ y in f '' s, g y ∂ν = ∫ x in s, w x • g (f x) ∂μ := by
  trans ∫ x in s, g (f x) ∂(μ.withDensity fun x => ENNReal.ofReal (w x))
  · rw [h.restrict_image, h.embedding.integral_map,
      ←map_comap_subtype_coe h.measurableSet, h.subtype.integral_map]
    rfl
  · rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ h.aemeasurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top) _ h.measurableSet]
    exact setIntegral_congr_fun h.measurableSet fun x hx => by
      rw [ENNReal.toReal_ofReal (h.nonneg x hx)]

lemma integrableOn_image (g : Y → V) :
    IntegrableOn g (f '' s) ν ↔ IntegrableOn (fun x => w x • g (f x)) s μ := by
  unfold IntegrableOn
  trans Integrable (g ∘ f) ((μ.withDensity fun x => ENNReal.ofReal (w x)).restrict s)
  · rw [h.restrict_image, h.embedding.integrable_map_iff,
      ←map_comap_subtype_coe h.measurableSet, h.subtype.integrable_map_iff]
    rfl
  · rw [restrict_withDensity h.measurableSet,
      integrable_withDensity_iff_integrable_smul₀' h.aemeasurable.ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact integrableOn_congr_fun (fun x hx => by
      rw [ENNReal.toReal_ofReal (h.nonneg x hx)]; rfl) h.measurableSet

omit h in
lemma comp (hg : ChangeOfVariables ν κ g u v) (hf : ChangeOfVariables μ ν f s w) (hm : MapsTo f s u) :
    ChangeOfVariables μ κ (g ∘ f) s (fun x => w x * v (f x)) := by
  have ef : MeasurableEmbedding (hm.restrict f s u) :=
    embedding_cancel hg.subtype hf.embedding
  refine ⟨hf.measurableSet, hg.embedding.comp ef,
    hf.measurable.mul (hg.measurable.comp ef.measurable),
    fun x hx => mul_nonneg (hf.nonneg x hx) (hg.nonneg _ (hm hx)),
    fun t ht mt => ?_⟩
  rw [image_comp, hg.mass _ (hm.mono_left ht).image_subset
    (hf.mono ht mt).measurableSet_image, (hf.mono ht mt).lintegral_image]
  exact setLIntegral_congr_fun mt fun x hx => (ENNReal.ofReal_mul (hf.nonneg x (ht hx))).symm

lemma measurableSet_preimage (hu : MeasurableSet u) : MeasurableSet (f ⁻¹' u ∩ s) := by
  rw [←show range (Subtype.val : s → X) = s from Subtype.range_val, ←image_preimage_eq_inter_range]
  exact h.subtype.measurableSet_image' (h.embedding.measurable hu)

/-- Cancel a parametrization of the source (assuming the other `ChangeOfVariables` fields). -/
lemma of_comp (he : f '' s = u) (hg : MeasurableEmbedding (u.domRestrict g))
    (hm : Measurable (u.domRestrict v)) (hv : ∀ y ∈ u, 0 ≤ v y)
    (hc : ChangeOfVariables μ κ (g ∘ f) s (fun x => w x * v (f x))) :
    ChangeOfVariables ν κ g u v := by
  subst u
  refine ⟨h.measurableSet_image, hg, hm, hv, fun t ht mt => ?_⟩
  have e : f '' (f ⁻¹' t ∩ s) = t := by
    rw [image_preimage_inter, inter_eq_self_of_subset_left ht]
  have m := h.measurableSet_preimage mt
  rw [←e, ←image_comp, hc.mass _ inter_subset_right m,
    (h.mono inter_subset_right m).lintegral_image]
  exact setLIntegral_congr_fun m fun x hx => ENNReal.ofReal_mul (h.nonneg x hx.2)

omit h

lemma id_withDensity (μ : Measure X) (hs : MeasurableSet s)
    (hm : Measurable (s.domRestrict w)) (hw : ∀ x ∈ s, 0 ≤ w x) :
    ChangeOfVariables μ (μ.withDensity fun x => ENNReal.ofReal (w x)) id s w :=
  ⟨hs, .subtype_coe hs, hm, hw, fun t _ mt => by rw [image_id, withDensity_apply _ mt]⟩

lemma of_preserving (hf : MeasurePreserving f μ ν) (he : MeasurableEmbedding f)
    (hs : MeasurableSet s) : ChangeOfVariables μ ν f s (fun _ => 1) :=
  ⟨hs, he.comp (.subtype_coe hs), measurable_const, fun _ _ => zero_le_one, fun t _ _ => by
    rw [←hf.map_eq, he.map_apply, he.injective.preimage_image]
    simp⟩

lemma refl (μ : Measure X) (hs : MeasurableSet s) : ChangeOfVariables μ μ id s (fun _ => 1) :=
  of_preserving (.id μ) .id hs

lemma map_restrict_one (h : ChangeOfVariables μ ν f s (fun _ => 1)) :
    (μ.restrict s).map f = ν.restrict (f '' s) := by
  rw [←h.map_restrict]
  simp [withDensity_const]

lemma exists_target (μ : Measure X) (hs : MeasurableSet s)
    (hf : MeasurableEmbedding (s.domRestrict f))
    (hm : Measurable (s.domRestrict w)) (hw : ∀ x ∈ s, 0 ≤ w x) :
    ∃ ν, ChangeOfVariables μ ν f s w := by
  refine ⟨((μ.withDensity fun x => ENNReal.ofReal (w x)).restrict s).map f,
    of_map_restrict hs hf hm hw ?_⟩
  rw [map_restrict_subtype hs hf.measurable, hf.restrict_map,
    ←range_domRestrict, preimage_range, Measure.restrict_univ]

lemma target_unique {ν' : Measure Y} (h : ChangeOfVariables μ ν f s w)
    (h' : ChangeOfVariables μ ν' f s w) :
    ν.restrict (f '' s) = ν'.restrict (f '' s) := h.map_restrict.symm.trans h'.map_restrict

omit [MeasurableSpace X] in
lemma image_glue [TopologicalSpace X] [SecondCountableTopology X] {ν' : Measure Y}
    (hloc : ∀ x ∈ s, ∃ t ⊆ s, t ∈ 𝓝[s] x ∧ ν.restrict (f '' t) = ν'.restrict (f '' t)) :
    ν.restrict (f '' s) = ν'.restrict (f '' s) := by
  choose! t ht hn he using hloc
  obtain ⟨b, hb, hc, hcover⟩ := countable_cover_nhdsWithin hn
  rw [hcover.antisymm (iUnion₂_subset fun x hx => ht x (hb hx)), image_iUnion₂,
    Measure.restrict_biUnion_congr hc]
  exact fun x hx => he x (hb hx)

lemma restrict_glue [TopologicalSpace X] [SecondCountableTopology X] {μ' : Measure X}
    (hloc : ∀ x ∈ s, ∃ t ⊆ s, t ∈ 𝓝[s] x ∧ μ.restrict t = μ'.restrict t) :
    μ.restrict s = μ'.restrict s := by
  rw [←image_id (s := s)]
  exact image_glue (by simpa only [image_id] using hloc)

lemma glue [TopologicalSpace X] [SecondCountableTopology X]
    (hs : MeasurableSet s) (hf : MeasurableEmbedding (s.domRestrict f))
    (hm : Measurable (s.domRestrict w)) (hw : ∀ x ∈ s, 0 ≤ w x)
    (hloc : ∀ x ∈ s, ∃ t ⊆ s, t ∈ 𝓝[s] x ∧ ChangeOfVariables μ ν f t w) :
    ChangeOfVariables μ ν f s w := by
  obtain ⟨ν', h'⟩ := exists_target μ hs hf hm hw
  refine h'.target_congr (image_glue fun x hx => ?_)
  obtain ⟨t, ht, hn, h⟩ := hloc x hx
  exact ⟨t, ht, hn, (h'.mono ht h.measurableSet).target_unique h⟩

/-- Glue measures constructed on charts. No countability needed for existence. -/
lemma exists_glue {ι : Type*} (u : ι → Set X) (hu : ∀ i, MeasurableSet (u i)) (m : ι → Measure X)
    (hc : ∀ i j, (m i).restrict (u i ∩ u j) = (m j).restrict (u i ∩ u j)) :
    ∃ μ : Measure X, ∀ i, μ.restrict (u i) = (m i).restrict (u i) := by
  let μ := ⨆ i, (m i).restrict (u i)
  have hl (i) : (m i).restrict (u i) ≤ μ := le_iSup (fun i => (m i).restrict (u i)) i
  refine ⟨μ, fun i => le_antisymm ?_ ?_⟩
  · have h : μ ≤ (m i) + μ.restrict (u i)ᶜ := by
      refine iSup_le fun j => ?_
      rw [←Measure.restrict_add_restrict_compl (μ := (m j).restrict (u j)) (hu i)]
      refine add_le_add ?_ (Measure.restrict_mono Subset.rfl (hl j))
      rw [Measure.restrict_restrict (hu i), ←hc i j]
      exact Measure.restrict_le_self
    have h' := Measure.restrict_mono (subset_refl (u i)) h
    rwa [Measure.restrict_add, Measure.restrict_restrict (hu i), inter_compl_self,
      Measure.restrict_empty, add_zero] at h'
  · have h := Measure.restrict_mono (subset_refl (u i)) (hl i)
    rwa [Measure.restrict_restrict (hu i), inter_self] at h

include h

lemma image_eq (ht : t ⊆ s) :
    ν (f '' t) = μ.withDensity (fun x => ENNReal.ofReal (w x)) t := by
  have e : Subtype.val '' ((Subtype.val : s → X) ⁻¹' t) = t := by
    rw [image_preimage_eq_inter_range, Subtype.range_val, inter_eq_self_of_subset_left ht]
  rw [←e, ←h.subtype.comap_apply, ←h.comap, h.embedding.comap_apply, ←image_comp]
  rfl

lemma image_null (ht : t ⊆ s) (hn : μ t = 0) : ν (f '' t) = 0 := by
  rw [h.image_eq ht]
  exact withDensity_absolutelyContinuous _ _ hn

lemma image_null_iff (hp : ∀ x ∈ s, 0 < w x) (ht : t ⊆ s) :
    ν (f '' t) = 0 ↔ μ t = 0 := by
  refine ⟨fun hn => ?_, h.image_null ht⟩
  rw [h.image_eq ht] at hn
  have ac := withDensity_absolutelyContinuous' h.aemeasurable.ennreal_ofReal
    ((ae_restrict_mem h.measurableSet).mono fun x hx => (ENNReal.ofReal_pos.mpr (hp x hx)).ne')
  have : μ.restrict s t = 0 := ac (by
    rw [←restrict_withDensity h.measurableSet, Measure.restrict_apply' h.measurableSet,
      inter_eq_self_of_subset_left ht, hn])
  rwa [Measure.restrict_apply' h.measurableSet, inter_eq_self_of_subset_left ht] at this

end ChangeOfVariables

end Yamabe.Manifolds

end

end

end OAI
