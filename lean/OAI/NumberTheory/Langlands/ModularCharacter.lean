module

public import OAI.NumberTheory.Langlands.HaarBase

/-!
# Modular character and unimodular groups
-/

public section

namespace OAI.NumberTheory.Langlands

open MeasureTheory MeasureTheory.Measure Topology TopologicalSpace
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]

lemma modularCharacter_pos (g : G) : 0 < modularCharacter g :=
  modularCharacterFun_pos g

open scoped Pointwise in
@[fun_prop]
lemma continuous_modularCharacter : Continuous (modularCharacter (G := G)) := by
  borelize G
  let dg : Measure G := haar
  obtain ⟨f, hf⟩ := exists_continuous_nonneg_pos (1 : G)
  have cont : Continuous fun g ↦ ∫ x, f (x * g) ∂dg := by
    rw [continuous_iff_continuousAt]
    intro g
    obtain ⟨K, hK, hg⟩ := exists_compact_mem_nhds g
    refine (continuousOn_integral_of_compact_support (f := fun p x ↦ f (x * p))
      (hf.1.mul hK.inv)
      ((f.continuous.comp (continuous_snd.mul continuous_fst)).continuousOn)
      ?_).continuousAt hg
    intro p x hp hx
    exact image_eq_zero_of_notMem_tsupport fun h ↦ hx ⟨_, h, _, Set.inv_mem_inv.mpr hp,
      mul_inv_cancel_right ..⟩
  rw [NNReal.isEmbedding_coe.continuous_iff]
  apply (cont.div_const (∫ x, f x ∂dg)).congr
  intro g
  symm
  change (modularCharacterFun g : ℝ) = _
  rw [modularCharacterFun_eq_haarScalarFactor dg,
      haarScalarFactor_eq_integral_div_of_continuous_nonneg_pos _ _ (f := f) hf,
      integral_map ((measurable_id'.mul_const g).aemeasurable)
        f.continuous.aestronglyMeasurable]

section

variable [MeasurableSpace G] [BorelSpace G]

lemma modularCharacter_eq_of_map (dg : Measure G) [IsHaarMeasure dg]
    (g : G) (a : ℝ≥0) (h : dg.map (· * g) = a • dg) : modularCharacter g = a := by
  change modularCharacterFun g = a
  rw [modularCharacterFun_eq_haarScalarFactor dg]
  calc
    _ = (a • dg).haarScalarFactor dg := by congr
    _ = a := by rw [haarScalarFactor_smul, haarScalarFactor_self, smul_eq_mul, mul_one]

lemma unimodular_of_right (dg : Measure G) [IsHaarMeasure dg]
    [IsMulRightInvariant dg] : Unimodular G :=
  ⟨fun g ↦ modularCharacter_eq_of_map dg g 1 (by simp [map_mul_right_eq_self])⟩

variable {dg : Measure G} [IsHaarMeasure dg] [InnerRegular dg]

lemma map_mul_right (g : G) : dg.map (· * g) = modularCharacter g • dg :=
  map_right_mul_eq_modularCharacterFun_smul dg g

lemma lintegral_mul_right (f : G → ℝ≥0∞) (g : G) :
    ∫⁻ x, f (x * g) ∂dg = modularCharacter g • ∫⁻ x, f x ∂dg := by
  refine (lintegral_map_equiv f (MeasurableEquiv.mulRight g)).symm.trans ?_
  rw [show ⇑(MeasurableEquiv.mulRight g) = (· * g) from rfl, map_mul_right,
      lintegral_smul_measure]

lemma integral_mul_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : G → E) (g : G) :
    ∫ x, f (x * g) ∂dg = modularCharacter g • ∫ x, f x ∂dg := by
  refine (integral_map_equiv (MeasurableEquiv.mulRight g) f).symm.trans ?_
  rw [show ⇑(MeasurableEquiv.mulRight g) = (· * g) from rfl, map_mul_right,
      integral_smul_nnreal_measure]

variable (dg)

lemma Unimodular.right [Unimodular G] : IsMulRightInvariant dg :=
  ⟨fun g ↦ by simp [map_mul_right]⟩

end

instance (priority := low) unimodular_comm (A : Type*) [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] [LocallyCompactSpace A] : Unimodular A := by
  borelize A
  exact unimodular_of_right haar

instance isHaar_count {D : Type*} [Group D] [TopologicalSpace D] [DiscreteTopology D]
    [MeasurableSpace D] [BorelSpace D] : IsHaarMeasure (count : Measure D) where
  lt_top_of_isCompact _ h := count_apply_lt_top.mpr h.finite_of_discrete
  open_pos _ _ := count_ne_zero

instance (priority := low) unimodular_discrete [DiscreteTopology G] : Unimodular G := by
  borelize G
  exact unimodular_of_right count

lemma modularCharacter_of_compact (K : Subgroup G) (hK : IsCompact (K : Set G))
    {g : G} (hg : g ∈ K) : modularCharacter g = 1 := by
  obtain ⟨M, hM⟩ := (hK.image continuous_modularCharacter).bddAbove
  have le x (hx : x ∈ K) : modularCharacter x ≤ 1 := by
    by_contra! h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M h
    rw [← map_pow] at hn
    exact hn.not_ge (hM (Set.mem_image_of_mem _ (K.pow_mem hx n)))
  refine le_antisymm (le g hg) ?_
  calc
    1 = modularCharacter g * modularCharacter g⁻¹ := by rw [← map_mul]; simp
    _ ≤ _ := mul_le_of_le_one_right bot_le (le _ (K.inv_mem hg))

instance (priority := low) unimodular_compact [CompactSpace G] : Unimodular G :=
  ⟨fun _ ↦ modularCharacter_of_compact ⊤ isCompact_univ trivial⟩

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H]
  [SecondCountableTopology G] [T2Space G]

lemma modularCharacter_equiv (e : G ≃ₜ* H) (g : G) :
    modularCharacter (e g) = modularCharacter g := by
  borelize G H
  let dg : Measure G := haar
  apply modularCharacter_eq_of_map (dg.map e)
  have em : Measurable e := e.continuous.measurable
  rw [map_map (measurable_id'.mul_const _) em, ← Measure.map_smul _ em.aemeasurable, ← map_mul_right,
      map_map em (measurable_id'.mul_const _)]
  simp [Function.comp_def]

lemma Unimodular.equiv [Unimodular G] (e : G ≃ₜ* H) : Unimodular H := by
  constructor
  intro h
  obtain ⟨g, rfl⟩ := e.surjective h
  simp [modularCharacter_equiv]

variable [SecondCountableTopology H] [T2Space H]

lemma modularCharacter_prod (x : G × H) :
    modularCharacter x = modularCharacter x.1 * modularCharacter x.2 := by
  borelize G H
  apply modularCharacter_eq_of_map (haar.prod haar)
  refine (map_prod_map _ _ (measurable_id'.mul_const x.1)
    (measurable_id'.mul_const x.2)).symm.trans ?_
  rw [map_mul_right, prod_smul_left, map_mul_right, prod_smul_right, smul_smul]

instance [Unimodular G] [Unimodular H] : Unimodular (G × H) where
  mod_eq_one x := by simp [modularCharacter_prod]

section

variable [MeasurableSpace G] [BorelSpace G] {dg : Measure G} [IsHaarMeasure dg]

lemma lintegral_inv_mod {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, modularCharacter x • f x⁻¹ ∂dg = ∫⁻ x, f x ∂dg := by
  obtain ⟨K, hK, hn⟩ := exists_compact_mem_nhds (1 : G)
  let b : G → ℝ≥0∞ := K.indicator fun _ ↦ 1
  have hb : Measurable b := measurable_const.indicator hK.measurableSet
  have ib : ∫⁻ x, b x ∂dg = dg K := by simp [b, lintegral_indicator hK.measurableSet]
  apply (ENNReal.mul_right_inj (a := ∫⁻ x, b x ∂dg)
    (by rw [ib]; exact (measure_pos_of_mem_nhds dg hn).ne')
    (by rw [ib]; exact hK.measure_ne_top)).mp
  symm
  calc
    _ = ∫⁻ x, ∫⁻ y, b x * f (x⁻¹ * y) ∂dg ∂dg := by
      rw [← lintegral_mul_const _ hb]
      apply lintegral_congr
      intro x
      rw [lintegral_const_mul, lintegral_mul_left_eq_self]
      exact hf.comp (measurable_const.mul measurable_id')
    _ = ∫⁻ y, ∫⁻ z, b (y * z) * f z⁻¹ ∂dg ∂dg := by
      rw [lintegral_lintegral_swap (((hb.comp measurable_fst).mul
        (hf.comp (measurable_fst.inv.mul measurable_snd))).aemeasurable)]
      apply lintegral_congr
      intro y
      rw [← lintegral_mul_left_eq_self _ y]
      simp
    _ = _ := by
      rw [lintegral_lintegral_swap (((hb.comp (measurable_fst.mul measurable_snd)).mul
        (hf.comp measurable_snd.inv)).aemeasurable), ← lintegral_const_mul]
      · apply lintegral_congr
        intro z
        have bm : Measurable fun x ↦ b (x * z) := hb.comp (measurable_id'.mul_const z)
        rw [lintegral_mul_const _ bm, lintegral_mul_right]
        rw [smul_mul_assoc, mul_smul_comm]
      · exact continuous_modularCharacter.measurable.smul (hf.comp measurable_inv)

lemma lintegral_inv {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x⁻¹ ∂dg = ∫⁻ x, modularCharacter x • f x ∂dg := by
  symm
  simpa only [inv_inv] using
    lintegral_inv_mod (dg := dg) (f := fun x ↦ f x⁻¹) (hf.comp measurable_inv)

variable (dg)

lemma Unimodular.inv [Unimodular G] : IsInvInvariant dg := by
  constructor
  ext s hs
  have f : Measurable (s.indicator (fun _ ↦ (1 : ℝ≥0∞))) := measurable_const.indicator hs
  change (dg.map Inv.inv) s = _
  simpa [← lintegral_map f measurable_inv, lintegral_indicator hs] using
    lintegral_inv (dg := dg) f

end

end OAI.NumberTheory.Langlands
