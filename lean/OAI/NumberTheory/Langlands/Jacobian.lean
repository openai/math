module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Continuous characters scaling Haar measure

`HasJacobian μ ν f c` packages a change of variables by a constant scale factor.
For a continuous action on a locally compact group by automorphisms, the Jacobian
for Haar measure defines a continuous character.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace OAI.NumberTheory.Langlands

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Change of variables with constant positive Jacobian. -/
structure HasJacobian (μ : Measure X) (ν : Measure Y) (f : X → Y) (c : ℝ) : Prop where
  emb : MeasurableEmbedding f
  surjective : Function.Surjective f
  pos : 0 < c
  map_eq : μ.map f = c.toNNReal⁻¹ • ν

namespace HasJacobian

variable {μ : Measure X} {ν : Measure Y} {τ : Measure Z} {f : X → Y} {g : Y → Z}
  {c d : ℝ}

lemma comp (hg : HasJacobian ν τ g d) (hf : HasJacobian μ ν f c) :
    HasJacobian μ τ (g ∘ f) (d * c) where
  emb := hg.emb.comp hf.emb
  surjective := hg.surjective.comp hf.surjective
  pos := mul_pos hg.pos hf.pos
  map_eq := by
    rw [← Measure.map_map hg.emb.measurable hf.emb.measurable, hf.map_eq,
      Measure.map_smul _ hg.emb.measurable.aemeasurable,
      hg.map_eq, smul_smul, Real.toNNReal_mul hg.pos.le, mul_inv_rev]

lemma of_MP (e : X ≃ᵐ Y) (h : MeasurePreserving e μ ν) :
    HasJacobian μ ν e 1 :=
  ⟨e.measurableEmbedding, e.surjective, one_pos, by simpa using h.map_eq⟩

lemma id (μ : Measure X) : HasJacobian μ μ id 1 :=
  of_MP (MeasurableEquiv.refl X) (.id μ)

variable (hf : HasJacobian μ ν f c)
include hf

lemma ne_zero : c.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hf.pos).ne'

lemma smul_map : c.toNNReal • μ.map f = ν := by
  rw [hf.map_eq, smul_smul, mul_inv_cancel₀ hf.ne_zero, one_smul]

lemma preimage (s : Set Y) :
    μ (f ⁻¹' s) = ENNReal.ofReal c⁻¹ * ν s := by
  rw [← hf.emb.map_apply, hf.map_eq, Measure.smul_apply, ENNReal.ofReal,
    Real.toNNReal_inv]
  rfl

lemma image (s : Set X) :
    ν (f '' s) = ENNReal.ofReal c * μ s := by
  rw [← hf.smul_map, Measure.smul_apply, hf.emb.map_apply,
    Set.preimage_image_eq _ hf.emb.injective]
  rfl

lemma restrict (s : Set Y) :
    HasJacobian (μ.restrict (f ⁻¹' s)) (ν.restrict s) f c := by
  refine ⟨hf.emb, hf.surjective, hf.pos, ?_⟩
  rw [← hf.emb.restrict_map, hf.map_eq, Measure.restrict_smul]

lemma smul (a : ℝ≥0) : HasJacobian (a • μ) (a • ν) f c := by
  refine ⟨hf.emb, hf.surjective, hf.pos, ?_⟩
  rw [Measure.map_smul _ hf.emb.measurable.aemeasurable, hf.map_eq, smul_comm]

lemma unique [SigmaFinite ν] [NeZero ν] (hf' : HasJacobian μ ν f d) :
    c = d := by
  obtain ⟨i, hi⟩ := exists_pos_measure_of_cover (iUnion_spanningSets ν) (NeZero.ne ν)
  have h := (hf.preimage (spanningSets ν i)).symm.trans (hf'.preimage _)
  exact inv_injective ((ENNReal.ofReal_eq_ofReal_iff (inv_nonneg.mpr hf.pos.le)
    (inv_nonneg.mpr hf'.pos.le)).mp ((ENNReal.mul_left_inj hi.ne'
      (measure_spanningSets_lt_top _ _).ne).mp h))

lemma lintegral (u : Y → ℝ≥0∞) :
    ∫⁻ x, u (f x) ∂μ = ENNReal.ofReal c⁻¹ * ∫⁻ y, u y ∂ν := by
  rw [← hf.emb.lintegral_map, hf.map_eq, lintegral_smul_measure, ENNReal.ofReal,
    Real.toNNReal_inv]
  rfl

lemma integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : Y → E) :
    ∫ x, u (f x) ∂μ = c⁻¹ • ∫ y, u y ∂ν := by
  rw [← hf.emb.integral_map, hf.map_eq, integral_smul_nnreal_measure,
    NNReal.smul_def, NNReal.coe_inv, Real.coe_toNNReal _ hf.pos.le]

lemma integrable {E : Type*} [NormedAddCommGroup E] {u : Y → E} :
    Integrable (fun x ↦ u (f x)) μ ↔ Integrable u ν := by
  rw [← Function.comp_def, ← hf.emb.integrable_map_iff, hf.map_eq]
  exact integrable_smul_measure
    (ENNReal.coe_ne_zero.mpr (inv_ne_zero hf.ne_zero)) ENNReal.coe_ne_top

omit hf

lemma symm {e : X ≃ᵐ Y} (h : HasJacobian μ ν e c) :
    HasJacobian ν μ e.symm c⁻¹ := by
  refine ⟨e.symm.measurableEmbedding, e.symm.surjective, inv_pos.mpr h.pos, ?_⟩
  rw [Real.toNNReal_inv, inv_inv, ← h.smul_map,
    Measure.map_smul _ e.symm.measurable.aemeasurable,
    Measure.map_map e.symm.measurable e.measurable]
  simp

lemma pi {ι : Type*} [Fintype ι] {A B : ι → Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSpace (B i)] {m : ∀ i, Measure (A i)} {n : ∀ i, Measure (B i)}
    [∀ i, SigmaFinite (n i)] {p : ∀ i, A i → B i} {z : ι → ℝ}
    (h : ∀ i, HasJacobian (m i) (n i) (p i) (z i)) :
    HasJacobian (Measure.pi m) (Measure.pi n) (fun x i ↦ p i (x i)) (∏ i, z i) := by
  let e (i) := Equiv.ofBijective (p i) ⟨(h i).emb.injective, (h i).surjective⟩
  let d := MeasurableEquiv.piCongrRight (fun i ↦
    { e i with
      measurable_toFun := (h i).emb.measurable
      measurable_invFun := (h i).emb.measurable_comp_iff.mp
        (by change Measurable (e i ∘ (e i).symm); simp [measurable_id]) })
  have hz := Finset.prod_pos (s := Finset.univ) (fun i _ ↦ (h i).pos)
  refine ⟨d.measurableEmbedding, d.surjective, hz, ?_⟩
  have hσ (i) : SigmaFinite ((m i).map (p i)) := by rw [(h i).map_eq]; infer_instance
  have eq : (∏ i, z i).toNNReal = ∏ i, (z i).toNNReal := by
    ext
    rw [Real.coe_toNNReal _ hz.le, NNReal.coe_prod]
    exact Finset.prod_congr rfl fun i _ ↦ (Real.coe_toNNReal _ (h i).pos.le).symm
  rw [Measure.pi_map_pi (fun i ↦ (h i).emb.measurable.aemeasurable),
    eq, ← Finset.prod_inv_distrib]
  refine Measure.pi_eq fun s _ ↦ ?_
  simp only [fun i ↦ (h i).map_eq, Measure.smul_apply, Measure.pi_pi, ENNReal.smul_def,
    smul_eq_mul, ENNReal.ofNNReal_finsetProd, Finset.prod_mul_distrib]

end HasJacobian

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace H] [TopologicalSpace H]
  [LocallyCompactSpace H] [SecondCountableTopology H] [T2Space H] [BorelSpace H]

section mul

variable [Group H] [IsTopologicalGroup H]

lemma HasJacobian.haar {μ : Measure H} [IsHaarMeasure μ] {f : H → H} {c : ℝ}
    (h : HasJacobian μ μ f c) (ν : Measure H) [IsHaarMeasure ν] :
    HasJacobian ν ν f c := by
  rw [isMulLeftInvariant_eq_smul_of_regular ν μ]
  exact h.smul _

lemma exists_jacobian_action (μ : Measure H) [IsHaarMeasure μ]
    (a : G → H → H) (hc : Continuous (Function.uncurry a))
    (hm : ∀ g x y, a g (x * y) = a g x * a g y)
    (h1 : ∀ x, a 1 x = x) (ha : ∀ g g' x, a (g * g') x = a g (a g' x)) :
    ∃ δ : G →* ℝ≥0, Continuous δ ∧ ∀ g, HasJacobian μ μ (a g) (δ g) := by
  let e (g : G) : H ≃ₜ H :=
    { toFun := a g
      invFun := a g⁻¹
      left_inv := fun x ↦ by rw [← ha, inv_mul_cancel, h1]
      right_inv := fun x ↦ by rw [← ha, mul_inv_cancel, h1]
      continuous_toFun := hc.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := hc.comp (continuous_const.prodMk continuous_id) }
  have mh (g) : IsHaarMeasure (μ.map (a g)) :=
    isHaarMeasure_map μ (.mk' (a g) (hm g)) (e g).continuous
      (e g).surjective (e g).map_cocompact.le
  let s (g) := (μ.map (a g)).haarScalarFactor μ
  have hs (g) : 0 < s g := haarScalarFactor_pos_of_isHaarMeasure _ _
  have hj (g) : HasJacobian μ μ (a g) ((s g)⁻¹ : ℝ≥0) := by
    refine ⟨(e g).measurableEmbedding, (e g).surjective,
      NNReal.coe_pos.mpr (inv_pos.mpr (hs g)), ?_⟩
    rw [Real.toNNReal_coe, inv_inv]
    exact isMulLeftInvariant_eq_smul_of_regular _ _
  have ho : (s 1)⁻¹ = 1 := by
    refine NNReal.eq ((hj 1).unique ?_)
    rw [show a 1 = id from funext h1]
    exact HasJacobian.id μ
  have hp (g g') : (s (g * g'))⁻¹ = (s g)⁻¹ * (s g')⁻¹ := by
    refine NNReal.eq ((hj _).unique ?_)
    rw [show a (g * g') = a g ∘ a g' from funext (ha g g')]
    exact (hj g).comp (hj g')
  refine ⟨⟨⟨fun g ↦ (s g)⁻¹, ho⟩, hp⟩, Continuous.inv₀ ?_ (fun g ↦ (hs g).ne'), hj⟩
  obtain ⟨f, hf⟩ := exists_continuous_nonneg_pos (1 : H)
  have ct : Continuous (fun g ↦ ∫ x, f (a g x) ∂μ) := by
    have hi : Continuous (fun p : G × H ↦ a p.1⁻¹ p.2) :=
      hc.comp (continuous_fst.inv.prodMk continuous_snd)
    refine continuous_iff_continuousAt.mpr fun g ↦ ?_
    obtain ⟨K, hK, hg⟩ := exists_compact_mem_nhds g
    exact (continuousOn_integral_of_compact_support (f := fun g x ↦ f (a g x))
      ((hK.prod hf.1).image hi) (f.continuous.comp hc).continuousOn
      (fun p x hp hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦
        hx ⟨(p, a p x), ⟨hp, h⟩, (e p).symm_apply_apply x⟩)).continuousAt hg
  rw [NNReal.isEmbedding_coe.continuous_iff]
  refine (ct.div_const (∫ x, f x ∂μ)).congr fun g ↦ ?_
  refine Eq.trans ?_ (haarScalarFactor_eq_integral_div_of_continuous_nonneg_pos
    (μ.map (a g)) μ hf).symm
  rw [(hj g).emb.integral_map]

end mul

variable [AddGroup H] [IsTopologicalAddGroup H]

lemma HasJacobian.addHaar {μ : Measure H} [IsAddHaarMeasure μ] {f : H → H} {c : ℝ}
    (h : HasJacobian μ μ f c) (ν : Measure H) [IsAddHaarMeasure ν] :
    HasJacobian ν ν f c := by
  rw [isAddLeftInvariant_eq_smul_of_regular ν μ]
  exact h.smul _

lemma exists_jacobian_add_action (μ : Measure H) [IsAddHaarMeasure μ]
    (a : G → H → H) (hc : Continuous (Function.uncurry a))
    (hm : ∀ g x y, a g (x + y) = a g x + a g y)
    (h1 : ∀ x, a 1 x = x) (ha : ∀ g g' x, a (g * g') x = a g (a g' x)) :
    ∃ δ : G →* ℝ≥0, Continuous δ ∧ ∀ g, HasJacobian μ μ (a g) (δ g) := by
  let : Group H := inferInstanceAs (Group (Multiplicative H))
  have : IsTopologicalGroup H := inferInstanceAs (IsTopologicalGroup (Multiplicative H))
  have : IsHaarMeasure μ := {
    map_mul_left_eq_self := fun g ↦ map_add_left_eq_self μ g
  }
  exact exists_jacobian_action μ a hc hm h1 ha

end OAI.NumberTheory.Langlands
