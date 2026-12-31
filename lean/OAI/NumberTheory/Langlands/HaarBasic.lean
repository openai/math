module

public import OAI.NumberTheory.Langlands.ModularCharacter
public import OAI.MeasureTheory.Langlands.QuotientHaarExistence
public import OAI.MeasureTheory.Langlands.IntegralEquiv

/-!
# Basic properties and uniqueness of quotient integration
-/

public section

namespace OAI.NumberTheory.Langlands

open MeasureTheory.Langlands

open _root_.MeasureTheory MeasureTheory.Measure Topology TopologicalSpace
open scoped ENNReal NNReal

variable {E : Type*}
  {G H : Type*} [Group G] [Group H]
  {i : H →* G}

section

variable [MeasurableSpace G] [MeasurableSpace H]
  {dg : Measure G} {dh : Measure H} {ν : Measure G}

lemma IsQHaar.smul (h : IsQHaar i dh dg ν) (c : ℝ≥0) :
    IsQHaar i dh (c • dg) (c • ν) := by
  constructor
  intro f hf
  rw [lintegral_smul_measure, lintegral_smul_measure, h.lintegral hf]

lemma IsQHaar.smul_both (h : IsQHaar i dh dg ν) (c : ℝ≥0) :
    IsQHaar i (c • dh) (c • dg) ν := by
  constructor
  intro f hf
  simp_rw [lintegral_smul_measure]
  rw [h.lintegral hf]
  exact (lintegral_const_mul' c _ ENNReal.coe_ne_top).symm

lemma IsQHaar.smul_sub (h : IsQHaar i dh dg ν) {c : ℝ≥0} (hc : c ≠ 0) :
    IsQHaar i (c • dh) dg (c⁻¹ • ν) := by
  simpa [smul_smul, hc] using (h.smul_both c).smul c⁻¹

variable [MeasurableMul₂ G] [SFinite dh]

lemma IsQHaar.preserving (h : IsQHaar i dh dg ν) (hi : Measurable i) :
    MeasurePreserving (fun p ↦ i p.2 * p.1) (ν.prod dh) dg := by
  have m : Measurable fun p : G × H ↦ i p.2 * p.1 :=
    (hi.comp measurable_snd).mul measurable_fst
  refine ⟨m, ?_⟩
  refine Measure.ext_of_lintegral dg ?_
  intro f hf
  rw [lintegral_map hf m, lintegral_prod, h.lintegral hf]
  exact (hf.comp m).aemeasurable

lemma IsQHaar.integral [SFinite ν] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : IsQHaar i dh dg ν) (hi : Measurable i) {f : G → E} (hf : Integrable f dg) :
    ∫ g, f g ∂dg = ∫ g, ∫ x, f (i x * g) ∂dh ∂ν := by
  have e := IntegralEquiv.measurePreserving (h.preserving hi) hf.1
  exact e.integral_eq.trans (integral_prod _ (e.integrable_iff.mp hf))

end

variable [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]

lemma qEquivariant_iff [MulAction ℝ≥0 E] [Unimodular H] {f : G → E} :
    QEquivariant i f ↔ ∀ h g, f (i h * g) = f g := by
  simp [QEquivariant]

lemma QEquivariant.mul_right [SMul ℝ≥0 E] {f : G → E}
    (hf : QEquivariant i f) (y : G) :
    QEquivariant i (fun x ↦ f (x * y)) := by
  intro h x
  simp only [mul_assoc]
  exact hf _ _

lemma QEquivariant.comp [SMul ℝ≥0 E] {F : Type*} [SMul ℝ≥0 F] {f : G → E}
    (hf : QEquivariant i f) {p : E → F} (hp : ∀ (c : ℝ≥0) x, p (c • x) = c • p x) :
    QEquivariant i (fun x ↦ p (f x)) := fun h x ↦ by simp only [hf h x, hp]

lemma QEquivariant.enorm [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : G → E} (hf : QEquivariant i f) : QEquivariant i (fun x ↦ ‖f x‖ₑ) :=
  hf.comp (fun _ _ ↦ by rw [NNReal.smul_def, enorm_smul, ENNReal.smul_def]; simp)

variable [SecondCountableTopology H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
    {dh : Measure H} [IsHaarMeasure dh]

lemma qEquivariant_lintegral (f : G → ℝ≥0∞) :
    QEquivariant i (fun g ↦ ∫⁻ x, f (i x * g) ∂dh) := by
  intro h g
  simpa only [map_mul, mul_assoc] using lintegral_mul_right (dg := dh) (fun x ↦ f (i x * g)) h

lemma qEquivariant_integral [NormedAddCommGroup E] [NormedSpace ℝ E] (f : G → E) :
    QEquivariant i (fun g ↦ ∫ x, f (i x * g) ∂dh) := by
  intro h g
  simpa only [map_mul, mul_assoc] using integral_mul_right (dg := dh) (fun x ↦ f (i x * g)) h

variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {dg ν ν' : Measure G}

/-- Every equivariant nonnegative integrand is exactly a fiber-integral. -/
lemma exists_eq_fiber (hi : IsClosedEmbedding i)
    (dh : Measure H) [IsHaarMeasure dh] {f : G → ℝ≥0∞}
    (hf : Measurable f) (he : QEquivariant i f) :
    ∃ b : G → ℝ≥0∞, Measurable b ∧ ∀ g, f g = ∫⁻ x, b (i x * g) ∂dh := by
  obtain ⟨c, hc, -, -, hc₁⟩ := exists_cutoff hi dh
  refine ⟨fun g ↦ c g * f g, hc.mul hf, fun g ↦ ?_⟩
  have m : Measurable fun x ↦ c (i x * g) := hc.comp (hi.continuous.measurable.mul_const g)
  have e : (∫⁻ x, modularCharacter x • c (i x * g) ∂dh) = 1 := by
    rw [← lintegral_inv m]
    simpa only [map_inv] using hc₁ g
  symm
  calc
    _ = ∫⁻ x, (modularCharacter x • c (i x * g)) * f g ∂dh := by
      apply lintegral_congr
      intro x
      dsimp
      rw [he, smul_mul_assoc, mul_smul_comm]
    _ = f g := by
      rw [lintegral_mul_const, e, one_mul]
      exact continuous_modularCharacter.measurable.smul m

theorem IsQHaar.lintegral_eq (h : IsQHaar i dh dg ν) (h' : IsQHaar i dh dg ν')
    (hi : IsClosedEmbedding i) {f : G → ℝ≥0∞}
    (hf : Measurable f) (he : QEquivariant i f) :
    ∫⁻ g, f g ∂ν = ∫⁻ g, f g ∂ν' := by
  obtain ⟨b, hb, hfb⟩ := exists_eq_fiber hi dh hf he
  simp_rw [hfb]
  rw [← h.lintegral hb, ← h'.lintegral hb]

/-- Uniqueness on equivariant integrands. Use `.integral_eq` or `.integrable_iff`. -/
theorem IsQHaar.unique [TopologicalSpace E] [SMul ℝ≥0 E]
    (h : IsQHaar i dh dg ν) (h' : IsQHaar i dh dg ν')
    (hi : IsClosedEmbedding i) {f : G → E}
    (hf : StronglyMeasurable f) (he : QEquivariant i f) : IntegralEquiv ν f ν' f :=
  ⟨hf.aestronglyMeasurable, hf.aestronglyMeasurable, fun _ hc hs ↦
    h.lintegral_eq h' hi (hc.comp_stronglyMeasurable hf).measurable (he.comp hs)⟩

/-- Substitution via another model of the quotient measure. -/
theorem IsQHaar.subst [TopologicalSpace E] [SMul ℝ≥0 E]
    (h : IsQHaar i dh dg ν) {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : X → G}
    (h' : IsQHaar i dh dg (μ.map p))
    (hi : IsClosedEmbedding i) (hp : Measurable p)
    {f : G → E} (hf : StronglyMeasurable f) (he : QEquivariant i f) :
    IntegralEquiv ν f μ (fun x ↦ f (p x)) :=
  (h.unique h' hi hf he).trans (IntegralEquiv.map hp hf)

section Compact

open scoped Pointwise

variable [IsFiniteMeasureOnCompacts dg]

omit [LocallyCompactSpace G] in
lemma IsQHaar.compact_majorant (h : IsQHaar i dh dg ν) (hi : Continuous i)
    {K : Set G} (hK : IsCompact K) :
    ∃ f : G → ℝ≥0∞, Measurable f ∧ QEquivariant i f ∧
      (∫⁻ g, f g ∂ν) < ⊤ ∧ ∀ g ∈ K, 1 ≤ f g := by
  obtain ⟨C, hC, hn⟩ := exists_compact_mem_nhds (1 : H)
  let L := (i '' C) * K
  have hL : IsCompact L := (hC.image hi).mul hK
  have hp := measure_pos_of_mem_nhds dh hn
  let b := L.indicator (fun _ ↦ (dh C)⁻¹)
  have hb : Measurable b := measurable_const.indicator hL.measurableSet
  refine ⟨_, ?_, qEquivariant_lintegral (dh := dh) b, ?_, ?_⟩
  · exact Measurable.lintegral_prod_right (hb.comp
      ((hi.measurable.comp measurable_snd).mul measurable_fst))
  · rw [← h.lintegral hb]
    simp only [b, lintegral_indicator hL.measurableSet, setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hp) hL.measure_lt_top
  · intro g hg
    calc
      1 = ∫⁻ x, C.indicator (fun _ ↦ (dh C)⁻¹) x ∂dh := by
        rw [lintegral_indicator hC.measurableSet, setLIntegral_const,
          ENNReal.inv_mul_cancel hp.ne' hC.measure_ne_top]
      _ ≤ _ := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ C
        · have : i x * g ∈ L := Set.mul_mem_mul (Set.mem_image_of_mem _ hx) hg
          simp [hx, b, this]
        · simp [hx]

lemma IsQHaar.locallyFinite (h : IsQHaar i dh dg ν) (hi : Continuous i) :
    IsLocallyFiniteMeasure ν := by
  suffices IsFiniteMeasureOnCompacts ν from inferInstance
  constructor
  intro K hK
  obtain ⟨f, hf, -, hb, hge⟩ := h.compact_majorant hi hK
  have hlt := (mul_meas_ge_le_lintegral (μ := ν) hf 1).trans_lt hb
  rw [one_mul] at hlt
  exact lt_of_le_of_lt (measure_mono (fun _ hg ↦ hge _ hg)) hlt

omit [LocallyCompactSpace G] in
lemma IsQHaar.saturate_lt_top [Unimodular H] (h : IsQHaar i dh dg ν) (hi : Continuous i)
    {K : Set G} (hK : IsCompact K) : ν (Set.range i * K) < ⊤ := by
  obtain ⟨f, hf, he, hb, hge⟩ := h.compact_majorant hi hK
  have hlt := (mul_meas_ge_le_lintegral (μ := ν) hf 1).trans_lt hb
  rw [one_mul] at hlt
  refine lt_of_le_of_lt (measure_mono ?_) hlt
  rintro _ ⟨_, ⟨x, rfl⟩, g, hg, rfl⟩
  change 1 ≤ f _
  rw [qEquivariant_iff.mp he]
  exact hge g hg

omit [LocallyCompactSpace G] in
lemma IsQHaar.integrable_of_compact
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : IsQHaar i dh dg ν) (hi : Continuous i)
    {f : G → E} (hf : AEStronglyMeasurable f ν) (he : QEquivariant i f)
    {K : Set G} (hK : IsCompact K) (hs : Function.support f ⊆ Set.range i * K)
    {M : ℝ} (hb : ∀ g ∈ K, ‖f g‖ ≤ M) : Integrable f ν := by
  obtain ⟨F, hF, heF, hlt, hge⟩ := h.compact_majorant hi hK
  let c := ENNReal.ofReal M
  refine ⟨hf, ?_⟩
  calc
    ∫⁻ g, ‖f g‖ₑ ∂ν ≤ ∫⁻ g, c * F g ∂ν := by
      apply lintegral_mono
      intro g
      by_cases hg : f g = 0
      · simp [hg]
      obtain ⟨_, ⟨x, rfl⟩, k, hk, rfl⟩ := hs hg
      have hfk : ‖f k‖ₑ ≤ c := by
        simpa using ENNReal.ofReal_le_ofReal (hb k hk)
      have hfx := he.enorm x k
      dsimp at hfx ⊢
      rw [hfx, heF, mul_smul_comm]
      exact mul_le_mul_right (hfk.trans (le_mul_of_one_le_right bot_le (hge k hk))) _
    _ < ⊤ := by rw [lintegral_const_mul _ hF]; exact ENNReal.mul_lt_top (by simp [c]) hlt

end Compact

omit [T2Space H] in
theorem qHaar_openPos (hi : IsClosedEmbedding i) (dh : Measure H) (dg : Measure G)
    [IsHaarMeasure dh] [IsHaarMeasure dg] : IsOpenPosMeasure (qHaar i dh dg) :=
  ⟨fun _ hU hn h ↦ (hU.measure_pos dg hn).ne' ((qHaar_spec hi dh dg).2.2.2 h)⟩

end OAI.NumberTheory.Langlands
