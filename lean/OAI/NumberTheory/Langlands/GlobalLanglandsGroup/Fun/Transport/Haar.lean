module

public import OAI.NumberTheory.Langlands.HaarTransform

/-! Quotient integration up to constants. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Transport

open _root_.MeasureTheory Measure Topology
open scoped NNReal

variable
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  {G' : Type} [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [BorelSpace G']
    [IsTopologicalGroup G']
  {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
  {H' : Type} [Group H'] [TopologicalSpace H'] [MeasurableSpace H'] [BorelSpace H']
    [IsTopologicalGroup H'] [LocallyCompactSpace H'] [SecondCountableTopology H']
  {μ : Measure G} {μ' : Measure G'} {ν : Measure H} {ν' : Measure H'}
  [μ.IsHaarMeasure] [μ'.IsHaarMeasure] [ν.IsHaarMeasure] [ν'.IsHaarMeasure]
  {i : H →* G} {i' : H' →* G'} {σ : Measure G} {σ' : Measure G'}

private theorem scale (g : G' ≃ₜ* G) (μ : Measure G) (μ' : Measure G')
    [μ.IsHaarMeasure] [μ'.IsHaarMeasure] :
    ∃ a : ℝ≥0, a ≠ 0 ∧ MeasurePreserving g μ' (a • μ) := by
  have : (μ'.map g).IsHaarMeasure :=
    isHaarMeasure_map μ' (g : G' →* G) g.continuous g.surjective
      g.toHomeomorph.isClosedEmbedding.tendsto_cocompact
  exact ⟨_, (haarScalarFactor_pos_of_isHaarMeasure ..).ne', g.continuous.measurable,
    isMulLeftInvariant_eq_smul_of_innerRegular ..⟩

theorem transport [Unimodular H] (h : IsQHaar i ν μ σ) (h' : IsQHaar i' ν' μ' σ')
    (hi : IsClosedEmbedding i) (g : G' ≃ₜ* G) (r : H' ≃ₜ* H)
    (comm : ∀ x, g (i' x) = i (r x)) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : G → ℂ, Continuous f → (∀ y x, f (i y * x) = f x) →
      (∫ x, f (g x) ∂σ') = (c : ℂ) * ∫ x, f x ∂σ := by
  obtain ⟨a,ha,hg⟩ := scale g μ μ'
  obtain ⟨b,hb,hr⟩ := scale r ν ν'
  let c : ℝ := ↑(a / b)
  refine ⟨c, NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (div_ne_zero ha hb)), fun f cf inv ↦ ?_⟩
  rw [(h.transport h' hi hg hr hb (fun x y ↦ by rw [map_mul,comm]) cf.stronglyMeasurable
    (qEquivariant_iff.mpr inv)).integral_eq]
  change (∫ x, c • f x ∂σ) = _
  rw [integral_smul, Complex.real_smul]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Transport
