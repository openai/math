module

public import OAI.NumberTheory.Langlands.ArchIndRegular
public import OAI.NumberTheory.Langlands.ArchIndCell
import OAI.NumberTheory.Langlands.HaarIwasawa

/-!
# Quotient Haar normalization

Invariance of the defining compact model integral, and evaluation
on a conull cell.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.IndSpec.Regular

open MeasureTheory.Langlands

open _root_.MeasureTheory MeasureTheory.Measure
open scoped NNReal

variable {G P M : Type} [Group G] [Group P] [Group M]
  [TopologicalSpace G] [TopologicalSpace P] [TopologicalSpace M]
  [IsMatrixLie G] [IsMatrixLie P]
  {s : IndSpec G P M} (d : s.Regular)
  {f : G → ℂ}

include d

private lemma equivariant
    (hf : ∀ p x, f (s.emb p * x) = (s.half p : ℂ) ^ 2 * f x) :
    QEquivariant s.emb f := by
  intro p x
  rw [hf, ← Complex.ofReal_pow, d.normalized]
  rfl

section Measure

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace P] [BorelSpace P]

private lemma compact_model [CompactSpace s.K] :
    ∃ dg : Measure G, dg.IsHaarMeasure ∧
      IsQHaar s.emb haar dg ((haarProb s.K).map ((↑) : s.K → G)) := by
  have : SecondCountableTopology s.K := inferInstanceAs (SecondCountableTopology (s.K : Set G))
  obtain ⟨c, hc, h⟩ := exists_isQHaar_compact (j := s.K.subtype) haar haar (haarProb s.K)
    d.emb continuous_subtype_val d.factorization
  exact ⟨_, IsHaarMeasure.smul _ (ENNReal.coe_ne_zero.mpr hc.ne') ENNReal.coe_ne_top, h⟩

end Measure

lemma hasShift : s.HasShift := by
  let := borel G
  let := borel P
  have : BorelSpace G := ⟨rfl⟩
  have : BorelSpace P := ⟨rfl⟩
  have := d.unimodular
  have := d.compact
  obtain ⟨dg, dgH, h⟩ := d.compact_model
  intro f hf ht g
  have e := (h.right_unimodular d.emb hf.stronglyMeasurable
    (d.equivariant ht) g).integral_eq
  have hg : Continuous (fun x => f (x * g)) := hf.comp (continuous_id.mul continuous_const)
  rw [integral_map measurable_subtype_coe.aemeasurable hg.aestronglyMeasurable,
      integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable] at e
  rw [kMean_eq, kMean_eq]
  exact e

variable {U : Subgroup G} [IsMatrixLie U] [Unimodular U]

/-- If a unimodular subgroup parametrizes the quotient up to a null set,
a suitable choice of its Haar measure realizes the compact-model integral. -/
lemma exists_cell_measure
    (hinj : Function.Injective (s.mulMap U))
    (hc : ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure],
      ∀ᵐ g ∂μ, g ∈ s.cell U)
    [m : MeasurableSpace U] [BorelSpace U] :
    ∃ μ : Measure U, μ.IsHaarMeasure ∧ s.IsCellMeasure U μ := by
  let := borel G
  let := borel P
  have : BorelSpace G := ⟨rfl⟩
  have : BorelSpace P := ⟨rfl⟩
  have := d.unimodular
  have := d.compact
  obtain ⟨dg, dgH, h⟩ := d.compact_model
  obtain ⟨c, cpos, q⟩ := exists_isQHaar_cell (j := U.subtype) dg haar haar d.emb
    continuous_subtype_val ((hc dg).mono (by
      rintro _ ⟨⟨p,u⟩, rfl⟩
      exact ⟨p, u, rfl⟩)) hinj
  let μ : Measure U := c⁻¹ • haar
  have hm : Measurable ((↑) : U → G) := continuous_subtype_val.measurable
  have q' : IsQHaar s.emb haar dg (μ.map ((↑) : U → G)) := by
    simpa [μ, smul_smul, cpos.ne', Measure.map_smul _ hm.aemeasurable] using q.smul c⁻¹
  refine ⟨μ, IsHaarMeasure.smul _
    (ENNReal.coe_ne_zero.mpr (inv_ne_zero cpos.ne')) ENNReal.coe_ne_top, fun f hf ht => ?_⟩
  have e := h.subst q' d.emb hm hf.stronglyMeasurable (d.equivariant ht)
  rw [← e.integrable_iff, ← e.integral_eq, kMean_eq,
    integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable,
    integrable_map_measure hf.aestronglyMeasurable measurable_subtype_coe.aemeasurable]
  exact ⟨integrable_k (hf.comp continuous_subtype_val), rfl⟩

end OAI.NumberTheory.Langlands.IndSpec.Regular
