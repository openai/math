module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Lab.Split
import all OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Lift
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Size
import OAI.MeasureTheory.Langlands.BorelSections

/-!
# Lift any given pair law for `Cellular` (e.g. §25.1 universality)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Analysis.Langlands MeasureTheory.Langlands

open _root_.MeasureTheory Filter

variable {L : Lab}


attribute [local instance] Lab.cell_compactSpace

/-- Use Borel cell tests to work with any `Reads` signal. -/
lemma Reads.factor {F : TimeGroup L.G → ℝ} (h : Reads L.label F) (hf : IsSignal F) :
    ∃ f : Multiplicative ℝ × L.Cell → ℝ, IsSignal f ∧
      ∀ x a, F (x,a) = f (x,L.label a) := by
  obtain ⟨s,hs,e⟩ := measurable_section L.continuous_label
  exact ⟨_, remask hf (hs.comp measurable_snd), fun x a => h _ _ _ (e a).symm⟩

/-- Any mixed pair integral agrees with integration of the
corresponding cell test against the pushed pair law. -/
lemma cell_integral (μ : Measure (L.G × L.G))
    {f : L.Cell × L.Cell → ℝ} (hf : Measurable f) :
    (∫ p, f (L.label p.1,L.label p.2) ∂μ) =
    (∫ c, f c ∂μ.map (fun p => (L.label p.1,L.label p.2))) := by
  rw [integral_map _ hf.aestronglyMeasurable]
  exact ((L.continuous_label.comp continuous_fst).prodMk
    (L.continuous_label.comp continuous_snd)).measurable.aemeasurable

theorem lift_pair (L : Lab.{0}) (ν : Measure (L.Cell × L.Cell)) [IsProbabilityMeasure ν]
    (h₁ : ν.map Prod.fst = (haarProb L.G).map L.label)
    (h₂ : ν.map Prod.snd = (haarProb L.G).map L.label) :
    ∃ μ : Measure (L.G × L.G),
      μ.map Prod.fst = haarProb L.G ∧ μ.map Prod.snd = haarProb L.G ∧
      μ.map (fun p => (L.label p.1,L.label p.2)) = ν := by
  have : PolishSpace L.G := by
    let := TopologicalSpace.metrizableSpaceMetric L.G
    infer_instance
  obtain ⟨f,hf,mf,ef⟩ := Sky.random_lift L.continuous_label.measurable measurable_fst h₁
  obtain ⟨g,hg,mg,eg⟩ := Sky.random_lift L.continuous_label.measurable measurable_snd h₂
  refine ⟨(ν.prod volume).map (fun t => (f t,g t)),
    (Measure.map_map measurable_fst (hf.prodMk hg)).trans mf,
    (Measure.map_map measurable_snd (hf.prodMk hg)).trans mg, ?_⟩
  rw [Measure.map_map _ (hf.prodMk hg)]
  · have e : (ν.prod (volume (α := unitInterval))).map Prod.fst = ν := by simp
    refine Eq.trans (Measure.map_congr ?_) e
    filter_upwards [ef,eg] with t e₁ e₂ using Prod.ext e₁ e₂
  · exact ((L.continuous_label.comp continuous_fst).prodMk
      (L.continuous_label.comp continuous_snd)).measurable

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
