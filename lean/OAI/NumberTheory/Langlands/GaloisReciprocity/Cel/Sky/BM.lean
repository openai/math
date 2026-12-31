module

public import OAI.NumberTheory.Langlands.Profile.Basic

/-! Bounded measurable tests. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
open TimeGroup

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

structure BM (f : X → ℝ) : Prop where
  meas : Measurable f
  bdd : ∃ C, ∀ x, ‖f x‖ ≤ C

namespace BM

variable {f g : X → ℝ}

lemma of_cont [TopologicalSpace X] [CompactSpace X] [BorelSpace X] (hf : Continuous f) :
    BM f := by
  obtain ⟨C, hC⟩ := (isCompact_range hf.norm).bddAbove
  exact ⟨hf.measurable, C, fun x => hC (Set.mem_range_self x)⟩

lemma profile {K : Type} [TopologicalSpace K] [MeasurableSpace K] (f : Profile K) :
    BM f :=
  ⟨f.measurable, f.bdd⟩

lemma integrable (hf : BM f) (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨C, hC⟩ := hf.bdd
  exact .of_bound hf.meas.aestronglyMeasurable C (Eventually.of_forall hC)

lemma comp (hf : BM f) {p : Y → X} (hp : Measurable p) : BM (fun x => f (p x)) := by
  obtain ⟨C, hC⟩ := hf.bdd
  exact ⟨hf.meas.comp hp, C, fun x => hC _⟩

lemma mul (hf : BM f) (hg : BM g) : BM (fun x => f x * g x) := by
  obtain ⟨C,hC⟩ := hf.bdd
  obtain ⟨D,hD⟩ := hg.bdd
  exact ⟨hf.meas.mul hg.meas, C * D, fun x => (norm_mul_le ..).trans
    (mul_le_mul (hC x) (hD x) (by positivity) ((norm_nonneg _).trans (hC x)))⟩

end BM

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
