module

public import OAI.NumberTheory.Langlands.MeanBasic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import OAI.NumberTheory.Langlands.Mean.Separation

/-!
# Extend integral to a mean
-/

public section

namespace OAI.NumberTheory.Langlands.Mean

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]

private lemma exists_integral : ∃ m : Mean α, ∀ f : α → ℝ, Measurable f → HasBound f →
    m f = ∫ x, f x ∂μ := by
  let P (f : α → ℝ) := Integrable f μ ∧ (∫ x, f x ∂μ) ≤ 0
  have add : ∀ ⦃f g⦄, P f → P g → P (fun x => f x + g x) :=
    fun _ _ hf hg => ⟨hf.1.add hg.1,
      (integral_add hf.1 hg.1).trans_le (add_nonpos hf.2 hg.2)⟩
  have low : ∀ f, P f → ∀ c, (∀ x, c ≤ f x) → c ≤ 0 := by
    intro f hf c h
    simpa using (integral_mono (integrable_const c) hf.1 h).trans hf.2
  obtain ⟨m, hm⟩ := exists_nonpos P (by simp [P]) add low
  have up (f : α → ℝ) (mf : Measurable f) (bf : HasBound f) :
      m f ≤ ∫ x, f x ∂μ := by
    obtain ⟨C,hC⟩ := bf.norm_le
    have hi : Integrable f μ := (integrable_const C).mono' mf.aestronglyMeasurable
      (Filter.Eventually.of_forall hC)
    have hp : P (fun x => f x - ∫ y, f y ∂μ) :=
      ⟨hi.sub (integrable_const _), by rw [integral_sub hi (integrable_const _)]; simp⟩
    simpa only [Mean.sub, Mean.const, sub_nonpos] using hm _ hp (bf.sub (.const _))
  refine ⟨m, fun f mf bf => le_antisymm (up f mf bf) ?_⟩
  simpa only [Mean.neg, integral_neg, neg_le_neg_iff] using up (fun x => -f x) mf.neg bf.neg

noncomputable def byIntegral : Mean α := (exists_integral μ).choose

theorem byIntegral_apply {f : α → ℝ} (mf : Measurable f) (bf : HasBound f) :
    byIntegral μ f = ∫ x, f x ∂μ :=
  (exists_integral μ).choose_spec f mf bf

end OAI.NumberTheory.Langlands.Mean
