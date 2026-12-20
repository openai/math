module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology


variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

lemma int_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : α → β} (h : MeasurePreserving φ μ ν)
    (g : β → E) (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (φ x) ∂μ = ∫ y, g y ∂ν := by
  rw [← h.map_eq] at *
  exact (integral_map h.measurable.aemeasurable hg).symm

variable {f g : α → ℝ} {c : ℝ}

lemma intable_of_bound (g : α → ℝ) (hg : Integrable g μ)
    (hf : AEStronglyMeasurable f μ) (h : ∀ x, |f x| ≤ g x) : Integrable f μ := by
  exact hg.mono' hf (Eventually.of_forall h)

lemma intable_c [IsFiniteMeasure μ]
    (hf : AEStronglyMeasurable f μ) (c : ℝ) (h : ∀ x, |f x| ≤ c) : Integrable f μ :=
  intable_of_bound _ (integrable_const c) hf h

lemma abs_int_bound (g : α → ℝ) (hg : Integrable g μ)
    (h : ∀ x, |f x| ≤ g x) (h' : ∫ x, g x ∂μ ≤ c) :
    |∫ x, f x ∂μ| ≤ c := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le hg (Eventually.of_forall h)).trans h'

variable [IsProbabilityMeasure μ]

lemma abs_int_le (h : ∀ x, |f x| ≤ c) :
    |∫ x, f x ∂μ| ≤ c :=
  abs_int_bound (fun _ => c) (integrable_const c) h (by simp)

lemma abs_int_sub_le (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ x, |f x - g x| ≤ c) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ c := by
  rw [← integral_sub hf hg]
  exact abs_int_le h

lemma abs_int_sub_const_bound {a : ℝ} (g : α → ℝ) (hg : Integrable g μ)
    (hf : AEStronglyMeasurable f μ) (h : ∀ x, |f x - a| ≤ g x)
    (h' : ∫ x, g x ∂μ ≤ c) : |(∫ x, f x ∂μ) - a| ≤ c := by
  have hi := intable_of_bound g hg (hf.sub (aestronglyMeasurable_const (b := a))) h
  have hi' : Integrable f μ := by simpa using hi.add (integrable_const a)
  have hb := abs_int_bound (f := fun x => f x - a) g hg h h'
  simpa only [integral_sub hi' (integrable_const a), integral_const,
    probReal_univ, one_smul] using hb

lemma abs_int_sub_const {a : ℝ}
    (hf : AEStronglyMeasurable f μ) (h : ∀ x, |f x - a| ≤ c) :
    |(∫ x, f x ∂μ) - a| ≤ c :=
  abs_int_sub_const_bound (fun _ => c) (integrable_const c) hf h (by simp)

end OAI.NumberTheory.RankCircuits.Window
