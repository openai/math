module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Fatou inequality for energy comparison
-/

open scoped ENNReal Topology
open Set Filter MeasureTheory TopologicalSpace

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

lemma lintegral_le_of_tendsto {f : X → ℝ≥0∞} {g : ℕ → X → ℝ≥0∞} {C : ℝ≥0∞}
    (h : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) (hg : ∀ n, Measurable (g n))
    (hC : ∀ n, ∫⁻ x, g n x ∂μ ≤ C) : ∫⁻ x, f x ∂μ ≤ C := by
  have h' := lintegral_liminf_le (μ := μ) (u := atTop) hg
  simp_rw [fun x => (h x).liminf_eq] at h'
  exact h'.trans (liminf_le_of_frequently_le (Eventually.of_forall hC).frequently)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
