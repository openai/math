module

public import OAI.Probability.Langlands.CallExist
public import OAI.Probability.Langlands.CallSquare

/-!
# Inverting an integrable call pair
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OAI.Probability.Langlands

theorem exists_callPayoff_pair {f g : ℝ → ℝ} {m d : ℝ}
    (hf : ConvexOn ℝ univ f) (hg : ConvexOn ℝ univ g)
    (fn : ∀ t, 0 ≤ f t) (gn : ∀ t, 0 ≤ g t)
    (fi : IntegrableOn f (Ioi 0)) (gi : IntegrableOn g (Ioi 0))
    (h : ∀ t, f t - g (-t) = d - m*t) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ.real univ = m ∧
      MemLp id 2 μ ∧ (∫ x, x ∂μ) = d ∧ callPayoff μ = f ∧
      callPayoff (μ.map Neg.neg) = g := by
  have ht := tendsto_of_convex_integrable hf fn fi
  have hb : Tendsto (fun t ↦ f t + m*t) atBot (𝓝 d) := by
    rw [← add_zero d]
    refine (((tendsto_of_convex_integrable hg gn gi).comp
      tendsto_neg_atBot_atTop).const_add d).congr ?_
    intro t
    dsimp
    linarith [h t]
  obtain ⟨μ, fin, mass, i, mean, c⟩ := exists_callPayoff hf ht hb
  have cn : callPayoff (μ.map Neg.neg) = g := by
    funext t
    have h₁ := callPayoff_sub_reflect i (-t)
    have h₂ := h (-t)
    rw [c, mass, mean, neg_neg] at h₁
    rw [neg_neg] at h₂
    linarith
  exact ⟨μ, fin, mass, memLp_two_of_callPayoff i (by rwa [c]) (by rwa [cn]), mean, c, cn⟩

end OAI.Probability.Langlands
