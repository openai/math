module

public import OAI.NumberTheory.Langlands.Tensor.Law
public import Mathlib.Analysis.Normed.Module.Basic

/-! # Translation-invariant homogeneous gap -/

public section
namespace OAI.NumberTheory.Langlands.Tensor.Price

variable {X K : Type} [Field K]

structure FlatGap [AddCommGroup X] [Module ℝ X] (p : Price X K) (τ : Tariff K) : Prop where
  add : ∀ z x y, p.gap τ (z + x) (z + y) = p.gap τ x y
  smul : ∀ (a : ℝ) x y, p.gap τ (a • x) (a • y) = |a| * p.gap τ x y

theorem flatGap_dist [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {p : Price X K} {τ} (h : ∀ x y, p.gap τ x y = dist x y) :
    p.FlatGap τ where
  add z x y := by rw [h, h, dist_add_left]
  smul a x y := by rw [h, h, dist_smul₀, Real.norm_eq_abs]

end OAI.NumberTheory.Langlands.Tensor.Price
