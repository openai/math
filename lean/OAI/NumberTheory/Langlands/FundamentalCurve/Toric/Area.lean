module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Tracking integrals in comparisons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open MeasureTheory
open scoped BigOperators

structure Area (f : ℝ → ℝ) (v : ℝ) (μ : Measure ℝ := volume) : Prop where
  ok : Integrable f μ
  eqn : ∫ x, f x ∂μ = v

namespace Area

variable {μ : Measure ℝ} {f g : ℝ → ℝ} {v w : ℝ}

lemma le (a : Area f v μ) (b : Area g w μ) (h : ∀ t, f t ≤ g t) : v ≤ w := by
  rw [← a.eqn, ← b.eqn]
  exact integral_mono a.ok b.ok h

lemma mul (a : Area f v μ) (c : ℝ) : Area (fun t => c * f t) (c*v) μ :=
  ⟨a.ok.const_mul _, by rw [integral_const_mul, a.eqn]⟩

lemma add (a : Area f v μ) (b : Area g w μ) :
    Area (fun t => f t + g t) (v+w) μ :=
  ⟨a.ok.add b.ok, by rw [integral_add a.ok b.ok, a.eqn, b.eqn]⟩

variable {ι : Type*} [Fintype ι] {F : ι → ℝ → ℝ} {V : ι → ℝ}
lemma sum (a : ∀ i, Area (F i) (V i) μ) :
    Area (fun t => ∑ i, F i t) (∑ i, V i) μ :=
  ⟨integrable_finsetSum _ fun i _ => (a i).ok, by
    rw [integral_finsetSum _ fun i _ => (a i).ok]
    exact Finset.sum_congr rfl fun i _ => (a i).eqn⟩

lemma avg (a : ∀ i, Area (F i) (V i) μ) :
    Area (fun t => 𝔼 i, F i t) (𝔼 i, V i) μ := by
  simp_rw [Finset.expect_eq_sum_div_card, div_eq_inv_mul]
  exact (sum a).mul _
end Area
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
