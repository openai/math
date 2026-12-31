module

public import OAI.NumberTheory.Langlands.TimeGroup.Lambda

/-! # Unweighting a contact measure -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.TimeGroup

open _root_.MeasureTheory

variable {G : Type*} [MeasurableSpace G]

/-- Unweight contact intensity. -/
def unlambda (μ : Measure (TimeGroup G)) : Measure (TimeGroup G) :=
  μ.withDensity fun z => ENNReal.ofReal (Real.exp (-z.1.toAdd / 2))

private theorem mul_one (t : ℝ) :
    ENNReal.ofReal (Real.exp (t / 2)) * ENNReal.ofReal (Real.exp (-t / 2)) = 1 := by
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
  simp [neg_div]

@[simp] theorem lambda_unlambda (μ : Measure (TimeGroup G)) : lambda (unlambda μ) = μ := by
  have ht : Measurable (fun z : TimeGroup G => z.1.toAdd) := measurable_fst
  rw [lambda, unlambda, ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  refine Eq.trans ?_ withDensity_one
  congr 1; funext z; rw [Pi.mul_apply, mul_comm, mul_one]; rfl

@[simp] theorem unlambda_lambda (μ : Measure (TimeGroup G)) : unlambda (lambda μ) = μ := by
  have ht : Measurable (fun z : TimeGroup G => z.1.toAdd) := measurable_fst
  rw [unlambda, lambda, ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  refine Eq.trans ?_ withDensity_one
  congr 1; ext z; simp [mul_one]

end OAI.NumberTheory.Langlands.TimeGroup
