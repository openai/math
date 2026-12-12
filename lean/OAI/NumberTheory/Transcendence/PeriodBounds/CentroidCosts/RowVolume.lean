module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.SingularLogarithms
public import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Spectrum.Norm

/-!
# Row-volume vocabulary

At one cloud site: raw log volume as in LogSVD
(Gram / maximum minor, respectively) with eventual scaling.
Probability wrap for uniform finite samples.

Statement substrate. Uses earlier depth and LogSVD definitions;
note those paths already have proofs of key facts like arch
softplus switch bound. `sample`, `integral_sample` adapted from
internal defs of `Arcs.EmpiricalProof`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open MeasureTheory OAI.NumberTheory.Transcendence.Schanuel Spectrum

variable {X : Type} [Fintype X]

variable {Y : Type} [Fintype Y] in
def ValuationType.rowLog (f : ValuationType) [DecidableEq X] (M : Matrix X Y ℂ) : ℝ :=
  match f with
  | .arch => depth M
  | @ValuationType.frost _ _ => depthₚ M

namespace CentroidCosts

open scoped ENNReal BigOperators
variable {ι Y : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Y]

def sample (z : ι → Y) : ProbabilityMeasure Y :=
  ⟨(Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (z i), ⟨by
    rw [Measure.smul_apply, Measure.finsetSum_apply]
    simp [ENNReal.inv_mul_cancel, Fintype.card_ne_zero]⟩⟩

variable [MeasurableSingletonClass Y] (z : ι → Y) (f : Y → ℝ)

lemma integral_sample :
    ∫ y, f y ∂(sample z : Measure Y) = 𝔼 i, f (z i) := by
  change ∫ y, f y ∂((Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (z i)) = _
  rw [integral_smul_measure, integral_finsetSum_measure (by exact fun _ _ => integrable_dirac (by simp))]
  simp [Finset.expect_eq_sum_div_card, div_eq_inv_mul]

lemma integrable_sample : Integrable f (sample z : Measure Y) := by
  exact (integrable_finsetSum_measure.mpr fun _ _ => integrable_dirac (by simp)).smul_measure
    (by simp [Fintype.card_ne_zero])

end CentroidCosts
end OAI.NumberTheory.Transcendence.PeriodBounds
