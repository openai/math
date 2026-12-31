module

public import OAI.Probability.Langlands.ProbabilityDefs
public import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# Call payoffs of convolutions

Useful for bounds on the profit of tensor products.
-/

public section

namespace OAI.Probability.Langlands

open MeasureTheory

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

section

variable (hμ : Integrable id μ) (hν : Integrable id ν)
include hμ hν

theorem integrable_id_conv : Integrable id (μ ∗ ν) :=
  (integrable_map_measure measurable_id.aestronglyMeasurable measurable_add.aemeasurable).mpr
    ((hμ.comp_fst ν).add (hν.comp_snd μ))

private theorem integrable_pair_call (t : ℝ) :
    Integrable (fun z : ℝ × ℝ => max (z.1 - (t-z.2)) 0) (μ.prod ν) :=
  ((hμ.comp_fst ν).sub ((integrable_const t).sub (hν.comp_snd μ))).sup (integrable_const 0)

theorem integrable_callPayoff_sub (t : ℝ) :
    Integrable (fun y => callPayoff μ (t-y)) ν :=
  (integrable_pair_call hμ hν t).integral_prod_right

theorem callPayoff_conv (t : ℝ) :
    callPayoff (μ ∗ ν) t = ∫ y, callPayoff μ (t-y) ∂ν := by
  unfold callPayoff Measure.conv
  rw [integral_map (f := fun x => max (x - t) 0) measurable_add.aemeasurable
    (((measurable_id'.sub measurable_const).max measurable_const).aestronglyMeasurable)]
  have e (x y : ℝ) : x+y-t = x-(t-y) := by ring
  simp_rw [e]
  exact integral_prod_symm _ (integrable_pair_call hμ hν t)

end

variable {μ' ν' : Measure ℝ} [IsFiniteMeasure μ'] [IsFiniteMeasure ν'] {a b : ℝ}

theorem callPayoff_conv_sub_le_left
    (hμ : Integrable id μ) (hμ' : Integrable id μ') (hν : Integrable id ν)
    (h : ∀ t, callPayoff μ t - callPayoff μ' t ≤ a) (t : ℝ) :
    callPayoff (μ ∗ ν) t - callPayoff (μ' ∗ ν) t ≤ ν.real Set.univ * a := by
  rw [callPayoff_conv hμ hν, callPayoff_conv hμ' hν,
    ← integral_sub (integrable_callPayoff_sub hμ hν t) (integrable_callPayoff_sub hμ' hν t),
    ← smul_eq_mul, ← integral_const]
  exact integral_mono ((integrable_callPayoff_sub hμ hν t).sub
    (integrable_callPayoff_sub hμ' hν t)) (integrable_const _) (fun _ => h _)

theorem callPayoff_conv_sub_le
    (hμ : Integrable id μ) (hμ' : Integrable id μ')
    (hν : Integrable id ν) (hν' : Integrable id ν')
    (h : ∀ t, callPayoff μ t - callPayoff μ' t ≤ a)
    (g : ∀ t, callPayoff ν t - callPayoff ν' t ≤ b) (t : ℝ) :
    callPayoff (μ ∗ ν) t - callPayoff (μ' ∗ ν') t ≤
      ν.real Set.univ * a + μ'.real Set.univ * b := by
  have r := callPayoff_conv_sub_le_left hν hν' hμ' g t
  rw [Measure.conv_comm ν μ', Measure.conv_comm ν' μ'] at r
  linarith only [callPayoff_conv_sub_le_left hμ hμ' hν h t, r]

theorem abs_callPayoff_conv_sub_le_left
    (hμ : Integrable id μ) (hμ' : Integrable id μ') (hν : Integrable id ν)
    (h : ∀ t, |callPayoff μ t - callPayoff μ' t| ≤ a) (t : ℝ) :
    |callPayoff (μ ∗ ν) t - callPayoff (μ' ∗ ν) t| ≤ ν.real Set.univ * a :=
  abs_sub_le_iff.mpr
    ⟨callPayoff_conv_sub_le_left hμ hμ' hν (fun _ => (abs_sub_le_iff.mp (h _)).1) t,
     callPayoff_conv_sub_le_left hμ' hμ hν (fun _ => (abs_sub_le_iff.mp (h _)).2) t⟩

theorem abs_callPayoff_conv_sub_le
    (hμ : Integrable id μ) (hμ' : Integrable id μ')
    (hν : Integrable id ν) (hν' : Integrable id ν')
    (h : ∀ t, |callPayoff μ t - callPayoff μ' t| ≤ a)
    (g : ∀ t, |callPayoff ν t - callPayoff ν' t| ≤ b) (t : ℝ) :
    |callPayoff (μ ∗ ν) t - callPayoff (μ' ∗ ν') t| ≤
      ν.real Set.univ * a + μ'.real Set.univ * b := by
  refine (abs_sub_le _ (callPayoff (μ' ∗ ν) t) _).trans
    (add_le_add (abs_callPayoff_conv_sub_le_left hμ hμ' hν h t) ?_)
  rw [Measure.conv_comm μ' ν, Measure.conv_comm μ' ν']
  exact abs_callPayoff_conv_sub_le_left hν hν' hμ' g t

theorem integral_id_conv (hμ : Integrable id μ) (hν : Integrable id ν) :
    (∫ z, z ∂(μ ∗ ν)) =
      ν.real Set.univ * (∫ x, x ∂μ) + μ.real Set.univ * ∫ y, y ∂ν := by
  rw [Measure.conv, integral_map measurable_add.aemeasurable measurable_id'.aestronglyMeasurable]
  exact (integral_add (hμ.comp_fst ν) (hν.comp_snd μ)).trans
    (congrArg₂ _ (integral_fun_fst _) (integral_fun_snd _))

end OAI.Probability.Langlands
