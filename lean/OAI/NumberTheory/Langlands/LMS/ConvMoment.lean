module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Convolution moments for LMS arguments
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.ConvMoment
open MeasureTheory

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem memLp (hm : MemLp id 2 μ) (hn : MemLp id 2 ν) :
    MemLp id 2 (μ.conv ν) :=
  (memLp_map_measure_iff continuous_id.aestronglyMeasurable measurable_add.aemeasurable).mpr
    ((hm.comp_measurePreserving measurePreserving_fst).add
      (hn.comp_measurePreserving measurePreserving_snd))

theorem first (hm : Integrable id μ) (hn : Integrable id ν) :
    (∫ x, x ∂(μ.conv ν)) = (∫ x, x ∂μ) + ∫ x, x ∂ν := by
  rw [Measure.conv, integral_map measurable_add.aemeasurable (by fun_prop)]
  change (∫ z, id z.1 + id z.2 ∂μ.prod ν) = _
  rw [integral_add (hm.comp_fst _) (hn.comp_snd _), integral_fun_fst, integral_fun_snd]
  simp

theorem second (hm : MemLp id 2 μ) (hn : MemLp id 2 ν) :
    (∫ x, x ^ 2 ∂(μ.conv ν)) = (∫ x, x ^ 2 ∂μ) + (∫ x, x ^ 2 ∂ν) +
      2 * ((∫ x, x ∂μ) * ∫ x, x ∂ν) := by
  have i := hm.integrable_sq.comp_fst ν
  have j := hn.integrable_sq.comp_snd μ
  have k := (hm.integrable (by norm_num)).mul_prod (hn.integrable (by norm_num))
  rw [Measure.conv, integral_map measurable_add.aemeasurable (by fun_prop)]

  calc
    _ = (∫ z, id z.1 ^ 2 ∂μ.prod ν) + (∫ z, id z.2 ^ 2 ∂μ.prod ν) +
          ∫ z, 2 * (id z.1 * id z.2) ∂μ.prod ν := by
            rw [← integral_add' i j, ← integral_add (i.add j) (k.const_mul 2)]
            refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
            change (z.1 + z.2) ^ 2 = z.1 ^ 2 + z.2 ^ 2 + 2 * (z.1 * z.2)
            ring
    _ = _ := by
      rw [integral_const_mul, integral_prod_mul, integral_fun_fst (fun x => id x ^ 2),
        integral_fun_snd (fun x => id x ^ 2)]
      simp

end OAI.NumberTheory.Langlands.LMS.ConvMoment
