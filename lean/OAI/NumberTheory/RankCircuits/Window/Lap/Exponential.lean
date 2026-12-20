module

public import OAI.NumberTheory.RankCircuits.Window.Integral
public import OAI.NumberTheory.RankCircuits.Window.Kernel
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology


namespace Lap

open Set

def expo (t : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun x =>
    ENNReal.ofReal (t⁻¹ * exp (-t⁻¹*x))

lemma ae_expo (t : ℝ) : ∀ᵐ x ∂expo t, 0 < x :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

variable {s t : ℝ}

lemma int_expo (ht : 0 < t) (f : ℝ → ℝ) :
    ∫ x, f x ∂expo t = t⁻¹ * lap f t⁻¹ := by
  rw [expo, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ t⁻¹ * exp _), smul_eq_mul,
    mul_assoc, integral_const_mul]
  rfl

lemma mgf (ht : 0 < t) {a : ℝ} (ha : a < t⁻¹) :
    ∫ x, exp (a*x) ∂expo t = 1 / (1-a*t) := by
  rw [int_expo ht, lap]
  simp_rw [← exp_add, ← add_mul]
  rw [integral_exp_mul_Ioi (by linarith), mul_zero, exp_zero]
  rw [show -t⁻¹ + a = -(t⁻¹ * (1-a*t)) by field_simp; ring, neg_div_neg_eq]
  rw [div_mul_eq_div_div, ← mul_div_assoc, ← mul_div_assoc,
    mul_one, div_self (by positivity)]

lemma prob (ht : 0 < t) : IsProbabilityMeasure (expo t) := by
  have h : (expo t Set.univ).toReal = 1 := by
    simpa [measureReal_def] using mgf ht (show 0 < t⁻¹ by positivity)
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h⟩

lemma int_memory (ht : 0 < t) (f g : ℝ → ℝ) {y : ℝ} (hy : 0 ≤ y)
    (h₁ : ∀ x, y < x → g x = f (x-y))
    (h₂ : ∀ x, x < y → g x = 0) :
    ∫ x, g x ∂expo t = exp (-t⁻¹*y) * ∫ x, f x ∂expo t := by
  rw [int_expo ht, int_expo ht, mul_left_comm _ t⁻¹]
  congr 1
  calc
    lap g t⁻¹ =
        ∫ x in Ioi (0:ℝ), (Ioi y).indicator (fun x => exp (-t⁻¹*x) * f (x-y)) x := by
      apply integral_congr_ae
      have hn : ∀ᵐ x ∂(volume.restrict (Ioi (0:ℝ))), x ≠ y := by rw [ae_iff]; simp
      filter_upwards [hn] with x hx
      rcases hx.lt_or_gt with hx|hx
      · rw [h₂ x hx, mul_zero, indicator_of_notMem (show x ∉ Ioi y from not_lt.mpr hx.le)]
      · rw [h₁ x hx, indicator_of_mem (mem_Ioi.mpr hx)]
    _ = _ := by
      rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_self_of_subset_left (Ioi_subset_Ioi hy),
        ← (measurePreserving_add_left volume y).setIntegral_preimage_emb
          (MeasurableEquiv.addLeft y).measurableEmbedding,
        show (fun x => y+x) ⁻¹' Ioi y = Ioi 0 by ext; simp]
      simp [mul_add, exp_add, mul_assoc, integral_const_mul, lap]

private lemma memory₂ (hs : 0 < s) (ht : 0 < t) (f : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (h₁ : ∀ y x, y < x → g y x = f (x-y))
    (h₂ : ∀ y x, x < y → g y x = 0) :
    ∫ y, ∫ x, g y x ∂expo s ∂expo t = s/(s+t) * ∫ x, f x ∂expo s := by
  have he : ∫ y, exp (-s⁻¹*y) ∂expo t = s/(s+t) := by
    rw [mgf ht (by exact (neg_neg_of_pos (by positivity)).trans (by positivity)), neg_mul,
      sub_neg_eq_add]
    field_simp
  rw [← he, ← integral_mul_const]
  exact integral_congr_ae ((ae_expo t).mono
    (fun y hy => int_memory hs _ _ hy.le (h₁ y) (h₂ y)))

lemma int_distance (hs : 0 < s) (ht : 0 < t) (f : ℝ → ℝ)
    (hi : Integrable (fun z => f |z.1-z.2|) ((expo s).prod (expo t))) :
    ∫ z, f |z.1-z.2| ∂(expo s).prod (expo t) =
      s/(s+t) * (∫ x, f x ∂expo s) + t/(t+s) * ∫ y, f y ∂expo t := by
  have := prob hs
  have := prob ht
  let A := {z : ℝ × ℝ | z.2 < z.1}
  have hm : MeasurableSet A := measurableSet_lt measurable_snd measurable_fst
  rw [← integral_add_compl hm hi, ← integral_indicator hm, ← integral_indicator hm.compl,
    integral_prod_symm _ (hi.indicator hm), integral_prod _ (hi.indicator hm.compl)]
  refine congrArg₂ (· + ·) (memory₂ hs ht f _ ?_ ?_) (memory₂ ht hs f _ ?_ ?_)
  · intro y x h
    simp [A, h, abs_of_pos (sub_pos.mpr h)]
  · intro y x h
    simp [A, not_lt.mpr h.le]
  · intro x y h
    simp [A, h.le, abs_sub_comm x y, abs_of_pos (sub_pos.mpr h)]
  · intro x y h
    simp [A, h]

end Lap

end OAI.NumberTheory.RankCircuits.Window
