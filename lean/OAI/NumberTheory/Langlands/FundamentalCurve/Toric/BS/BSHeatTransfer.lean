module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSCallCompare
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Uniform stability of roof heat
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}

namespace BS
open _root_.MeasureTheory Real Set

private lemma area_low (s : ℝ) : Area ((Iic s).indicator exp) (exp s) :=
  ⟨(integrableOn_exp_Iic s).integrable_indicator measurableSet_Iic, by
    rw [integral_indicator measurableSet_Iic, integral_exp_Iic]⟩

private lemma area_high (s : ℝ) :
    Area ((Ioi s).indicator fun x => exp (-x)) (exp (-s)) :=
  ⟨(integrableOn_exp_neg_Ioi s).integrable_indicator measurableSet_Ioi, by
    rw [integral_indicator measurableSet_Ioi, integral_exp_neg_Ioi]⟩

variable {ι : Type*} [Fintype ι] [Nonempty ι] {F G : BS A} {X Y : ι → BS A}

lemma call_roof_lip (t : ℝ) :
    F.call (roof X) t ≤ G.call (roof Y) t +
      (F.d G + ∑ i, (X i).d (Y i)) := by
  have a := F.call_triangle G (roof X) 0 t
  have b := G.call_triangle (roof Y) (roof X) t 0
  rw [zero_add] at a
  rw [add_zero] at b
  have c : (roof Y).call (roof X) 0 ≤ ∑ i, (X i).d (Y i) := by
    refine (call_roof ..).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [d_comm]; exact call_zero_le ..
  linarith [F.call_zero_le G]

lemma heat_roof_lip (s : ℝ) :
    F.heat (roof X) 1 ≤ G.heat (roof Y) 1 +
      ((F.d G + ∑ i, (X i).d (Y i)) * exp s + (∑ i, F.heat (X i) 2) * exp (-s)) := by
  refine (heat_area ..).le ((heat_area ..).add (((area_low s).mul _).add
    ((area_high s).mul _))) fun t => ?_
  rcases le_or_gt t s with h|h
  · rw [indicator_of_mem (mem_Iic.mpr h),
      indicator_of_notMem (show t ∉ Ioi s from not_lt.mpr h), mul_zero, add_zero]
    exact (mul_le_mul_of_nonneg_left (call_roof_lip (G:=G) (Y:=Y) t) (exp_pos _).le).trans_eq (by ring)
  · rw [indicator_of_notMem (show t ∉ Iic s from not_le.mpr h),
      indicator_of_mem (mem_Ioi.mpr h), mul_zero, zero_add, Finset.sum_mul]
    refine le_add_of_nonneg_of_le (mul_nonneg (exp_pos _).le (call_nonneg ..)) ?_
    have a := call_roof (fun _ => F) X t
    rw [roof_const] at a
    refine (mul_le_mul_of_nonneg_left a (exp_pos _).le).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (exp_call_le ..).trans_eq (mul_comm ..)

variable (R ι)

lemma heat_roof_stability (M : ℝ) :
    ∃ δ > (0:ℝ), ∀ {A : Reg R} {F G : BS A} {X Y : ι → BS A},
      F.d G ≤ δ → (∀ i, (X i).d (Y i) ≤ δ) → (∀ i, F.heat (X i) 2 ≤ M) →
        F.heat (roof X) 1 ≤ G.heat (roof Y) 1 + 1 := by
  let n : ℝ := Fintype.card ι
  let s := 2*n*M
  let δ := (1/2) / ((1+n)*exp s)
  have nn : 0 < n := by unfold n; positivity
  refine ⟨δ, by unfold δ; positivity, ?_⟩
  intro A F G X Y d e h
  refine (heat_roof_lip (G:=G) (Y:=Y) s).trans (add_le_add le_rfl ?_)
  calc
    _ ≤ (δ + n*δ) * exp s + (n*M) * exp (-s) := by
      gcongr
      · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => e i)
      · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
    _ ≤ 1 := by
      rw [show (δ + n*δ) * exp s = 1/2 by unfold δ; field_simp]
      rw [exp_neg, ← div_eq_mul_inv, ← le_sub_iff_add_le', div_le_iff₀ (exp_pos _)]
      have p := add_one_le_exp s
      unfold s at *
      linarith

end BS
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
