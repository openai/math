module

public import OAI.NumberTheory.Langlands.OC.Scale
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Rescaling a coordinate scale

For Paper 1 Lemma `amb:scaling`, after degrees are multiplied by c
we use normalization asymptotic to K/c.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC


namespace Scale

variable (s : Scale) (c : {x : ℝ // 0 < x})

private def slow (i : s.ι) : ℕ :=
  Nat.findGreatest (fun n ↦ n.factorial ^ 2 ≤ s.D i) (s.D i)

private theorem slow_sq (i : s.ι) : (s.slow i).factorial ^ 2 ≤ s.D i :=
  Nat.findGreatest_spec (P := fun n ↦ n.factorial ^ 2 ≤ s.D i)
    (Nat.zero_le _) (by simpa using (Nat.succ_le_of_lt (s.D_pos i)))

private theorem slow_grows : Tendsto s.slow s.U atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [tendsto_atTop.1 s.grows m, tendsto_atTop.1 s.grows (m.factorial ^ 2)]
    with i h h'
  exact Nat.le_findGreatest h h'

private def rescaleCount (i : s.ι) : ℕ :=
  ⌈(√c.val)⁻¹ * s.D i / (s.slow i).factorial⌉₊

private theorem count_pos (i : s.ι) : 0 < s.rescaleCount c i :=
  Nat.ceil_pos.mpr (div_pos (mul_pos (inv_pos.mpr <| Real.sqrt_pos.mpr c.property)
    (Nat.cast_pos.mpr <| s.D_pos i)) (Nat.cast_pos.mpr <| Nat.factorial_pos _))

def rescaleD (i : s.ι) := (s.slow i).factorial * s.rescaleCount c i

theorem rescaleD_pos (i : s.ι) : 0 < s.rescaleD c i :=
  Nat.mul_pos (Nat.factorial_pos _) (s.count_pos c i)

theorem rescaleD_grows : Tendsto (s.rescaleD c) s.U atTop := by
  refine tendsto_atTop_mono (fun i ↦ ?_) s.slow_grows
  exact (Nat.self_le_factorial _).trans (Nat.le_mul_of_pos_right _ (s.count_pos c i))

theorem rescaleD_dvd (m : ℕ) (hm : 0 < m) : ∀ᶠ i in s.U, m ∣ s.rescaleD c i := by
  filter_upwards [tendsto_atTop.1 s.slow_grows m] with i h
  exact dvd_mul_of_dvd_left (Nat.dvd_factorial hm h) _

@[expose] def rescale : Scale where
  ι := s.ι
  U := s.U
  D := s.rescaleD c
  D_pos := s.rescaleD_pos c
  grows := s.rescaleD_grows c
  dvd := s.rescaleD_dvd c

private theorem interval (i : s.ι) :
    (√c.val)⁻¹ ≤ (s.rescaleD c i : ℝ) / s.D i ∧
    (s.rescaleD c i : ℝ) / s.D i ≤ (√c.val)⁻¹ + 1 / (s.slow i).factorial := by
  have hc := Real.sqrt_pos.mpr c.property
  have hd : 0 < (s.D i : ℝ) := Nat.cast_pos.mpr (s.D_pos i)
  have hf : 0 < ((s.slow i).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [rescaleD,Nat.cast_mul,rescaleCount,le_div_iff₀ hd, div_le_iff₀ hd]
  constructor
  · rw [mul_comm ((s.slow i).factorial : ℝ)]
    exact (div_le_iff₀ hf).mp (Nat.le_ceil _)
  · refine (mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by positivity)).le hf.le).trans ?_
    rw [mul_add,mul_one,mul_div_cancel₀ _ hf.ne',add_mul]
    refine add_le_add le_rfl ?_
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hf,←sq]
    exact_mod_cast s.slow_sq i

theorem rescale_ratio :
    Tendsto (fun i : s.ι ↦ ((s.rescale c).K i : ℝ) / s.K i) s.U (𝓝 c.val⁻¹) := by
  have h : Tendsto (fun i ↦ 1 / ((s.slow i).factorial : ℝ)) s.U (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp
      (tendsto_atTop_mono (fun i ↦ Nat.self_le_factorial _) s.slow_grows)
  have k := h.const_add (√c.val)⁻¹
  rw [add_zero] at k
  have hd := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds k
    (fun i ↦ (s.interval c i).1) (fun i ↦ (s.interval c i).2)
  simpa only [K, rescale, Nat.cast_pow,div_pow,inv_pow,Real.sq_sqrt c.property.le] using hd.pow 2

end Scale
end OAI.NumberTheory.Langlands.OC
