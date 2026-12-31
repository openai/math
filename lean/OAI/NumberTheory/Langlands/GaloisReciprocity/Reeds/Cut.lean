module

public import OAI.NumberTheory.Langlands.Param.FiniteDefs
import OAI.NumberTheory.Langlands.Param.Parts
import OAI.NumberTheory.Langlands.Clebsch
import OAI.NumberTheory.Langlands.Nose

/-! # Cut by a probe string: kernel as shifted pieces -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds

open WeilDegree

variable {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]

open Param Finset

variable (P : Param (W × SU2)) (A : Param W) (j : ℕ)

lemma dim_kernel :
    (P * A.sp j).kerPart.dim =
      A.dim * ∑ h ∈ range P.dim, (P.multSp h).dim * min (h+1) (j+1) := by
  nth_rw 1 [← P.sum_sp_multSp]
  rw [sum_mul, kerPart_sum, dim_sum, mul_sum]
  apply sum_congr rfl
  intro h _
  simp [sp_mul_sp, kerPart_sp]
  rw [← min_add_add_right]
  ring

omit [WeilDegree W] in
private lemma dim_expand :
    (∑ h ∈ range P.dim, (P.multSp h).dim * (h+1)) = P.dim := by
  simpa using congrArg dim P.sum_sp_multSp

lemma dim_kernel_le : (P * A.sp j).kerPart.dim ≤ A.dim * P.dim := by
  rw [← dim_expand P, dim_kernel]
  exact Nat.mul_le_mul_left _ (sum_le_sum fun h _ => Nat.mul_le_mul_left _ (min_le_left ..))

def Stretched : Prop := ∀ h, P.multSp h ≠ 0 → h ≤ j

lemma kernel_stretch (hj : Stretched P j) :
    (P * A.sp j).kerPart = P.weilPart * (A.sp j).kerPart := by
  rw [← P.sum_sp_multSp, sum_mul, weilPart_sum, kerPart_sum, sum_mul]
  apply sum_congr rfl
  intro h _
  by_cases hz : P.multSp h = 0
  · simp [hz]
  specialize hj h hz
  rw [sp_mul_sp, min_eq_left hj, kerPart_sum, weilPart_sp', kerPart_sp, sum_mul]
  apply sum_congr rfl
  intro t ht
  replace ht := mem_range.mp ht
  rw [kerPart_sp, twist_mul_twist, Nat.cast_sub (by omega)]
  push_cast
  congr 1
  ring

lemma stretch_iff (ha : 0 < A.dim) :
    (P * A.sp j).kerPart.dim = A.dim * P.dim ↔ Stretched P j := by
  constructor
  · intro hd h hn
    by_contra! hj
    apply hd.not_lt
    rw [← dim_expand P, dim_kernel]
    apply Nat.mul_lt_mul_of_pos_left _ ha
    apply sum_lt_sum
    · exact fun i _ => Nat.mul_le_mul_left _ (min_le_left ..)
    · have : h < P.dim := lt_of_not_ge fun he => hn (P.multSp_eq_zero h he)
      exact ⟨h, mem_range.mpr this, Nat.mul_lt_mul_of_pos_left (by omega)
        ((dim_pos_iff _).mpr hn)⟩
  · intro hj
    rw [kernel_stretch _ _ _ hj, dim_mul, dim_weilPart, kerPart_sp, dim_twist, mul_comm]

open HasTime SU2

def recovery (q j : ℕ) (m : ℤ) : ℝ :=
  (∑ i ∈ range (j+1), (q : ℝ) ^ (m * i))⁻¹

lemma recovery_zero (q j) : recovery q j 0 = 1 / (j+1 : ℝ) := by
  simp [recovery]

private lemma recovery_as_ratio (g : W) :
    recovery (q W) j (-deg g) = ratio (time g) j := by
  rw [recovery, ratio, ← inv_div]
  congr 1
  rw [row, tip, sum_div]
  apply sum_congr rfl
  intro i _
  rw [← Real.exp_sub, time_eq]
  have : 0 < (q W : ℝ) := by exact_mod_cast q_pos W
  rw [← Real.exp_log (zpow_pos this _), Real.log_zpow]
  congr 1
  push_cast
  ring

lemma trace_kernel (hj : Stretched P j) (g : W) :
    (P * A.sp j).kerPart.char g =
      recovery (q W) j (-deg g) * (P * A.sp j).weilPart.char g := by
  rw [kernel_stretch _ _ _ hj, recovery_as_ratio, ratio, weilPart_mul, char_mul,
    Pi.mul_apply, kerPart_sp_char, char_mul, Pi.mul_apply, weilPart_sp_char, Complex.ofReal_div]
  have : (row (time g) j : ℂ) ≠ 0 := by exact_mod_cast (row_pos (time g) j).ne'
  field_simp

end OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds
