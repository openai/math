module
public import OAI.NumberTheory.ShaFiniteness.Initial.Square
public import OAI.NumberTheory.ShaFiniteness.Initial.GaugeBook

/-!
# The initial square meets the gauge budget
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096
open Play (lip)

namespace Cutting

variable (u : Cutting)

def overhead (κ : ℝ) := 1 + 6 * factor κ

def book : GaugeBook u.toPlay u.sq u.rc where
  slip s := (u.tile s).slip
  res _ := rfl

theorem thinBound : u.sq.ThinBound (overhead u.κ) := by
  intro s hs t h
  apply (u.upper t t.val.width).trans
  have nu : t.val.nu ≤ 1 := by
    rw [← t.val.rate_mul, h.rate]
    exact (mul_le_mul_of_nonneg_left h.width_le s.rate_pos.le).trans
      ((s.rate_mul).le.trans hs.nu)
  have a : t.val.a = s.t := by rw [h.1,hs.1]
  calc
    _ ≤ s.t * 1 + 6 * (factor u.κ * s.t) := by
      apply add_le_add (mul_le_mul (h.width_le.trans hs.width) nu t.val.nu_pos.le s.t_pos.le)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [ceiling,a,div_le_iff₀ s.t_pos,mul_assoc,← pow_two]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ t.val.t_pos.le h.2 2) u.factor_pos.le
    _ = _ := by unfold overhead; ring

def budget (κ : ℝ) := 2 * overhead κ + 32

theorem overhead_nonneg {κ : ℝ} (h : 10^12 ≤ κ) : 0 ≤ overhead κ := by
  unfold overhead factor; linarith

theorem one_le_budget {κ : ℝ} (h : 10^12 ≤ κ) : 1 ≤ budget κ := by
  unfold budget; linarith [overhead_nonneg h]

theorem opens [WearTheory] (r : Room u.d.S u.d.n) : Opening (budget u.κ) u.d u.sq.fee :=
  WearTheory.opening u.toPlay u.sq u.rc r rfl u.book (overhead_nonneg u.big) u.thinBound

end OAI.NumberTheory.ShaFiniteness.Init.Cutting
