module

public import OAI.NumberTheory.ShaFiniteness.Flags.ScaledRead
public import OAI.NumberTheory.ShaFiniteness.Flags.GaussianClip
public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsApprox
public import OAI.NumberTheory.ShaFiniteness.Slots

/-!
# Marker charges
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Chi
open OAI.NumberTheory.HeckeWeil.AR

variable (u : Param) (q : ℚ)

@[money_unfold] def mult := scale q * u.P * u.L

@[money_unfold] def cash := mult u q * u.P

lemma mult_pos : 0 < mult u q := by money

lemma cash_pos : 0 < cash u q := by money

lemma has_grid : ∃ g : Levels,
    g.lo = -(2 * cash u q) ∧ g.hi = 0 ∧ g.mesh ≤ scale q / u.P ^ 2 :=
  Levels.exists_fine (by money) (by money)

def grid := (has_grid u q).choose

lemma lo : (grid u q).lo = -(2 * cash u q) := (has_grid u q).choose_spec.1

lemma hi : (grid u q).hi = 0 := (has_grid u q).choose_spec.2.1

lemma mesh : (grid u q).mesh ≤ scale q / u.P ^ 2 := (has_grid u q).choose_spec.2.2

def pull (t : ℝ) : ℝ := (t + cash u q) / mult u q

universe v
variable {X : Type v} [Flags X]

def charge (x : X) := (grid u q).round (shift (dil (mult u q) x) (-cash u q))

lemma supports_charge (x : X) : (grid u q).Supports (charge u q x) :=
  (grid u q).supports_round _

lemma cut_charge (x : X) (i : Fin (grid u q).n) :
    cut (charge u q x) (grid u q i.succ) = cut x (pull u q (grid u q i.succ)) := by
  rw [charge, Levels.cut_round, cut_shift, cut_dil (mult_pos ..), sub_neg_eq_add]
  rfl

lemma near [FlagTheory.{v}] {α : Type*} (m : Meter X) {r : TapeBits → α} (hr : Balanced r)
    (h : u.h ≤ Real.log (Nat.card α)) (k : Real.log (Nat.card α) ≤ u.L ^ (0.001:ℝ) * u.h)
    (one : rate X = 1) :
    dist (shift (charge u q (m.f u r)) (cash u q))
        (dil (mult u q) (m.f u r)) ≤ scale q / u.P := by
  rw [dist_shift_left]
  refine (dist_triangle _ _ _).trans
    ((add_le_add_left ((grid u q).dist_round_clip _) _).trans ?_)
  rw [lo, hi, one, Real.sqrt_one, one_mul,
    show -(2*cash u q) = mult u q * -u.P + (-cash u q) by unfold cash; ring,
    show 0 = mult u q * u.P + (-cash u q) by unfold cash; ring,
    ← shift_clip, ← dil_clip (mult_pos u q).le, dist_shift, dist_dil (mult_pos u q).le,
    dist_comm]
  have hg := gaussian_clip_weighted (m.law_f u hr) rate_nonneg u.P_pos
  rw [one, Real.coe_toNNReal _ (by money)] at hg
  money [mesh u q]

end Chi
end OAI.NumberTheory.ShaFiniteness
