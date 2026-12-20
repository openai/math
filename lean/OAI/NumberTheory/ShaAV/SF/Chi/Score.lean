module

public import OAI.NumberTheory.ShaFiniteness.Flags.ScaledRead
public import OAI.NumberTheory.ShaAV.SF.Base
public import OAI.NumberTheory.ShaFiniteness.Flags.GaussianClip
public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsApprox
public import OAI.NumberTheory.ShaFiniteness.Slots

/- Modified from ShaFiniteness.Chi.Score; see also credits in ShaFiniteness. -/

/-!
# Marker charges
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Chi
open OAI.NumberTheory.HeckeWeil.AR

variable (u : ParamV) (q : ℚ)

@[money_unfold] def multV := scale q * u.P * u.L

@[money_unfold] def cashV := multV u q * u.P

lemma mult_posV : 0 < multV u q := by money

lemma cash_posV : 0 < cashV u q := by money

lemma has_gridV : ∃ g : Levels,
    g.lo = -(2 * cashV u q) ∧ g.hi = 0 ∧ g.mesh ≤ scale q / u.P ^ 2 :=
  Levels.exists_fine (by money) (by money)

def gridV := (has_gridV u q).choose

lemma loV : (gridV u q).lo = -(2 * cashV u q) := (has_gridV u q).choose_spec.1

lemma hiV : (gridV u q).hi = 0 := (has_gridV u q).choose_spec.2.1

lemma meshV : (gridV u q).mesh ≤ scale q / u.P ^ 2 := (has_gridV u q).choose_spec.2.2

def pullV (t : ℝ) : ℝ := (t + cashV u q) / multV u q

universe v
variable {X : Type v} [Flags X]

def chargeV (x : X) := (gridV u q).round (shift (dil (multV u q) x) (-cashV u q))

lemma supports_chargeV (x : X) : (gridV u q).Supports (chargeV u q x) :=
  (gridV u q).supports_round _

lemma cut_chargeV (x : X) (i : Fin (gridV u q).n) :
    cut (chargeV u q x) (gridV u q i.succ) = cut x (pullV u q (gridV u q i.succ)) := by
  rw [chargeV, Levels.cut_round, cut_shift, cut_dil (mult_posV ..), sub_neg_eq_add]
  rfl

lemma nearV [FlagTheory.{v}] {α : Type*} (m : Meter X) {r : TapeBits → α} (hr : Balanced r)
    (h : u.h ≤ Real.log (Nat.card α)) (k : Real.log (Nat.card α) ≤ u.L ^ (0.001:ℝ) * u.h)
    (one : rate X = 1) :
    dist (shift (chargeV u q (m.f u.base r)) (cashV u q))
        (dil (multV u q) (m.f u.base r)) ≤ scale q / u.P := by
  rw [dist_shift_left]
  refine (dist_triangle _ _ _).trans
    ((add_le_add_left ((gridV u q).dist_round_clip _) _).trans ?_)
  rw [loV, hiV, one, Real.sqrt_one, one_mul,
    show -(2*cashV u q) = multV u q * -u.P + (-cashV u q) by unfold cashV; ring,
    show 0 = multV u q * u.P + (-cashV u q) by unfold cashV; ring,
    ← shift_clip, ← dil_clip (mult_posV u q).le, dist_shift, dist_dil (mult_posV u q).le,
    dist_comm]
  have hg := gaussian_clip_weighted (m.law_f u.base hr) rate_nonneg u.P_pos
  rw [one, Real.coe_toNNReal _ (by money)] at hg
  money [meshV u q]

end Chi
end OAI.NumberTheory.ShaFiniteness
