module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Fee
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Ladder.Live
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Zap
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Ladder.Sound.FeeRepeat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic

/-!
# Efficiency

Sharpen depth bounds on live cuts: the upper depth of a step repeated n
times bounds the n-fold fee, so the additive error disappears; similarly
for the lower depth. Apply to any subsequent arrow killing the step on a
window: length increase in its image is bounded by fee increase, thus by
time times upper frequency times rank increase.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

private lemma sharpen {z : ℝ} (c : ℝ) (h : ∀ n : ℕ, n * z ≤ c) : z ≤ 0 := by
  by_contra! hz
  obtain ⟨n,hn⟩ := exists_nat_gt (c / z)
  exact ((div_lt_iff₀ hz).mp hn).not_ge (h n)

namespace Ladder

variable {R : Arith} {L : ℝ} {P : PrimePlaces R} {s : Set Nat.Primes} {B : Box L}
  {D : Ladder P s B}
variable {p : Nat.Primes} {u v w a b : ℝ}
variable {U V : ∀ w, (D.F w).Cut}

namespace Sound

variable (h : D.Sound)
include h

variable (hp : p ∈ s) (le : u ≤ w)
include hp le

lemma upper (x : D.Live U) (y : D.Live V) :
    D.fee p u w (V w) - D.fee p u w (U w) ≤
      (w-u) * B.band.upper * gap (V w) (U w) := by
  rw [← sub_nonpos]
  refine sharpen (B.age * logPrime p * B.band.upper * gap (V w) (U w)) fun n => ?_
  have lw := sub_le_self w (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr le))
  have z := h.rough_upper hp lw (U w) (V w)
  rw [h.fee_scale hp le x.fixed (x.vis w), h.fee_scale hp le y.fixed (y.vis w),
    Box.upperDepth, sub_sub_cancel] at z
  linarith only [z]

lemma lower (x : D.Live U) (y : D.Live V) (xy : U w ≤ V w) :
    (w-u) * B.band.lower * gap (V w) (U w) ≤ D.fee p u w (V w) - D.fee p u w (U w) := by
  rw [← sub_nonpos]
  refine sharpen (B.age * logPrime p * B.band.lower * gap (V w) (U w)) fun n => ?_
  have lw := sub_le_self w (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr le))
  have z := h.rough_lower hp lw (x.vis w) (y.vis w) xy
  rw [h.fee_scale hp le x.fixed (x.vis w), h.fee_scale hp le y.fixed (y.vis w),
    Box.lowerDepth, sub_sub_cancel] at z
  have z := le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left ..) B.band.lower_pos.le)
    (gap_nonneg ..)) z
  linarith only [z]

lemma bounds (y : D.Live V) :
    (w-u) * B.band.lower * rk (V w) ≤ D.fee p u w (V w) ∧
    D.fee p u w (V w) ≤ (w-u) * B.band.upper * rk (V w) := by
  simpa [gap, Sb.rk_bot, h.fee_bot hp] using
    And.intro (h.lower hp le (.bot _) y bot_le) (h.upper hp le (.bot _) y)

variable (ab : a ≤ b)
variable {Z : R.C} [IsTorsion Z] {g : Mor (P.reduce p a b (D.F w).obj) Z}
variable (zap : (P.reduce p a b).map (D.step p u w) ≫ₐ g = 0)
include ab zap

local notation "sh" => P.sp p a b (D.F w)

lemma efficiency (x : D.Live U) (y : D.Live V) :
    gap (g.push (sh (V w))) (g.push (sh (U w))) ≤
      (w-u) * B.band.upper * gap (V w) (U w) := by
  have := h.places.spec hp
  have z := (h.through hp le ab zap ((h.inf y x).vis w) (y.vis w) inf_le_left).trans
    (h.upper hp le (h.inf y x) y)
  rw [show gap (V w) (V w ⊓ U w) = gap (V w) (U w) by
    rw [gap, gap, inf_eq_right.mpr inf_le_left]] at z
  exact le_trans (gap_anti_right (g.push_mono ((P.spec p).sp_mono _ _ _ inf_le_right)) _) z

lemma rk_image (x : D.Live U) :
    rk (g.push (sh (U w))) ≤ (w-u) * B.band.upper * rk (U w) := by
  have := h.places.spec hp
  simpa [PrimePlaces.sp, gap, Sb.rk_bot] using h.efficiency hp le ab zap (.bot _) x

lemma corank (x : D.Live U) (ep : g.Epic) :
    gap ⊤ (g.push (sh (U w))) ≤ (w-u) * B.band.upper * gap ⊤ (U w) := by
  have := h.places.spec hp
  simpa [PrimePlaces.sp, ep.range] using h.efficiency hp le ab zap x h.top

end Sound

end Ladder

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
