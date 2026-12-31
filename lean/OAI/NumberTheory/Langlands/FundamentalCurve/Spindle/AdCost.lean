module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.AdHeat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Calorimeter

/-!
# The Euler inequality for heat
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]

namespace Sleeve
variable {X : C} {l : Sleeve S X} {H : S.Horizons}

lemma Lined.owe (h : l.Lined) {x} (p : Ad H l.s x) (y) :
    l.due x y ≤ (p.room h.sheet).residualEuler l.F (M.square y) := by
  unfold due Pin.Room.residualEuler
  refine sub_le_sub_left (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (cost_le (G := l.slope i) ?_ x y) (l.F.mass_nonneg i)) _
  exact ((bHerm (h.hi i)).sub (bHerm (h.lo i))).smul (star_trivial _)

lemma Thick.due_le (h : l.Thick) (pin : H.Pinned Booth.laws)
    (cmp : Pin.ComparisonTheorem) (x) :
    (l.heat H x).toReal ≤ M.a^2 * (l.tension (M.square x)).toReal - 2*M.a*l.due x x := by
  let p := advertise H l.s x
  rw [h.toLined.heat_room p]
  exact (h.compare pin cmp p).1.2.trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (h.toLined.owe p x)
      (mul_nonneg (by norm_num) M.a_pos.le)) _)

end Sleeve

def heater (H : S.Horizons) : Calorimeter S :=
  ⟨fun {X} l x => (l.heat H x).toReal / len C X⟩

namespace Sleeve.Valid
variable {X : C} {l : Sleeve S X} (h : l.Valid) {H : S.Horizons}
variable (pin : H.Pinned Booth.laws)
include h pin

lemma lower (x) : l.cool (M.square x) ≤ (heater H).heat l x :=
  div_le_div_of_nonneg_right (ENNReal.toReal_mono (h.thick.safe pin _)
    (h.thick.toLined.tension_le H x)) h.pos.le

lemma upper (cmp : Pin.ComparisonTheorem) (p u r x) :
    (heater H).heat l (wave p u r x) ≤
      r^4 * (M.a^2 * l.cool (slotSq M p x) - 2*M.a * l.error p x x) := by
  refine (div_le_div_of_nonneg_right
    (h.thick.due_le pin cmp (wave p u r x)) h.pos.le).trans_eq ?_
  have hz : M.PSD (slotSq M p x) := M.psd_square _
  rw [due_eq h.sheet h.pos (pure_wave _ p u r x x),echo_wave,wave_sq,cool,
    h.thick.toLined.tension_scale hz (sq_nonneg _),
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (sq_nonneg _)]
  have := h.pos.ne'
  field_simp

lemma span {Y} (hy : M.PSD Y) (a) : l.span Y a =
    l.cool Y + ∑ i, l.prob i * (M.eval (l.slope i) Y + a)^2 := by
  change (l.fare Y a).toReal / _ = _
  rw [h.thick.toLined.fare_real hy (h.thick.safe_V pin hy),add_div, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by unfold prob; ring

end Sleeve.Valid

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
