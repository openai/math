module

public import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.IntegerBand
public import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Column

/-!
# End stops for the day
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter Register
open scoped Alphabet

namespace ScalarTest

variable {ι : Type} {M : DigitScale ι}
  (W : ScalarTest M) (s : Bool) {L : ι → ℕ}

open Growth.LimitState

private theorem color_place {n a b : ℕ} (e : n = a+b) (x : ComplexDigits a Unit) :
    ‖DigitPhase.color s (ComplexDigits.place 0 n x ())‖ ≤ 2 / 2^b := by
  rw [← ComplexDigits.chart_symm_low_place e]
  change ‖DigitPhase.color s ((Line.chart _ _ e).symm (x (), 0))‖ ≤ _
  rw [DigitPhase.color_chart_symm, DigitPhase.color_zero, add_zero, norm_div, norm_pow,
    Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right (DigitPhase.color_le ..) (by positivity)

variable [StateSpace.Facts] [DigitScale.Facts] [DigitPhase.DecodingBounds]

theorem fenced [MatrixAction.LocalBound] : FullRegister.Tight (W.fullTest s) := by
  let d := fun i => ⌈10 * M.k i⌉₊
  have hd : M.Slack d := M.slack_ceil (by norm_num)
  have hb := broad_N M
  refine ⟨d, hd, le_trans (step_anti _ _ _ (.of_forall fun _ => Nat.le_add_right ..))
    (W.day_above s hb), ?_⟩
  change W.day s M.N ≤ step _ (M.N + M.N) _ _
  rw [W.day_le s (band_step _ _ _ (M.N - d))
      (step_anti _ _ _ (.of_forall fun _ => Nat.sub_le ..)),
    lowBits_step le_self_add]
  refine le_step.mpr ⟨?_, (W.bandTest_band s hb).upper⟩
  have hc := StateFamily.caps_anchor M.toScaledFamily (fun i => ComplexDigits ((M.N - d) i) Unit) le_rfl zero_le_one
  apply (W.map_bandTest s hb hc (StateFamily.represents_anchor ..)
    (M.quasi_place _ 0 _ Unit)).mpr
  apply W.wave_tiny hc
  filter_upwards [hd.fringe.le_N] with i hi x
  have e : M.N i = (M.N - d) i + d i := (Nat.sub_add_cancel hi).symm
  exact (color_place s e x).trans (dyadic_tiny (M.two_le _) (Nat.le_ceil _))

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel
