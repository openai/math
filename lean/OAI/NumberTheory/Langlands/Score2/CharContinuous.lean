module

public import OAI.NumberTheory.Langlands.ScoreSpace
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Continuity of characteristic functions
-/

public section
namespace OAI.NumberTheory.Langlands.Score2
open MeasureTheory

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

private theorem lip (x y : ℝ) :
    ‖Complex.exp (↑x * Complex.I) - Complex.exp (↑y * Complex.I)‖ ≤ 2 * |x-y| := by
  have e : ‖↑x * Complex.I - ↑y * Complex.I‖ = |x-y| := by
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
  rcases lt_or_ge |x-y| 1 with h|h
  · simpa only [e, Complex.norm_exp_ofReal_mul_I, mul_one, one_add_one_eq_two] using
      Complex.locally_lipschitz_exp zero_le_one le_rfl _ _ (e.trans_lt h)
  · refine (norm_sub_le ..).trans ?_
    simp only [Complex.norm_exp_ofReal_mul_I]; linarith

theorem dist_charFun (t : ℝ) (f g : Score2 L) :
    dist (charFun f.law t) (charFun g.law t) ≤
      2 * |t| * Real.sqrt (rk (⊤ : L)) * dist f g := by
  rw [mul_assoc (2*|t|)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Score.d1_le_sqrt_mul_d2 f.l2 g.l2) (by positivity))
  have hf := f.realizes_fst g
  have hg := f.realizes_snd g
  rw [dist_eq_norm, charFun_apply_real, charFun_apply_real, hf.law, hg.law,
    integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  simp only [← Complex.ofReal_mul]
  rw [← integral_sub, hf.d1 hg, ← integral_const_mul]
  · refine norm_integral_le_of_norm_le
      (((hf.l1_iff.mp f.l2.l1).sub (hg.l1_iff.mp g.l2.l1)).abs.const_mul _) ?_
    exact .of_forall fun x => by simpa [← mul_sub, abs_mul, mul_assoc] using lip (t*x.1) (t*x.2)
  all_goals
    exact (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)

theorem continuous_charFun_law (t : ℝ) :
    Continuous (fun f : Score2 L => charFun f.law t) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨_, by positivity⟩) (dist_charFun t)).continuous

end OAI.NumberTheory.Langlands.Score2
