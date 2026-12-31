module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSDelta
import OAI.Probability.Langlands.CallExp
import OAI.NumberTheory.Langlands.Score.NormalizedD1
import OAI.NumberTheory.Langlands.Score.NormalizedLaw
import OAI.NumberTheory.Langlands.RankHom.NormalizedMap
import OAI.NumberTheory.Langlands.ScoreTensorGrid
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exponential moments
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}

namespace BS

open Probability.Langlands
open Real _root_.MeasureTheory

variable (F G : BS A)

lemma exp_call {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (Integrable fun t => exp t * F.call G (a*t+b)) ∧
      (∫ t, exp t * F.call G (a*t+b)) = a * exp (-b/a) * F.heat G a⁻¹ := by
  simp_rw [call_eq, heat_delta]
  exact call_exp_integral ha b (integrable_exp_delta ..)

lemma exp_call_one :
    (Integrable fun t => exp t * F.call G t) ∧
      (∫ t, exp t * F.call G t) = F.heat G 1 := by
  simpa using exp_call F G zero_lt_one 0

lemma heat_mv (e : Link A B) (r : ℝ) :
    (F.mv e).heat (G.mv e) r = F.heat G r := by
  unfold heat
  rw [mv_s, mv_s, IsoA.score, IsoA.score,
    RankHom.npairLaw_mapScore _ (show (0:ℝ) < 1 by norm_num)]

lemma heat_zero : F.heat G 0 = 1 := by simp [heat_delta]

lemma heat_scale {s : ℝ} (hs : 0 ≤ s) (r : ℝ) :
    (F.scale s).heat (G.scale s) r = F.heat G (r*s) := by
  have h := Score.npairLaw_of_pair ((F.s.realizes_fst G.s).scale hs)
    ((F.s.realizes_snd G.s).scale hs)
  unfold heat
  rw [scale_s, scale_s, ← h.map_eq, integral_map h.measurable.aemeasurable (by fun_prop)]
  simp only [← mul_sub, ← mul_assoc]

lemma zero_heat (r : ℝ) : (0 : BS A).heat 0 r = 1 := by
  simpa [heat_zero] using heat_scale (0 : BS A) 0 (le_refl 0) r

lemma heat_tensor [NeutralTensor R] (H K : BS B) (r : ℝ) :
    (F ⊗ₛ H).heat (G ⊗ₛ K) r = F.heat G r * H.heat K r := by
  unfold heat
  rw [Score.integral_npairLaw, Score.integral_npairLaw, Score.integral_npairLaw,
    div_mul_div_comm, (A ⊗ᵣ B).rk_top, A.rk_top, B.rk_top, Reg.rank_tensor]
  congr 1
  rw [tensor_s, tensor_s, Score.tensor, Score.tensor, IndepPair.pairLaw_tensor,
    integral_map (by fun_prop) (by fun_prop), ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with p
  rw [← exp_add]
  congr 1
  simp only [Prod.snd_add, Prod.fst_add]
  ring

lemma exp_call_le (t : ℝ) :
    exp t * F.call G t ≤ exp (-t) * F.heat G 2 := by
  rw [call_eq, callPayoff, heat_delta, ← integral_const_mul, ← integral_const_mul]
  apply integral_mono ((integrable_hinge (l1_delta ..) _).const_mul _)
    ((integrable_exp_delta ..).const_mul _)
  intro x
  dsimp
  have h : max (x-t) 0 ≤ exp (2*(x-t)) := by
    rcases le_total (x-t) 0 with h|h
    · rw [max_eq_right h]; positivity
    · rw [max_eq_left h]; linarith [add_one_le_exp (2*(x-t))]
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq ?_
  rw [← exp_add, ← exp_add]; congr 1; ring

end BS
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
