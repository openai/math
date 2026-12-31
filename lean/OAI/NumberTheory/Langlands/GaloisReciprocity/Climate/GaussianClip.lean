module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag
public import OAI.NumberTheory.Langlands.ScoreClip
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.Gaussian

/-!
# Clipping a Gaussian flag
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Climate

open _root_.MeasureTheory ProbabilityTheory

def clipConst : ℝ := √(∫ x : ℝ, x^4 ∂gaussianReal 0 1)

lemma clipConst_nonneg : 0 ≤ clipConst := Real.sqrt_nonneg _

private lemma pointwise {r : ℝ} (hr : 0 < r) (x : ℝ) :
    (max (min x r) (-r) - x)^2 * r^2 ≤ x^4 := by
  rw [← mul_pow,show x^4 = (x^2)^2 by ring,sq_le_sq,abs_of_nonneg (sq_nonneg x),abs_le]
  rcases le_total x r with h|h
  · rw [min_eq_left h]
    rcases le_total (-r) x with g|g
    · rw [max_eq_left g]; constructor <;> nlinarith
    · rw [max_eq_right g]; constructor <;> nlinarith
  · rw [min_eq_right h,max_eq_left (by linarith)]
    constructor <;> nlinarith

theorem gaussian_clip {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {x : Score2 L} {v : NNReal} (h : x.law = gaussianReal 0 v) {r : ℝ} (hr : 0 < r) :
    dist x (x.clip (-r) r) ≤ clipConst * v / r := by
  have e : (gaussianReal 0 1).map (fun t => √(v:ℝ) * t) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    exact congrArg (gaussianReal _) (NNReal.eq (Real.sq_sqrt v.coe_nonneg))
  rw [dist_comm,Score2.dist_eq,Score2.toScore_clip,Score.d2_clip_eq,h,← e,
    integral_map (by fun_prop) (by fun_prop)]
  rw [le_div_iff₀ hr,← Real.sqrt_sq hr.le,← Real.sqrt_mul' _ (sq_nonneg r)]
  rw [Real.sqrt_sq hr.le]
  conv_rhs =>
    rw [clipConst,← Real.sqrt_sq v.coe_nonneg,← Real.sqrt_mul' _ (sq_nonneg _)]
  rw [← integral_mul_const, ← integral_mul_const]
  have hi : Integrable (fun t : ℝ => t^4) (gaussianReal 0 1) := by
    simpa [Real.norm_eq_abs,(by decide : Even (4:ℕ)).pow_abs] using
      (memLp_id_gaussianReal' _ (by norm_num)).integrable_norm_pow' (p := 4)
  refine Real.sqrt_le_sqrt (integral_mono_of_nonneg (.of_forall (fun _ => by positivity))
    (hi.mul_const _) (.of_forall fun t => ?_))
  refine (pointwise hr _).trans_eq ?_
  rw [mul_pow,show (4:ℕ) = 2*2 by rfl,pow_mul,Real.sq_sqrt v.coe_nonneg,mul_comm]

variable {S : Static} {C : Climate S} {A : Alphabet}

lemma Valid.clip_embed (h : C.Valid) (x : EN.State C.G A)
    {r : ℝ} (hr : 0 < r) :
    dist (C.embed x) ((C.embed x).clip (-r) r) ≤ clipConst * dist (C.embed x) 0 ^ 2 / r := by
  have law := h.law_embed x
  rw [← h.pairing_embed,pairing_self] at law
  simpa only [Real.coe_toNNReal _ (sq_nonneg _)] using gaussian_clip law hr

end OAI.NumberTheory.Langlands.GaloisReciprocity.Climate
