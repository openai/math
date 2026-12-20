module

public import OAI.NumberTheory.ShaFiniteness.Activation.Criterion
public import OAI.NumberTheory.ShaFiniteness.Flags.ChamberLevel
public import OAI.NumberTheory.ShaFiniteness.Flags.GaussianClip
import OAI.Algebra.Order.MultiplicationBounds

/-!
Oppositely marked pair
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Chi
open OAI.NumberTheory.HeckeWeil.AR Activation MeasureTheory ProbabilityTheory Set

variable {X Y : Type 1} [Flags X] [Flags Y]

def Normal (u : Param) (x : X) : Prop :=
  ∃ v : NNReal, 1 ≤ (v : ℝ) ∧ (v : ℝ) ≤ u.L ^ (0.001:ℝ) ∧
    displ 0 x = ENNReal.ofReal (rate X) • gaussianReal 0 v

variable {u : Param} {x y : X}

lemma Normal.through (hx : Normal u x) {c : ℝ} {r : Obj X → Obj Y} (hr : Grade c r) :
    Normal u (push r x : Y) := by
  obtain ⟨v,h,k,law⟩ := hx
  exact ⟨v, h, k, by rw [hr.marginal_push, law, hr.rate_eq, ENNReal.ofReal_mul hr.nonneg,
    mul_smul]⟩

lemma Normal.nobump (hx : Normal u x) (t : ℝ) : displ 0 x {t} = 0 := by
  obtain ⟨v,h,k,law⟩ := hx
  have hv : v ≠ 0 := by exact_mod_cast ne_of_gt (zero_lt_one.trans_le h)
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  simp [law]

lemma Normal.tail [FlagTheory.{1}] (hx : Normal u x) :
    dist x (clip x (-scope u) (scope u)) ^ 2 ≤ rate X / u.L ^ (0.5:ℝ) := by
  obtain ⟨v,h,k,law⟩ := hx
  refine (gaussian_clip_weighted law rate_nonneg (scope_pos u)).trans ?_
  money only [h,k,show 0 ≤ rate X from rate_nonneg]


lemma Normal.bounds (hx : Normal u x) {a b : ℝ} (h : a ≤ b) :
    len (cut x a) - len (cut x b) ≤ rate X * (b-a) := by
  obtain ⟨v,hv,-,law⟩ := hx
  have hv' : v ≠ 0 := by exact_mod_cast ne_of_gt (zero_lt_one.trans_le hv)
  rw [← tail_displ, ← tail_displ, ← measureReal_sdiff (Ici_subset_Ici.mpr h) measurableSet_Ici,
    Ici_sdiff_Ici, law, measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal rate_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ rate_nonneg
  rw [gaussianReal_apply_eq_integral _ hv']
  rw [ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  calc
    _ ≤ ∫ _t in Ico a b, (1 : ℝ) := integral_mono (integrable_gaussianPDFReal _ _).integrableOn
      (integrable_const _) fun t => by
        rw [gaussianPDFReal]
        apply OAI.OrderedMultiplication.mul_le_one_of_nonneg_right _ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
        apply inv_le_one_of_one_le₀
        rw [Real.one_le_sqrt]
        nlinarith [Real.two_le_pi]
    _ = b - a := by rw [setIntegral_const, Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr h),
      smul_eq_mul, mul_one]

structure Opp (u : Param) (x y : X) : Prop where
  forward : Normal u x
  back : Normal u y
  eq : cadd x y = 0
  small : size x ^ 2 ≤ rate X * u.L ^ (0.001:ℝ)


lemma Opp.transport (hx : Opp u x y) {c : ℝ} {r : Obj X → Obj Y} (hr : Embed c r) :
    Opp u (push r x : Y) (push r y) where
  forward := hx.forward.through hr.toGrade
  back := hx.back.through hr.toGrade
  eq := by rw [← hr.push_cadd, hx.eq, hr.toPush.push_zero]
  small := by
    rw [hr.toGrade.size_push_sq, hr.toGrade.rate_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hx.small hr.nonneg

lemma Opp.compl (hx : Opp u x y) (t) : IsCompl (cut x t) (cut y (-t)) :=
  isCompl_cut hx.eq (hx.forward.nobump t)

lemma Opp.center (hx : Opp u x y) {c : ℝ} {r : Obj X → Obj Y} (hr : Grade c r) :
    len (clip (push r x : Y) (-scope u) (scope u)) +
    len (clip (push r y : Y) (-scope u) (scope u)) = 0 := by
  rw [← hr.toPush.push_clip, ← hr.toPush.push_clip, hr.len_push, hr.len_push, ← mul_add,
    ← len_cadd, clip_opposite hx.eq (scope_pos _).le, len_zero, mul_zero]

end Chi
end OAI.NumberTheory.ShaFiniteness
