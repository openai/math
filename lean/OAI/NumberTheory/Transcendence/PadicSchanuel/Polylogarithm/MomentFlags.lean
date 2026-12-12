module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.FlagNormBounds
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.BinomialMoments
public import OAI.NumberTheory.Transcendence.Shared.Matrix.Shift
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Flag matrices from moment sequences

Uncentered moments determine a flag matrix for both the standard branches and
the continued branches. When the logarithms vary holomorphically in one
parameter, the logarithmic derivative advances one grade.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape

open Matrix

open scoped Matrix.Norms.Operator

variable (s : Shape)

abbrev MomentSequence := (s.Q →₀ ℕ) → ℕ → ℂ

variable (c : s.Code)

/-- Uncentered model at any supplied moments. -/
def flagOfMoments (x : s.Q → ℂ) (f : s.MomentSequence) : GL s.Wire ℂ :=
  s.shear (-(s.mix c f)) * s.trans x

def standardMoments (x : s.Q → ℂ) : s.MomentSequence :=
  fun a => uncenteredMoment (dot a x)

lemma flag_flagOfMoments (x) : s.flag c x = s.flagOfMoments c x (s.standardMoments x) :=
  s.flag_uncentered c x

lemma inv_flagOfMoments (x f) :
    (s.flagOfMoments c x f)⁻¹ = s.model (-x) (-(s.mix c f)) := by
  rw [flagOfMoments, _root_.mul_inv_rev, model, trans_neg, shear_neg, inv_inv, neg_neg]

lemma flagOfMoments_model (x f) :
    s.flagOfMoments c x f = s.model x (s.shift x (s.mix c f)) := by
  rw [((s.low_mix c f).shift x).model_eq, ← shift_add, neg_add_cancel, shift_zero, flagOfMoments]

lemma mix_congr {f g : s.MomentSequence}
    (h : ∀ a ∈ s.support c, ∀ k < s.R, f a k = g a k) :
    s.mix c f = s.mix c g := by
  simp only [mix_sum, momentLift_sum]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun k hk => ?_
  rw [h a ha k (Finset.mem_range.mp hk)]

lemma flagOfMoments_congr {f g : s.MomentSequence} {x}
    (h : ∀ a ∈ s.support c, ∀ k < s.R, f a k = g a k) :
    s.flagOfMoments c x f = s.flagOfMoments c x g := by
  rw [flagOfMoments, mix_congr _ _ h, flagOfMoments]

lemma flagOfMoments_change (x₀ f₀ x f) :
    (s.flagOfMoments c x₀ f₀)⁻¹ * s.flagOfMoments c x f =
      s.shear (s.shift x₀ (s.mix c f₀ - s.mix c f)) * s.trans (x-x₀) := by
  rw [inv_flagOfMoments, model, neg_neg, flagOfMoments, mul_assoc, ← mul_assoc (s.shear _), ← shear_add,
    ← sub_eq_add_neg, ← mul_assoc,
    ((s.low_mix c f₀).sub (s.low_mix c f)).trans_mul_shear,
    neg_neg, mul_assoc, ← trans_add, ← sub_eq_neg_add]

lemma flagOfMoments_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E → s.Q → ℂ} {f : E → s.MomentSequence} {t : E}
    (hx : AnalyticAt ℂ x t)
    (hf : ∀ a ∈ s.support c, ∀ k < s.R, AnalyticAt ℂ (fun t => f t a k) t) :
    AnalyticAt ℂ (fun t => (s.flagOfMoments c (x t) (f t)).val) t := by
  simp only [flagOfMoments, Units.val_mul, val_shear, val_trans, shearMat_eq]
  refine AnalyticAt.fun_mul (analyticAt_const.fun_add ?_) ((s.analyticAt_transMat _).comp hx)
  simp only [map_neg, mix_sum, momentLift_sum, map_sum, map_smul]
  exact (Finset.analyticAt_fun_sum _ fun a ha =>
    Finset.analyticAt_fun_sum _ fun k hk =>
      (hf a ha k (Finset.mem_range.mp hk)).fun_smul analyticAt_const).neg

def Steps (A : Matrix s.Wire s.Wire ℂ) : Prop :=
  ShiftHomog (fun i => (s.grade i : ℤ)) (fun i => (s.grade i : ℤ)) 1 A

private lemma steps_trans (v : s.Q → ℂ) :
    s.Steps (fderiv ℂ s.transMat 0 v) := by
  intro i j hij
  dsimp only at hij
  have hgap : s.grade i - s.grade j ≠ 1 := by omega
  have hl : HasDerivAt (fun t : ℂ => s.transMat (t • v)) (fderiv ℂ s.transMat 0 v) 0 := by
    have h : HasDerivAt (fun t : ℂ => t • v) v 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).smul_const v
    exact (s.analyticAt_transMat 0).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 h
      (zero_smul ..).symm
  have hn : HasDerivAt (fun t : ℂ => s.transMat (t • v) i j)
      ((fderiv ℂ s.transMat 0 v) i j) 0 :=
    (entryLinearMap ℂ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hl
  simp only [transMat_smul] at hn
  have he := hn.unique ((hasDerivAt_pow (s.grade i - s.grade j) (0:ℂ)).mul_const _)
  rw [he]
  generalize s.grade i - s.grade j = k at hgap ⊢
  rcases k with _|_|k
  · simp
  · contradiction
  · simp

private lemma steps_res_zero (a) :
    s.Steps (s.crossMatrix (s.res c a 0)) := by
  intro i j hij
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · dsimp only at hij
    change s.cross (s.res c a 0) i j = 0
    by_contra h
    have := (s.pureGap_res_zero c a).gap h
    omega
  · rfl
  · rfl

/-- Moment velocity pattern. -/
def drift (x : s.Q → ℂ) (d : (s.Q →₀ ℕ) → ℂ) : s.MomentSequence :=
  fun a k => d a * (-dot a x)^k

lemma mix_drift (x d) :
    s.mix c (s.drift x d) = ∑ a ∈ s.support c, d a • s.res c a (dot a x) := by
  simp only [mix_sum, res_momentLift, ← map_smul]
  rfl

private lemma steps_drift (x d) :
    s.Steps (s.crossMatrix (s.shift x (s.mix c (s.drift x d)))) := by
  simp only [mix_drift, map_sum, map_smul, shift_res, sub_self]
  intro i j hij
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun a _ => ShiftHomog.smul (s.steps_res_zero c a) (d a) hij

private lemma derive_crossMatrix (y : s.Q → ℂ) {f : ℂ → s.MomentSequence} {f' : s.MomentSequence} {z : ℂ}
    (hf : ∀ a ∈ s.support c, ∀ k < s.R, HasDerivAt (fun t => f t a k) (f' a k) z) :
    HasDerivAt (fun t => s.crossMatrix (s.shift y (s.mix c (f t))))
      (s.crossMatrix (s.shift y (s.mix c f'))) z := by
  simp only [mix_sum, momentLift_sum, map_sum, map_smul]
  exact HasDerivAt.fun_sum (fun a ha => HasDerivAt.fun_sum (fun k hk =>
    (hf a ha k (Finset.mem_range.mp hk)).smul_const _))

lemma derive_flagOfMoments_change {x : ℂ → s.Q → ℂ} {f : ℂ → s.MomentSequence} {x' f' z}
    (hx : HasDerivAt x x' z)
    (hf : ∀ a ∈ s.support c, ∀ k < s.R, HasDerivAt (fun t => f t a k) (f' a k) z) :
    HasDerivAt
      (fun t => ((s.flagOfMoments c (x z) (f z))⁻¹ * s.flagOfMoments c (x t) (f t)).val)
      (fderiv ℂ s.transMat 0 x' - s.crossMatrix (s.shift (x z) (s.mix c f'))) z := by
  simp only [flagOfMoments_change, Units.val_mul, val_shear, val_trans, shearMat_eq, map_sub]
  let K (t) := s.crossMatrix (s.shift (x z) (s.mix c (f t)))
  have h₁ := ((s.derive_crossMatrix c (x z) hf).const_sub (K z)).const_add 1
  have h₂ : HasDerivAt (fun t => s.transMat (x t - x z)) (fderiv ℂ s.transMat 0 x') z :=
    (s.analyticAt_transMat 0).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq z
      (hx.sub_const (x z)) (sub_self _).symm
  rw [sub_eq_neg_add (fderiv ℂ _ _ _)]
  simpa only [K, sub_self, transMat_zero, mul_one, add_zero, one_mul] using! h₁.fun_mul h₂

lemma steps_flagOfMoments {x : ℂ → s.Q → ℂ} {f : ℂ → s.MomentSequence} {x' z}
    (hx : HasDerivAt x x' z) (d : (s.Q →₀ ℕ) → ℂ)
    (hf : ∀ a ∈ s.support c, ∀ k < s.R,
      HasDerivAt (fun t => f t a k) (d a * (-dot a (x z))^k) z) :
    s.Steps ((s.flagOfMoments c (x z) (f z)).val⁻¹ *
      deriv (fun t => (s.flagOfMoments c (x t) (f t)).val) z) := by
  have h := (s.derive_flagOfMoments_change c hx (f' := s.drift (x z) d) hf).const_mul
    (s.flagOfMoments c (x z) (f z)).val
  simp only [← Units.val_mul, mul_inv_cancel_left] at h
  erw [h.deriv, ← GeneralLinearGroup.coe_inv, ← mul_assoc, Units.inv_mul, one_mul]
  exact ShiftHomog.sub (s.steps_trans _) (s.steps_drift ..)

end OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape
