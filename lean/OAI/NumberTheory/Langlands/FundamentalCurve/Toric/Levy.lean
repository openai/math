module

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Due
import OAI.NumberTheory.Langlands.Score.GapIntegral
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Lift-tax as levy integrated over levels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith _root_.MeasureTheory

/-- Integrability of Lipschitz layer costs. -/
lemma layer_integrable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {c : ℝ} {f : L → ℝ}
    (bot : f ⊥ = 0) (top : f ⊤ = 0)
    (lip : ∀ a b, f a - f b ≤ c * rdist a b) {F : Score L} (h : F.L1) :
    Integrable fun t => f (F.ge t) := by
  have g : Monotone fun a => f a + c * rk a := fun a b hab => by
    have h := lip a b
    rw [rdist_of_le hab] at h
    dsimp
    linarith
  have m : Measurable fun t => f (F.ge t) := by
    convert ((g.comp_antitone F.ge_antitone).measurable.sub (measurable_const (a := c) |>.mul
      (rk_mono.comp_antitone F.ge_antitone).measurable)) using 1
    ext; simp
  refine (((F.l1_iff_integrable_rdist).mp h).const_mul c).mono' m.aestronglyMeasurable
    (.of_forall fun t => ?_)
  have e : f ((0 : Score L).ge t) = 0 := by
    simp [Score.zero_def]
    split <;> assumption
  rw [Real.norm_eq_abs, ← sub_zero (f (F.ge t)), ← e]
  exact abs_sub_le_iff.mpr ⟨lip .., by rw [rdist_comm]; exact lip ..⟩


namespace Period

variable {R : Arith} [Coherent R] {A : R.Bundle} {v : R.Place} {T : ℝ}
variable (p : Period v T)

lemma levy_addConst (v : R.Place) (T : ℝ) (A : R.Bundle) (F : Score A.Cut) (a : ℝ) :
    levy v T A (F.addConst a) = levy v T A F := by
  simp only [levy, Score.ge_addConst]
  exact integral_sub_right_eq_self (fun t => dueMin v T A (sp v T A (F.ge t))) a

include p

lemma levy_free (n : A.Neutral) {F : Score A.Cut} (h : Free A F) :
    levy v T A F = 0 := by
  simp [levy, p.dueMin_sp_zero n (h _)]

lemma levy_nonneg (n : A.Neutral) (F : Score A.Cut) : 0 ≤ levy v T A F :=
  integral_nonneg fun _ => p.dueMin_nonneg n _

lemma levy_zero (n : A.Neutral) : levy v T A 0 = 0 :=
  p.levy_free n fun t => by
    rw [Score.zero_def]
    by_cases h : t ≤ 0 <;> simp [Bundle.Clear, h, n.deg]


lemma levy_scale (n : A.Neutral) (F : Score A.Cut) {a : ℝ} (h : 0 ≤ a) :
    levy v T A (F.scale a) = a * levy v T A F := by
  rcases h.eq_or_lt with h | h
  · rw [← h, Score.scale_neg_or_zero _ le_rfl, zero_mul, p.levy_zero n]
  simp only [levy, Score.ge_scale _ h]
  rw [Measure.integral_comp_div (fun t => dueMin v T A (sp v T A (F.ge t))) a,
    abs_of_pos h, smul_eq_mul]

lemma levy_ind (n : A.Neutral) (X : A.Cut) :
    levy v T A (.ind X) = dueMin v T A (sp v T A X) := by
  unfold levy
  have h : (fun t => dueMin v T A (sp v T A ((Score.ind X).ge t))) =
      (Set.Ioc 0 1).indicator fun _ => dueMin v T A (sp v T A X) := by
    ext t
    rw [Score.ge_ind]
    split
    · simp [Set.indicator, not_lt.mpr ‹_›]
      exact p.dueMin_sp_zero n (by simp [Bundle.Clear, n.deg])
    · split
      · simp [Set.indicator, not_le.mp ‹_›, ‹_›]
      · simp [Set.indicator, ‹_›]
        exact p.dueMin_sp_zero n A.d_bot
  rw [h, integral_indicator measurableSet_Ioc, setIntegral_const]
  simp


variable [v.canSpec.Good]

omit [Coherent R] in
lemma dueMin_sp_lip (n : A.Neutral) (U V : A.Cut) :
    dueMin v T A (sp v T A U) - dueMin v T A (sp v T A V) ≤ T * rdist U V :=
  (p.dueMin_lip n _ _).trans (by
    simpa [sp, p.one, p.width] using v.canSpec.rdist_sp_le (-T) 0 A U V)

lemma integrable_levy (n : A.Neutral) {F : Score A.Cut} (h : F.L1) :
    Integrable fun t => dueMin v T A (sp v T A (F.ge t)) :=
  layer_integrable (p.dueMin_sp_zero n A.d_bot)
    (p.dueMin_sp_zero n (by simp [Bundle.Clear, n.deg])) (p.dueMin_sp_lip n) h

lemma levy_lip (n : A.Neutral) {F G : Score A.Cut} (f : F.L1) (g : G.L1) :
    levy v T A F - levy v T A G ≤ T * F.d1 G := by
  rw [levy, levy, ← integral_sub (p.integrable_levy n f) (p.integrable_levy n g),
    Score.d1_eq_integral, ← integral_const_mul]
  exact integral_mono ((p.integrable_levy n f).sub (p.integrable_levy n g))
    ((Score.integrable_rdist_ge f g).const_mul T)
    (fun _ => p.dueMin_sp_lip n _ _)

end Period
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
