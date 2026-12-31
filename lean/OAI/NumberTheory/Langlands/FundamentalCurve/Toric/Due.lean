module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Comparison
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Lifting cost on cuts: elementary bounds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith

variable {R : Arith}

structure Period (v : R.Place) (T : ℝ) : Prop where
  one : v.weight = 1
  pos : 0 < T

abbrev wCut (v : R.Place) (T : ℝ) (A : R.Bundle) := Sb (v.reduce (-T) 0 A.obj)

variable {v : R.Place} {T : ℝ} {A : R.Bundle}

lemma le_dueMin (U : wCut v T A) {c : ℝ}
    (h : ∀ X : A.Cut, A.Rational X → c ≤ due v T A U X) :
    c ≤ dueMin v T A U :=
  haveI : Nonempty {X // A.Rational X} := ⟨⊥, A.rational_bot⟩
  le_ciInf fun X => h _ X.prop

namespace Period
variable (p : Period v T)
include p


lemma width : Arith.width (-T) 0 = T := by simp [Arith.width, p.pos.le]

lemma len (X : R.C) : v.len X = R.deg X := by simp [Place.len, p.one]

lemma due_eq (U : wCut v T A) (X : A.Cut) :
    due v T A U X = rdist U (sp v T A X) - 2 * (A.d X).toReal := by
  simp only [due, p.len, rdist, gap, rk_sb]
  rw [inf_comm (sp ..) U]
  ring

lemma due_nonneg (n : A.Neutral) (U : wCut v T A) (X : A.Cut) :
    0 ≤ due v T A U X := by
  rw [p.due_eq]
  exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (EReal.toReal_nonpos (n.nonpos X))).trans (rdist_nonneg ..))

lemma dueMin_nonneg (n : A.Neutral) (U : wCut v T A) : 0 ≤ dueMin v T A U :=
  le_dueMin _ fun X _ => p.due_nonneg n U X

lemma dueMin_le (n : A.Neutral) (U : wCut v T A) {X : A.Cut} (h : A.Rational X) :
    dueMin v T A U ≤ due v T A U X :=
  ciInf_le (f := fun X : {X // A.Rational X} => due v T A U X.1)
    ⟨0, by rintro _ ⟨_,rfl⟩; exact p.due_nonneg n U _⟩ ⟨X,h⟩

lemma dueMin_sp_le (n : A.Neutral) {X : A.Cut} (h : A.Rational X) :
    dueMin v T A (sp v T A X) ≤ -(2 * (A.d X).toReal) := by
  apply (p.dueMin_le n _ h).trans
  simp [p.due_eq]


lemma dueMin_sp_zero (n : A.Neutral) {X : A.Cut} (h : A.Clear X) :
    dueMin v T A (sp v T A X) = 0 := by
  change A.d X = 0 at h
  apply le_antisymm _ (p.dueMin_nonneg n _)
  refine (p.dueMin_sp_le n (Bundle.d_ne_bot.mp ?_)).trans ?_
  · simp [h]
  · simp [h]

lemma dueMin_lip (n : A.Neutral) (U V : wCut v T A) :
    dueMin v T A U - dueMin v T A V ≤ rdist U V := by
  refine sub_le_comm.mp (le_dueMin _ fun X h => ?_)
  have g := p.dueMin_le n U h
  rw [p.due_eq] at g ⊢
  linarith [rdist_triangle U V (sp v T A X)]

lemma continuous_dueMin (n : A.Neutral) : Continuous (dueMin v T A) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun U V => ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  exact abs_sub_le_iff.mpr ⟨p.dueMin_lip n U V, dist_comm U V ▸ p.dueMin_lip n V U⟩

variable [v.canSpec.Good]

lemma rk_sp (X : A.Cut) : rk (sp v T A X) = T * rk X := by
  simp [sp, Specialization.rk_sp, p.one, p.width]

lemma dueMin_top (n : A.Neutral) : dueMin v T A ⊤ = 0 := by
  simpa [sp] using p.dueMin_sp_zero n (X := ⊤) (by simp [Bundle.Clear, n.deg])

lemma dueMin_bot (n : A.Neutral) : dueMin v T A ⊥ = 0 := by
  simpa [sp] using p.dueMin_sp_zero n (X := ⊥) A.d_bot

end Period
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
