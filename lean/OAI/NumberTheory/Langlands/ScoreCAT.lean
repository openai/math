module

public import OAI.NumberTheory.Langlands.ScoreSpace
public import OAI.NumberTheory.Langlands.ScoreAlgebra
public import OAI.NumberTheory.Langlands.Score.Concavity
public import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# CAT(0) cone of finite second-moment flags

P1 measurements:geometry; P7 AR. Uses superadditivity derived by
restriction and slicing; uniform for flags of unbounded score.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

namespace Score

theorem d2_scale (F G : Score L) {t : ℝ} (ht : 0 ≤ t) :
    (F.scale t).d2 (G.scale t) = t * F.d2 G := by
  have rf := F.realizes_fst G
  have rg := F.realizes_snd G
  rw [(rf.scale ht).d2 (rg.scale ht), rf.d2 rg]
  simp_rw [← mul_sub, mul_pow, MeasureTheory.integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht]

theorem d2_scale_scale (F : Score L) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (F.scale a).d2 (F.scale b) = |a - b| * F.d2 0 := by
  rw [(F.realizes.scale ha).d2 (F.realizes.scale hb),
    F.realizes.d2 F.grid.realizes_zero]
  simp_rw [← sub_mul, mul_pow, MeasureTheory.integral_const_mul, sub_zero]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

end Score

namespace Score2

instance : AddCommMagma (Score2 L) where
  add_comm F G := toScore_injective (add_comm F.toScore G.toScore)

instance : AddZeroClass (Score2 L) where
  add_zero F := toScore_injective (add_zero F.toScore)
  zero_add F := toScore_injective (zero_add F.toScore)

variable (F G : Score2 L)

@[simp] theorem zero_scale (a : ℝ) : (0 : Score2 L).scale a = 0 :=
  toScore_injective (Score.zero_scale _)

private theorem cmp {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    IsComparisonPoint F G t (F.scale (1-t) + G.scale t) := by
  intro H
  rw [mul_comm t (1-t)]
  exact Score.d2_sq_combo_le F.l2 G.l2 H.l2 (sub_nonneg.mpr ht') ht (sub_add_cancel ..)

instance : CAT0 (Score2 L) where
  comparison F G _ ht ht' := ⟨_, F.cmp G ht ht'⟩

theorem interp_eq {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    interp F G t = F.scale (1-t) + G.scale t :=
  ((F.cmp G ht ht').eq ht ht').symm

theorem pairing_eq : pairing F G = F.pair G := by
  rw [pairing, dist_eq, dist_eq, dist_eq, Score.d2_sq F.l2 G.l2]
  simp only [toScore_zero, Score.d2_zero_sq]
  ring

private theorem radial {t : ℝ} (ht : 0 ≤ t) : IsRadialPoint F t (F.scale t) := by
  constructor
  · simpa only [dist_eq, toScore_zero, toScore_scale, Score.zero_scale] using Score.d2_scale F.toScore 0 ht
  · simpa only [dist_eq, toScore_zero, toScore_scale, Score.scale_one] using Score.d2_scale_scale F.toScore ht zero_le_one

instance : CAT0Cone (Score2 L) where
  similar F G t ht ht' := by
    rw [interp_eq 0 F ht ht', interp_eq 0 G ht ht', zero_scale, zero_add, zero_add]
    exact Score.d2_scale F.toScore G.toScore ht
  radial F _ ht := ⟨_, F.radial ht⟩

theorem dilate_eq (t : ℝ) : dilate t F = F.scale t := by
  have e : dilate (max t 0) F = dilate t F := by
    unfold dilate
    simp
  rw [← e, ← (F.radial (le_max_right t 0)).eq (le_max_right _ _)]
  exact toScore_injective (F.toScore.scale_max_zero t)

theorem coneAdd_eq : coneAdd F G = F + G := by
  have h : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rw [coneAdd, dilate_eq, interp_eq F G h (by norm_num), show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  apply toScore_injective
  rw [toScore_scale, toScore_add, toScore_add, toScore_scale, toScore_scale,
    ← Score.add_scale, Score.scale_scale _ h zero_le_two]
  norm_num

end OAI.NumberTheory.Langlands.Score2
