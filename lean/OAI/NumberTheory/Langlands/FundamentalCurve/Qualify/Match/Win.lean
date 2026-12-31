module

public import OAI.NumberTheory.Langlands.SpCylAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermSpecAPI

import OAI.NumberTheory.Langlands.Horizon

/-!
# Gap through a spectator interval
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Match

open ArithmeticIntersections Arith
open scoped Ac
open Filter Topology

variable [SpCylAPI] [GermSpecAPI]
variable {R : Arith} {P : PrimePlaces R} {γ : ReturnGerm P}
variable (A C : R.Bundle) (X Y : ℝ → A.Cut) {c d : ℝ}

omit [SpCylAPI] in
theorem tendsto_win (γ : ReturnGerm P) (d : ℝ) :
    Tendsto
      (fun i : PIndex P =>
        i.2.evaluation.winGap (P.spec i.2.1) A (d * deltaPrime i.2.1) (X i.1) (Y i.1))
      γ.filter (𝓝 (gap (γ.bar A d X) (γ.bar A d Y) / d)) := by
  unfold ReturnGerm.bar ReturnGerm.specialize
  refine (((γ.depthValid A d).tendsto_gap _ _).div_const d).congr
    (fun i => ?_)
  rw [PPoint.scaledGap, show ∀ x y : ℝ, x / y / d = x / (d * y) by
    intros; simp only [div_eq_mul_inv, mul_inv_rev]; ring]
  rfl

theorem win_mono (hg : γ.Good) (h : c ≤ d) :
    gap (γ.bar A c X) (γ.bar A c Y) / c ≤
      gap (γ.bar A d X) (γ.bar A d Y) / d := by
  apply le_of_tendsto_of_tendsto (tendsto_win ..) (tendsto_win ..)
  filter_upwards [hg.eventually_spec] with i hi
  exact i.2.evaluation.winGap_mono (P.spec _) _ _ _
    (mul_le_mul_of_nonneg_right h (deltaPrime_pos _).le)

/-- Germ version of the widened overlap estimate. -/
theorem win (hg : γ.Good) (hd : 0 < d) (b) (U V : γ.Cut C b) :
    gap (γ.bar A d X) (γ.bar A d Y) / d * gap U V - d * A.rank * C.rank ≤
      gap (γ.left A C b (γ.bar A b X) ⊓ γ.right A C b U)
          (γ.left A C b (γ.bar A b Y) ⊔ γ.right A C b V) := by
  obtain ⟨u,rfl⟩ := γ.surjective_cutOf U
  obtain ⟨v,rfl⟩ := γ.surjective_cutOf V
  have t := ((tendsto_win A X Y γ d).mul ((γ.depthValid C b).tendsto_gap u v)).sub_const
    (d * A.rank * C.rank)
  unfold ReturnGerm.bar ReturnGerm.specialize
  rw [GermCylinderAPI.left_cutOf, GermCylinderAPI.left_cutOf,
    GermCylinderAPI.right_cutOf, GermCylinderAPI.right_cutOf,
    ← ReturnGerm.cutOf_inf, ← ReturnGerm.cutOf_sup]
  apply le_of_tendsto_of_tendsto t ((γ.depthValid (A.tensor C) b).tendsto_gap _ _)
  filter_upwards [hg.eventually_spec] with i hi
  have g := (SpCylAPI.family (P.spec i.2.1) (depthLo i.2.1 b) 0 A C).left.win
    i.2.evaluation (mul_pos hd (deltaPrime_pos i.2.1)) (X i.1) (Y i.1) (u i) (v i)
  unfold PPoint.scaledGap
  rw [← mul_div_assoc, div_sub' (deltaPrime_pos _).ne']
  apply div_le_div_of_nonneg_right _ (deltaPrime_pos _).le
  rw [show deltaPrime i.2.1 * (d * A.rank * C.rank) = d * deltaPrime i.2.1 * A.rank * C.rank by ring]
  exact g

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Match
