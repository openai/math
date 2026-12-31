module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Budget
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Surface
import OAI.NumberTheory.Langlands.Band.Pieces
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Put the polylog budget of a narrow mask into manuscript form.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

theorem error_nonneg {c S : ℝ} (hc : 0 ≤ c) (hS : 0 ≤ S) (H d T w rd M) :
    0 ≤ error c H d T w S rd M := by
  unfold error
  positivity

structure Price (C L c : ℝ) : Prop where
  large : 8 ≤ c
  apply {H d T} (hH : 0 ≤ H) (hd : 0 ≤ d) (hT : 0 ≤ T) {w} (hw : 0 < w)
      {K : GField} {J : Band K.G} {S M} (hJ : Narrow J S M) (hne : J ≠ ⊥) :
    ∃ e, Budget.arith K C L H d T w J e ∧
      e ≤ error c H d T w S (NumberField.rootDiscr K) M / 3

namespace Price

open Real

variable {C L H d T w : ℝ}
  {K : GField} {J : Band K.G} {S M : ℝ}

private theorem rd_pos (K : GField) : 0 < NumberField.rootDiscr K := by
  rw [NumberField.rootDiscr_def]
  have := NumberField.discr_ne_zero K
  positivity

private theorem coarse {X : ℝ} (hr : NumberField.rootDiscr K ≤ X) :
    Budget.Coarse J (log X) := by
  refine ⟨K, le_rfl, log_le_log (rd_pos K) hr, J, ?_⟩
  rw [GField.res_refl]; ext; rfl

private theorem fits {X α} (hX : 3 ≤ X)
    (ha : 2 ≤ α) (hC : C ≤ α) (hL : L ≤ α) (hw : 0 < w)
    (hH : H/w ≤ X) (ht : S/w*(d+T) ≤ X)
    (hJ : Narrow J S M) (hne : J ≠ ⊥) (hm : M ≤ X) :
    Budget.Fits C L H d T w J (log X) (α * log X) := by
  have xp : 0 < X := by linarith
  have ll : 1 ≤ log X := (le_log_iff_exp_le xp).mpr (exp_one_lt_three.le.trans hX)
  have ln : 0 ≤ log X := by linarith
  have ar : α ≤ α * log X := le_mul_of_one_le_right (by linarith) ll
  have cost : 2*X ≤ exp (α*log X) := calc
    _ ≤ X*X := mul_le_mul_of_nonneg_right (by linarith) xp.le
    _ = exp (2*log X) := by rw [two_mul, exp_add, exp_log xp]
    _ ≤ _ := by gcongr
  have enough : X ≤ exp (α*log X) := by linarith
  refine ⟨hC.trans ar, hL.trans ar,
    ((log_le_sub_one_of_pos xp).trans (sub_le_self _ zero_le_one)).trans enough,
    ln, (exp_log xp).symm ▸ ?_, (div_le_iff₀' hw).mp (hH.trans enough), ?_⟩
  · exact hJ.pieces.mono hm
  · have hs := hJ.radius
    have hs' : 0 < 5*S/4 := by positivity
    have lo : (5*S/4)⁻¹ ≤ exp J.right := by
      rw [← exp_log hs', ← exp_neg]
      exact exp_le_exp.mpr ((Band.le_left hne hJ.support).trans (Band.left_lt_right hne).le)
    calc d+T
      _ ≤ w * (5*S/4)⁻¹ * (5/4 * X) := by
        field_simp at ht ⊢
        linarith
      _ ≤ w * exp J.right * exp (α * log X) := by
        gcongr
        linarith

private theorem normal {X α c} (hX : 3 ≤ X)
    (hC : 1 ≤ C) (hc : C * (1 + α^8) ≤ c/3)
    (hJ : Narrow J S M) (hne : J ≠ ⊥) :
    Budget.normal C w J (log X) (α * log X) ≤
      w^2/S * (c * log X ^ 8) / 3 := by
  have ll : 1 ≤ log X := (le_log_iff_exp_le (by linarith)).mpr (exp_one_lt_three.le.trans hX)
  have ln : 0 ≤ log X := by linarith
  have hs := hJ.radius
  have cn : 0 ≤ C := by linarith
  have hi : exp J.right ≤ S⁻¹ := by
    rw [← exp_log hs, ← exp_neg]
    exact exp_le_exp.mpr (Band.right_le hne hJ.support)
  unfold Budget.normal
  calc
    _ ≤ C * (w^2 * S⁻¹ * (log X ^ 8 + (α * log X)^8)) := by
      gcongr
      exact le_self_pow₀ ll (by norm_num)
    _ = w^2/S * (C * (1 + α^8)) * log X ^ 8 := by ring
    _ ≤ w^2/S * (c/3) * log X ^ 8 := by gcongr
    _ = _ := by ring

theorem exists_price (hC : 1 ≤ C) (L) : ∃ c, Price C L c := by
  let α := max 2 (max C L)
  let c := max 8 (3 * (C * (1 + α^8)))
  have hc : C * (1 + α^8) ≤ c/3 :=
    (le_div_iff₀' (by norm_num : (0:ℝ)<3)).mpr (le_max_right ..)
  refine ⟨c, le_max_left .., ?_⟩
  intro H d T hH hd hT w hw K J S M hJ hne
  let X := 2 + (2 + NumberField.rootDiscr K + M + H/w + S/w * (d+T))
  have rn := rd_pos K
  have mn := hJ.one
  have wn := div_nonneg hH hw.le
  have tn := mul_nonneg (div_nonneg hJ.radius.le hw.le) (add_nonneg hd hT)
  have hX : 3 ≤ X := by unfold X; linarith
  refine ⟨_, ⟨log X, α * log X, ?_, Or.inl ⟨coarse ?_, rfl⟩⟩, normal hX hC hc hJ hne⟩
  · refine fits hX (le_max_left ..) (le_max_of_le_right (le_max_left ..))
      (le_max_of_le_right (le_max_right ..)) hw ?_ ?_ hJ hne ?_ <;>
      unfold X <;> linarith
  · unfold X; linarith

end Price
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
