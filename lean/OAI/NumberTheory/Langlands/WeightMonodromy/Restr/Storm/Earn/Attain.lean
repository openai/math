module

public import OAI.NumberTheory.Langlands.AR.Boxes
import OAI.NumberTheory.Langlands.AR.Boxes.BoxesPrice
import OAI.NumberTheory.Langlands.Supermodular.Penalty
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Attaining the section rank

Supermodular upper-semicontinuous maximization for the negative price.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Earn
open AR AR.Boxes

variable {I V : Type} {n : I → ℝ} [Fintype V] {e : V → I} {R : AR n}
  {a t : V → ℝ} {X : R.C}

private def defect (e : V → I) (a t : V → ℝ) (U W : Sb (R.gen X)) (v : V) : ℝ :=
  R.defect (e v) U W (a v) (t v)

private theorem angle (he : Function.Injective e) (a t : V → ℝ) (U W : Sb (R.gen X)) :
    R.d X U + R.d X W + dot n e (defect e a t U W) ≤ R.d X (U ⊔ W) + R.d X (U ⊓ W) := by
  have h := R.angle_defect U W (Finset.univ.map ⟨e, he⟩)
    (Function.extend e a 0) (Function.extend e t 0)
  simpa [he.extend_apply, dot, defect] using h

variable (D : Boxes.Stack e R X a t)

private def fee (U : Sb (R.gen X)) : ℝ :=
  Boxes.degree n e a * rk U + dot n e (residue D U)

private theorem exchange (U W : Sb (R.gen X)) :
    fee D (U ⊔ W) + fee D (U ⊓ W) ≤
      fee D U + fee D W + dot n e (defect e a t U W) := by
  unfold fee
  rw [add_add_add_comm, ← mul_add, rk_sup_add_rk_inf, mul_add]
  conv_rhs => rw [add_add_add_comm (_ * _) (dot ..) (_ * _), add_assoc]
  rw [← dot_add, ← dot_add, ← dot_add]
  refine add_le_add le_rfl (dot_mono (R := R) (fun v => ?_))
  unfold residue
  have hi := gap_triangle (D v) (R.sp (e v) U _ _ ⊓ R.sp (e v) W _ _)
    (R.sp (e v) (U ⊓ W) (a v) (t v))
  have he :
      gap (R.sp (e v) U _ _ ⊓ R.sp (e v) W _ _) (R.sp (e v) (U ⊓ W) (a v) (t v)) =
        defect e a t U W v := by
    rw [gap, inf_of_le_right (R.sp_inf_le ..)]
    rfl
  refine (add_le_add (gap_anti_right (R.le_sp_sup ..) _) hi).trans ?_
  rw [← add_assoc, he]
  apply add_le_add _ le_rfl
  simpa using gap_sup_add_gap_inf (D v) (D v) (R.sp (e v) U _ _) (R.sp (e v) W _ _)

private def value (U : Sb (R.gen X)) : EReal := R.d X U + ((-fee D U : ℝ) : EReal)

private theorem value_eq (U : Sb (R.gen X)) : value D U = -score D U := by
  unfold value fee score
  rw [EReal.neg_add (Or.inr (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_bot _)),
    neg_neg, EReal.coe_neg]
  rfl

private theorem super (he : Function.Injective e) : Supermodular (value D) := by
  intro U W
  unfold value
  rw [add_add_add_comm, add_add_add_comm (R.d X (U ⊔ W)) _ (R.d X (U ⊓ W))]
  refine le_trans ?_ (add_le_add (angle he a t U W) le_rfl)
  rw [add_assoc (_ + _) _ (_ + _)]
  refine add_le_add le_rfl ?_
  simp only [← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith only [exchange D U W]

private theorem usc : UpperSemicontinuous (value D) := by
  have hc : Continuous (fee D) := by
    refine (continuous_const.mul continuous_rk).add ?_
    unfold dot
    refine continuous_finsetSum _ (fun v _ => continuous_const.mul ?_)
    have hl : LipschitzWith ⟨_, le_max_right ..⟩
        (fun U : Sb (R.gen X) => R.sp (e v) U (a v) (t v)) :=
      LipschitzWith.of_dist_le_mul fun U W => R.dist_sp ..
    exact continuous_gap.comp (continuous_const.prodMk hl.continuous)
  exact ((R.degree X).upperSemicontinuous).add'
    (continuous_coe_real_ereal.comp hc.neg).upperSemicontinuous
    (fun _ => EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _)))

public theorem minimum_score (he : Function.Injective e) (ha : 0 ≤ Boxes.degree n e a) :
    IsLeast (Set.range (score D)) (⨅ U, score D U) := by
  have hb : ∃ c : ℝ, ∀ U, value D U ≤ c := by
    obtain ⟨c, hc⟩ := R.d_bdd X
    refine ⟨c, fun U => le_trans (add_le_of_nonpos_right (EReal.coe_nonpos.mpr ?_)) (hc U)⟩
    exact neg_nonpos.mpr (add_nonneg (mul_nonneg ha (rk_nonneg _))
      (Finset.sum_nonneg fun _ _ => mul_nonneg (R.n_pos _).le (gap_nonneg ..)))
  obtain ⟨U, hv : value D U = _, _⟩ := ((super D he).opt (usc D) hb).1
  have le W : score D U ≤ score D W := by
    rw [← EReal.neg_le_neg_iff, ← value_eq, ← value_eq, hv]
    exact le_iSup _ W
  refine ⟨⟨U, (le_iInf le).antisymm (iInf_le _ U)⟩, ?_⟩
  rintro _ ⟨W, rfl⟩
  exact iInf_le _ W

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Earn
