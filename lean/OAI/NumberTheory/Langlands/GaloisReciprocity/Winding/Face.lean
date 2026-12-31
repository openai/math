module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Coupon
public import OAI.NumberTheory.Langlands.PrismApt
public import OAI.NumberTheory.Langlands.Score2.SbScore2
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Literal tensor trials: the two static comparisons

Active generic score with slot age front at a given level.
Passive generic score an apartment ramp of a literal marker.
The joint tensor image under any prism:
* under the sum strip plus scalar error if passive score means front filled;
* displays coupons if passive score covers both coupon and front cost.
These are used respectively on disk boundary and for recovered center.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections

variable {R : Arith} [R.Coherent] {K : GField} {b : ℝ}
    (X Y : R.Bundle) {P : Profile K.G → X.Cut} {I : FBand b} {i : K.G}
    (A : Score2 X.Cut) (M : Score2 Y.Cut) {t : ℝ} (f : Ramp)
    {Z : Type} [Lattice Z] [Ranked Z] [BT Z] {p : Z}
    (Q : Prism (X.tensor Y).Cut p)
    [MetricSpace Z] [BTMetric Z] [CompleteSpace Z]

lemma send_display (ht : 0 < t) (v g cost : ℝ → ℝ)
    (hzero : P (stamp I i 0) = ⊥)
    (ha : ∀ x, P (stamp I i (g x)) ≤ A.toScore.ge (-cost x))
    (hpaid : ∀ x, v x ≤ f (t*x) - cost x) (s) :
    Q.strip 0 s (piece X Y P I i (coupon v g s) M) ≤
      Q.send (A.tensor (BT.apt 0 (M.scale t) f)).toScore ⊔ p := by
  let C := BT.apt 0 (M.scale t) f
  let F := (A.tensor C).toScore
  let r := Sb.pair X.gen Y.gen
  have h := (Q.sends (A.tensor C).l2).strip_le 0 s
  rw [shift_zero] at h
  refine (Q.strip_mono _ _ (iSup_le fun x => ?_)).trans h
  dsimp only
  unfold coupon
  split
  · rename_i hx
    exact (r.rect_mono (ha x) (M.ge_le_apt_scale f ht x)).trans
      ((r.rect_le_ge_tensor ..).trans (F.ge_antitone (by linarith only [hx,hpaid x])))
  · rw [hzero,r.bot_rect]
    exact bot_le

lemma send_under (ht : 0 < t) (g cost : ℝ → ℝ) (e : ℝ) {H : ℝ} (hH : 0 < H)
    (ha0 : A.toScore ≤ 0)
    (ha : ∀ x, A.toScore.ge (-cost x) ≤ P (stamp I i (g x)))
    (hf : ∀ x, f (t*x) ≤ cost x + e)
    (hb : ∀ x, f (t*x) ≤ H + e)
    {u} (hu : piece X Y P I i g M ≤ u) :
    Q.send (A.tensor (BT.apt 0 (M.scale t) f)).toScore ≤ shift (Q.strip 0 H u) e := by
  let C := BT.apt 0 (M.scale t) f
  let r := Sb.pair X.gen Y.gen
  refine (Q.sends (A.tensor C).l2).mono ((Q.sends_scale_ind _ hH).addConst e) ?_
  refine Score.le_iff_gt.mpr fun s => ?_
  change (r.tensor A.toScore C.toScore).gt s ≤ _
  rw [IndepPair.gt_tensor_right,Score.gt_addConst,Score.gt_scale _ hH,Score.gt_ind]
  refine iSup_le fun a => ?_
  rw [M.gt_apt_scale _ ht,r.rect_iSup]
  refine iSup_le fun x => ?_
  rw [r.rect_iSup]
  refine iSup_le fun hx => ?_
  split
  · exact le_top
  rename_i h
  have hs : e ≤ s := sub_nonneg.mp (by simpa using (le_div_iff₀ hH).mp (not_lt.mp h))
  split
  · refine LE.le.trans ?_ hu
    refine le_iSup_of_le x (r.rect_mono ?_ le_rfl)
    exact (A.toScore.ge_antitone (by linarith only [hx,hs,hf x])).trans (ha x)
  · rename_i h
    have hp : 0 < a := by linarith only [hx,hb x,(le_div_iff₀ hH).mp (not_lt.mp h)]
    have hh := ha0 a
    rw [Score.zero_def,Score.ge_constant,ite_eq_right hp.not_ge] at hh
    rw [bot_unique hh,r.bot_rect]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
