module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Cup
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SensorAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Digits

/-!
# Seam gap in panel distance
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open Analysis.Langlands

open _root_.MeasureTheory Square MT Set
open Bose
open scoped RealInnerProductSpace

open Thread Filter Topology EN

variable {p : ℕ} [Fact p.Prime] {J : Job}
variable {T : Thermal (Cp p)} {P : Stencil J}

def Job.kick (J : Job) (a : ℝ) :=
  2 * (a * J.T)^2 * ((1-100*J.ε)*(Square.area * J.area))

/-- The intermediate estimate. -/
class PanelKick : Prop where
  bound : ∀ {p : ℕ} [Fact p.Prime] {J : Job} (c : Cup p J)
    {T : Thermal (Cp p)} {P : Stencil J}, T.Rated → ∀ (S : P.Stage), c.Small P S.a →
    ∀ M : Thread.Model T, J.kick S.a ≤
      dist ((c.still T S).pt M) ((c.moving T S).pt M) ^ 2


namespace Cup

open Stencil Tensor

variable (c : Cup p J)

lemma valid_still [SensorAPI] [FreshAPI] (r : T.Rated) (S : Stage P) (M : Thread.Model T) :
    (c.still T S).Valid M := by
  have H := M.sensorLaw
  exact (H.prod (H.prod
    (H.validOne _ (c.slot r) _ (c.band (S.sea_band J.leaf_left.toFit J.Hpos.le)))
    (H.validOne _ (c.slot r) _ (c.band (S.sea_band J.leaf_right.toFit J.Hpos.le)))).1
    (H.validOne _ (c.slot r) _ (c.band S.sky_band))).1


def rig (S : Stage P) {j : ℝ} (hj : 0 < j) (n : ℕ) : Rig P :=
  ⟨S, zoom n * j, mul_pos (zoom_pos n) hj⟩

lemma rich [BetaAPI] (S : Stage P) {j} (hj : 0 < j) (C) :
    ∀ᶠ i in Thread.omega.f, (rig S hj i.n).Rich C i.b := by
  have hg : Tendsto (fun n => (rig S hj n).ratio) Thread.u.f atTop :=
    (tendsto_zoom.atTop_mul_const hj).atTop_div_const S.scale_pos
  exact omega_of_nb (Rig.often_rich hg C)

variable [SheetAPI] [Penalty.Amplify.API] [ReadAPI] [ChordAPI] [ScalarAPI]
  [BetaAPI] [FreshAPI] [FreshWindowAPI]

private lemma net (r : T.Rated) (S : Stage P) (hs : c.Small P S.a)
    {j} (hj : 0 < j) :
    let x := c.still T S; let y := c.moving T S
    ∀ᶠ i in Thread.omega.f, ∀ w,
      x.net x j i w ≤ Rig.meanFee (x.net y j i w) (y.net x j i w) + ↑(-(J.kick S.a) / (2*i.s*j)) := by
  let := Fintype.ofFinite c.F
  dsimp only
  filter_upwards [rich S hj (digitCost p)] with i hi
  intro w
  let g := rig S hj i.n
  have gap := g.gap_charge (T.law i w) (T.side i w) i.b_pos (c.slot r i w)
    c.broad (c.accurate r g hs i w) (digitCost_nonneg p)
    (by
      have loss := digitLoss p (T.side i w) (r.abs i w)
      simpa only [r.scale,div_eq_inv_mul] using loss)
    hi

  have claim : -(J.kick S.a) / (2*i.s*j) = -g.claim := by
    rw [Job.kick,Rig.claim]
    change -(2*S.scale^2 * _) / (2*i.s*j) = -(S.scale^2 / (i.s*j) * _)
    have := i.s_pos
    field_simp
  have x := c.still_draw T g i.b (T.tag i w)
  have y := c.moving_draw T g i.b (T.tag i w)
  rw [← c.bill_layer T g j i w rfl x x, ← c.bill_layer T g j i w rfl x y,
    ← c.bill_layer T g j i w rfl y x] at gap
  have bill := add_le_add_left gap (↑(-g.claim) : EReal)
  rw [add_assoc,← EReal.coe_add, add_neg_cancel,EReal.coe_zero,add_zero] at bill
  have ef : (c.moving T S).fund = (c.still T S).fund := rfl
  simp only [Panel.net, ef, sub_eq_add_neg, ← EReal.coe_neg,Rig.meanFee_add]
  rw [claim, add_right_comm _ _ (↑(-g.claim) : EReal)]
  exact add_le_add bill le_rfl

theorem panelKick [SensorAPI] : PanelKick where
  bound := by
    intro p _ J c T P r S hs M
    have x := c.valid_still r S M
    have y : (c.moving T S).Valid M := (M.sensorLaw.gate x c.shear.symm).1
    rw [← sub_nonneg,sub_eq_add_neg]
    have e : (0 : ℝ) ≤ 1/2 := by norm_num
    have h := M.sensorLaw.convex x x x y y x e e
      (by norm_num) (D := - (J.kick S.a)) (by
        intro ε hε
        filter_upwards [eventually_gt_atTop 0] with j hj
        filter_upwards [c.net r S hs hj] with i hi
        intro w
        apply (hi w).trans (add_le_add le_rfl _)
        exact EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right
          (le_add_of_nonneg_right hε.le) (by have := i.s_pos; positivity)))
    rw [dist_comm ((c.moving T S).pt M) _, ← add_mul,
      show (1 : ℝ)/2 + 1/2 = 1 by norm_num, one_mul] at h
    simpa using h

end Cup
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
