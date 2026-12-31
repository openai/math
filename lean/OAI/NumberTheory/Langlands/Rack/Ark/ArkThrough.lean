module

public import OAI.NumberTheory.Langlands.Rack.Ark.ArkFlow
public import OAI.NumberTheory.Langlands.Rack.LeftEmb.ArkDim
import OAI.NumberTheory.Langlands.Rack.Shade.ArkStage
import OAI.NumberTheory.Langlands.BT.Dimmer.DimmerRestrict
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.GradingCutMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ark through a dimmer

Suppose points are transported exactly in an Ark. After dimming,
clipping and returning to the original lattice, we still have
one-sided transport with a quantified error: the gap in normalized
window units is bounded by the mean negative call of the dimmed points
at the source, divided by source width.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Rack.Ark

open Shade Filter Topology

variable {X Y Z : Type*}
  [Lattice X] [Ranked X] [BT X] [Lattice Y] [Ranked Y] [BT Y]
  [Lattice Z] [Ranked Z] [BT Z]
  {B : Shares} {η : ℝ} (T : Ark X B η)
  {j : Y → X} (hj : LeftEmb j)
  {o : Y} {p : Z} (d : BT.Dimmer o p)

include hj in
lemma with_cap {W W' : PosReal} (h : (W' : ℝ) = η * W)
    (x : B → Y) (hx : ∀ i, x i ≤ cap d W) :
    T.map (fun i => j (x i)) (j o) ≤ j (cap d W') := by
  rw [cap_shrink d (h.trans_le (mul_le_of_le_one_left W.property.le T.le)),
    hj.map_inf]
  refine le_inf ((T.mono (fun i => hj.mono (hx i)) (hj.mono (le_cap d W))).trans_eq
    (T.const _)) ?_
  rw [hj.shifts, h, ← T.shift_const]
  exact T.mono (fun i => (hj.mono ((hx i).trans (cap_le ..))).trans_eq (hj.shifts ..)) le_rfl

variable {w v : PosReal}

include hj in
lemma estimate (hd : Projects d) (h : (v : ℝ) = η * w)
    (x : B → Y) (y : Y) (hy : T.map (fun i => j (x i)) (j o) = j y)
    (R S : PosReal) (hS : (S : ℝ) = η * R) :
    gap (T.map (fun i => j (q d w (x i))) (j o)) (j (q d v y)) ≤
      η * (B.avg (fun i => gap p (d.restrict (x i))) +
        B.avg (fun i => gap o (shift (x i) R))) + gap o (shift y S) := by
  let m (z : B → Y) := T.map (fun i => j (z i)) (j o)
  have contract (z z') : gap (m z) (m z') ≤ η * B.avg (fun i => gap (z i) (z' i)) := by
    apply (T.gap_outer ..).trans
    simp only [hj.gaps, le_refl]
  have slide (z) : m (fun i => shift (z i) R) = shift (m z) S := by
    simp only [m, hj.shifts, T.shift_outer, hS]
  have moved : m (fun i => shift (x i) R) = j (shift y S) := by
    rw [slide, show m x = j y from hy, hj.shifts]
  let a := m (fun i => shift (q d w (x i)) R)
  let b := m (fun i => low d w R (x i))
  have hb : b ≤ j (cap d (v + S)) :=
    T.with_cap hj d (W := w + R)
      (by simp only [Positive.coe_add, h, hS, mul_add]) _ (fun _ => low_le_cap ..)
  have ha : j (shift o S) ≤ a := by
    rw [hj.shifts, hS, ← T.shift_const]
    apply T.mono _ le_rfl
    intro i
    rw [← hj.shifts]
    apply hj.mono
    dsimp only
    rw [shift_q]
    exact le_sup_right
  have cost : gap a b ≤ S.val * (BT.mass Y - BT.mass Z) := by
    apply (contract ..).trans
    simp only [Projects.bill, Shares.avg_const, T.total, one_mul, hS, mul_assoc, le_refl]
  -- Cancel the same cost by the target-side shifted base.
  change gap (m _) _ ≤ _
  rw [← gap_shift_shift _ _ S, ← hj.shifts, ← slide]
  have charge := hd.charge v S hj y a b ha hb
  rw [add_comm] at charge
  refine le_of_add_le_add_left (charge.trans (add_le_add cost (add_le_add ?_ le_rfl)))
  rw [← moved]
  apply (contract ..).trans
  apply mul_le_mul_of_nonneg_left _ T.pos.le
  rw [← Shares.avg_add]
  exact B.avg_mono (fun i => (hd.estimates w R (x i)).1)

lemma gap_win (o : X) (w : PosReal) (a b : BTWin o w) :
    w.val * gap a b = gap a.val.val b.val.val := by
  rw [gap, gap, mul_sub, BTWin.len_eq, BTWin.len_eq, sub_sub_sub_cancel_right]
  rfl

variable [MetricSpace Y] [BTMetric Y] [MetricSpace Z] [BTMetric Z] [CompleteSpace Z]

lemma tail (a b : Y) : Tendsto (fun t => gap a (shift b t)) atTop (𝓝 0) := by
  have lim : Tendsto (fun t => gap (chop a b t) b) atTop (𝓝 (gap b b)) :=
    (BTMetric.continuous_gap.tendsto (b, b)).comp
      ((tendsto_chop a b).prodMk_nhds tendsto_const_nhds)
  rw [gap_self] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => gap_nonneg ..) (fun t => ?_)
  rw [gap_shift_right]
  exact gap_mono_left (le_chop ..) _

lemma projects : Projects d where
  shifts := d.restrict_shift
  infs := d.restrict_inf
  contract := d.gap_restrict
  retract W u := by
    let f : BT.Frame := ⟨0, W⟩
    have e := d.restrict_make f (d.emb f.w u)
    rw [d.pull_emb] at e
    simpa only [BT.Frame.make, f, shift_zero] using e

public theorem gap_dplug [RankCC X]
    (h : (v : ℝ) = η * w)
    (x : B → Y) (y : Y) (hy : T.map (fun i => j (x i)) (j o) = j y) :
    gap ((T.flow (j o) h).map (B.vec fun i => hj.dplug d w (x i))) (hj.dplug d v y) ≤
      B.avg (fun i => gap p (d.restrict (x i))) / w := by
  apply le_of_mul_le_mul_left _ v.property
  change v.val * gap (T.win _ h _) _ ≤ _
  rw [gap_win]
  let k := B.avg (fun i => gap p (d.restrict (x i)))
  have c : v.val * (k / w) = η * (k + 0) + 0 := by
    rw [h, mul_assoc, mul_div_cancel₀ _ w.property.ne', add_zero, add_zero]
  change _ ≤ v.val * (k / w)
  rw [c]
  have lim : Tendsto (fun r => B.avg (fun i => gap o (shift (x i) r))) atTop (𝓝 0) := by
    simpa only [Shares.avg, mul_zero, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ => (tail o (x i)).const_mul (B.wt i).val)
  apply ge_of_tendsto (((lim.const_add k).const_mul η).add
    ((tail o y).comp (tendsto_id.const_mul_atTop T.pos)))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact T.estimate hj d (projects d) h x y hy ⟨r, hr⟩ ⟨η*r, mul_pos T.pos hr⟩ rfl

end OAI.NumberTheory.Langlands.Rack.Ark
