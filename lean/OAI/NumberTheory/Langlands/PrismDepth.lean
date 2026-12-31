module

import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.BTBasic
public import OAI.NumberTheory.Langlands.PrismSandwich
public import OAI.NumberTheory.Langlands.GradingVertical
public import OAI.NumberTheory.Langlands.Score2.ScoreBT
import OAI.NumberTheory.Langlands.Score.GapIntegral
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.CAT0Sector
public import OAI.NumberTheory.Langlands.BTEnergy

/-!
# Solar images seen through depth windows

In the aperture window give each unit layer the score of minus its
depth. Adding this ramp to the rectangle-view of a score yields the
scan of its solar image. This is Paper 9 sw-slopes comparison of
window depths, first step.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [RankCC X]

namespace BTWin

variable (o : X) (w : PosReal)

/-- Score of minus depth in a scalar window. -/
def depth : Score2 (BTWin o w) :=
  (((system o).vertical w).scale w).addConst (-w.val / 2)

theorem ge_depth (t : ℝ) : (depth o w).ge t = pref o w (-t) := by
  unfold depth
  rw [Score2.toScore_addConst, Score.ge_addConst, Score2.toScore_scale,
    Score.ge_scale _ w.property, GradeSys.ge_vertical]
  rw [show (1/2 - (t - -w.val / 2) / w.val) * w.val = -t by field_simp [w.property.ne']; ring]

end BTWin

namespace Prism.Sends

open BTWin

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  {o x : X} {R : Prism L o} {F : Score L} {w : PosReal} {V : Score2 (BTWin o w)}
  (hx : R.Sends F x) (hv : ∀ t, V.ge t = R.rect w (F.ge t))
include hx hv

private theorem low (s : ℝ) :
    clip o w (shift x (-s)) ≤ (V + depth o w).ge s := by
  rw [Score.ge_eq_iInf_gt]
  refine le_iInf₂ fun t ht => ?_
  have hub := ((hx.addConst (-s)).inf_constant w) 0
  rw [shift_zero] at hub
  apply BTWin.le_def.mpr
  rw [val_val_clip]
  apply hub.2
  rintro _ ⟨d,rfl⟩
  dsimp only
  have hs := ((V + depth o w).gt t).val.lower
  rcases le_or_gt d 0 with h|h
  · rw [R.strip_le_case h, shift_zero]; exact hs
  rw [Score.ge_inf, Score.ge_addConst, Score.ge_constant]
  split
  · rename_i h'
    have k : V.ge (d - -s) ⊓ (depth o w).ge (-d) ≤ (V + depth o w).gt t := by
      rw [Score2.toScore_add, Score.gt_add]
      exact le_iSup₂_of_le (d - -s,-d) (by dsimp; linarith) le_rfl
    replace k := BTWin.le_def.mp k
    rw [hv, ge_depth, neg_neg, Weight.val_inf, RankIcc.val_inf, val_val_pref _ h.le h',
      ← R.strip_zero, R.inf_strip_right h.le h'] at k
    rwa [inf_top_eq]
  · rw [inf_bot_eq, R.strip_bot, shift_zero]; exact hs

private theorem high (t : ℝ) :
    (V + depth o w).gt t ≤ clip o w (shift x (-t)) := by
  rw [Score2.toScore_add, Score.gt_add]
  apply iSup₂_le
  rintro ⟨a,d⟩ (h : t < a+d)
  rw [ge_depth]
  rcases le_or_gt (-d) 0 with hd|hd
  · have e : pref o w (-d) = ⊥ :=
      (system o).pref_of_nonpos hd
    exact inf_le_of_right_le (e.trans_le bot_le)
  let c := min (-d) w.val
  have hc : 0 ≤ c := le_min hd.le w.property.le
  have hw := (show c ≤ w.val from min_le_right ..)
  have ha : c - -t ≤ a := by dsimp [c]; linarith [min_le_left (-d) w.val]
  have e : pref o w (-d) = pref o w c := by
    rcases le_total (-d) w.val with k|k
    · rw [show c = -d from min_eq_left k]
    · rw [show c = w.val from min_eq_right k]
      exact ((system o).pref_of_ge k).trans ((system o).pref_full w).symm
  refine (inf_le_inf (V.ge_antitone ha) e.le).trans ?_
  rw [BTWin.le_def, hv, Weight.val_inf, RankIcc.val_inf, val_val_pref _ hc hw,
    ← R.strip_zero, R.inf_strip_right hc hw, val_val_clip]
  have k := ((hx.addConst (-t)).inf_constant w).strip_le 0 c
  simpa only [Score.ge_inf, Score.ge_constant, ite_eq_left hw,
    inf_top_eq, Score.ge_addConst, shift_zero] using k

open _root_.Filter Topology

/-- Reading the solar image in a window by adding common slope. -/
theorem ge_add_depth (t : ℝ) :
    (V + depth o w).ge t = clip o w (shift x (-t)) := by
  refine le_antisymm (BTWin.le_def.mpr ?_) (hx.low hv t)
  let z := ((V + depth o w).ge t).val.val
  let y := (clip o w (shift x (-t))).val.val
  have k : ∀ᶠ s in 𝓝[>] (0 : ℝ), gap z (shift y s) = 0 := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [gap_eq_zero]
    refine (BTWin.le_def.mp (((V + depth o w).ge_le_gt (sub_lt_self t hs)).trans
      (hx.high hv (t-s)))).trans ?_
    unfold y
    rw [val_val_clip, val_val_clip, shift_sup, shift_inf, shift_shift, neg_sub, sub_eq_add_neg,
      add_comm s (-t)]
    exact sup_le_sup (inf_le_inf le_rfl (le_shift _ hs.le)) (le_shift _ hs.le)
  have := tendsto_nhds_unique ((continuous_gap_shift z y).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds) (tendsto_const_nhds.congr' (EventuallyEq.symm k))
  rw [shift_zero, gap_eq_zero] at this
  exact this

end Prism.Sends

end OAI.NumberTheory.Langlands

/-!
## Depth comparison

Lower bound of Paper 9 sw-slopes comparison of window depths, with
sharp multiplicative error.
-/

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Set

private theorem gap_integral {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    (F G : Score2 L) (s : ℝ) :
    (∫ t : ℝ, gap (F.ge (t+s)) (G.ge t)) = gap F (shift G s) := by
  rw [Score.integral_gap_ge, Score.callPayoff_diffLaw F.l2.l1 G.l2.l1, gap_eq]; rfl

variable {X : Type*} [Lattice X] [Ranked X] [BT X] {o x y : X} {w : PosReal}

namespace BTWin

theorem mul_gap (p q : BTWin o w) : w.val * gap p q = gap p.val.val q.val.val := by
  rw [gap, mul_sub, len_eq, len_eq, gap, sub_sub_sub_cancel_right]
  rfl

theorem gap_le_clip (hx : x ≤ shift o w) (hy : o ≤ y) :
    gap x y ≤ w.val * gap (clip o w x) (clip o w y) := by
  rw [mul_gap, val_val_clip, val_val_clip, inf_eq_left.mpr hx]
  refine (gap_mono_left le_sup_left y).trans (gap_anti_right (sup_le inf_le_left hy) _)

variable [RankCC X] {P Q : Score2 (BTWin o w)}
  (hp : ∀ t, P.ge t = clip o w (shift x (-t)))
  (hq : ∀ t, Q.ge t = clip o w (shift y (-t))) {a b : ℝ}
include hp hq

theorem gap_le_scan (hx : x ≤ shift o b) (hy : shift o a ≤ y) {s} (hs : 0 ≤ s) :
    (w.val - (b-a)) * gap x (shift y s) ≤ w.val * gap P (shift Q s) := by
  let I := Ioc (b - w.val) a
  have k : Integrable (I.indicator (fun _ => gap x (shift y s))) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
  rw [← gap_integral, ← integral_const_mul]
  refine le_trans ?_ (integral_mono k ((Score.integrable_gap_ge P.l2.l1 Q.l2.l1 s).const_mul _) ?_)
  · unfold I
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_real_Ioc,
      smul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((le_of_eq (by ring)).trans (le_max_left ..)) (gap_nonneg ..)
  · intro t
    by_cases ht : t ∈ I
    · rw [indicator_of_mem ht]
      change gap x (shift y s) ≤ _ * gap _ _
      rw [hp, hq, ← gap_shift_shift x (shift y s) (-(t+s)), shift_shift,
        show s + -(t+s) = -t by ring]
      refine gap_le_clip ((shift_mono hx le_rfl).trans ?_) ?_
      · rw [shift_shift]
        exact shift_mono le_rfl (by linarith [ht.1])
      · rw [le_shift_iff, neg_neg]
        exact (shift_mono le_rfl ht.2).trans hy
    · rw [indicator_of_notMem ht]
      exact mul_nonneg w.property.le (gap_nonneg ..)

theorem sqGap_le_scan (hx : x ≤ shift o b) (hy : shift o a ≤ y) :
    (w.val - (b-a)) * sqGap x y ≤ w.val * sqGap P Q := by
  rw [sqGap, sqGap, mul_left_comm, mul_left_comm w.val 2]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_mono_ae ((integrableOn_gap_shift ..).const_mul _)
    ((integrableOn_gap_shift ..).const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  exact gap_le_scan hp hq hx hy hs.le

theorem dist_le_scan (hx : x ∈ Icc (shift o a) (shift o b)) (hy : y ∈ Icc (shift o a) (shift o b)) :
    (w.val - (b-a)) * d₂ x y ^ 2 ≤ w.val * dist P Q ^ 2 := by
  rw [dist_eq_d₂, d₂_sq, d₂_sq, mul_add, mul_add]
  exact add_le_add (sqGap_le_scan hp hq hx.2 hy.1) (sqGap_le_scan hq hp hy.2 hx.1)

end BTWin

namespace Prism.Sends

variable [RankCC X] {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  {R : Prism L o} {F G : Score L} {V Z : Score2 (BTWin o w)}

/-- Solar distance controlled by the distance of views in a wide aperture. -/
theorem dist_le_window (hx : R.Sends F x) (hy : R.Sends G y)
    (hv : ∀ t, V.ge t = R.rect w (F.ge t)) (hz : ∀ t, Z.ge t = R.rect w (G.ge t))
    {a b} (hf : F.InRange a b) (hg : G.InRange a b) :
    (w.val - (b-a)) * d₂ x y ^ 2 ≤ w.val * dist V Z ^ 2 := by
  refine (BTWin.dist_le_scan (hx.ge_add_depth hv) (hy.ge_add_depth hz)
    (hx.bounds hf) (hy.bounds hg)).trans ?_
  apply mul_le_mul_of_nonneg_left _ w.property.le
  apply pow_le_pow_left₀ dist_nonneg
  simpa only [dist_self, add_zero, Score2.coneAdd_eq] using
    dist_coneAdd_le V (BTWin.depth o w) Z (BTWin.depth o w)

end Prism.Sends

end OAI.NumberTheory.Langlands
