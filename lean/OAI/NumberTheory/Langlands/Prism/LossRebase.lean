module

public import OAI.NumberTheory.Langlands.Prism.LossStep
public import OAI.NumberTheory.Langlands.Prism.PrismRebaseProof
public import OAI.NumberTheory.Langlands.PairInd
import OAI.NumberTheory.Langlands.Prism.PrismLayer
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Rebasing addition loss

Pair excess is the supremum of a combination of four
indicator charges, so transforms under rebasing by exactly
that combination at the new basepoint with sign reversed.
Hence the loss transformation law, walking from the bottom.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Prism

open Filter Topology

variable {X : Type*} [Lattice X] [Ranked X] [BT X]
    {L : Type*} [CompleteLattice L] [Ranked L] {o p q : X}

variable (R : Prism L o)

/-- Charge of an indicator. -/
def toll (z : X) (u : L) := R.J (.ind u) z

/-- Gain combination testing pair excess. -/
def gain (z : X) (u v : L) :=
  R.toll z u + R.toll z v - R.toll z (u ⊔ v) - R.toll z (u ⊓ v)

lemma strip_meet_sub {a b : ℝ} (h : a < b) (u v : L) :
    rk (R.strip a b u ⊓ R.strip a b v) - rk (R.strip a b (u ⊓ v)) =
      R.overlap ⟨b - a, sub_pos.mpr h⟩ u v := by
  rw [strip_of_pos R h, strip_of_pos R h, strip_of_pos R h, ← shift_inf,
    rk_shift, rk_shift, add_sub_add_right_eq_sub, overlap, mul_sub]
  let w : PosReal := ⟨b-a,sub_pos.mpr h⟩
  rw [← R.rk_rect w (u ⊓ v), BTWin.len_eq, BTWin.len_eq, sub_sub_sub_cancel_right]
  rfl

variable [CutOK L]

lemma gain_le_window [RankCC X] {a b : ℝ} (h : a < b) {z : X}
    (ha : shift o a ≤ z) (hb : z ≤ shift o b) (u v : L) :
    R.gain z u v ≤ R.overlap ⟨b-a,sub_pos.mpr h⟩ u v := by
  rw [← R.strip_meet_sub h]
  simp only [gain,toll,R.J_ind h.le ha hb]
  exact R.fee_angle_le ..

lemma gain_meet [RankCC X] (w : PosReal) (u v : L) :
    R.gain (R.strip 0 w u ⊓ R.strip 0 w v) u v = R.overlap w u v := by
  have ha := le_inf (R.le_strip 0 w u) (R.le_strip 0 w v)
  have hb := (inf_le_left (b := R.strip 0 w v)).trans (R.strip_le w.prop.le u)
  simp only [gain,toll,R.J_ind w.prop.le ha hb]
  rw [R.fee_angle_eq, R.strip_meet_sub w.prop]
  simp

variable [MetricSpace X] [BTMetric X] [CompleteSpace X]
attribute [local instance] BTMetric.rankCC

lemma continuous_toll (u : L) : Continuous (fun z => R.toll z u) :=
  R.continuous_J_right (Score.bounded_ind u).l2

lemma continuous_gain (u v : L) : Continuous (fun z => R.gain z u v) :=
  (((R.continuous_toll u).add (R.continuous_toll v)).sub
    (R.continuous_toll _)).sub (R.continuous_toll _)

lemma gain_bound_iff (u v : L) (c : ℝ) :
    (∀ z, R.gain z u v ≤ c) ↔ ∀ w, R.overlap w u v ≤ c := by
  constructor
  · intro h w
    simpa only [gain_meet] using h (R.strip 0 w u ⊓ R.strip 0 w v)
  intro h z
  apply le_of_tendsto (((R.continuous_gain u v).tendsto z).comp (tendsto_chop o z))
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact (R.gain_le_window (neg_lt_self ht) (le_chop ..) (chop_le _ _ ht.le) u v).trans (h _)

@[simp] lemma toll_bot (z : X) : R.toll z ⊥ = 0 := by
  apply tendsto_nhds_unique (((R.continuous_toll ⊥).tendsto z).comp (tendsto_chop o z))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [Function.comp_apply,toll,
    R.J_ind (neg_lt_self ht).le (le_chop ..) (chop_le _ _ ht.le), R.fee_bot (le_chop ..)]

@[simp] lemma toll_self (u : L) : R.toll o u = 0 := by
  simpa [toll] using R.rebases_self.J (Score.bounded_ind u).l2 o

@[simp] lemma gain_self (u v : L) : R.gain o u v = 0 := by simp [gain]

variable {R} {u v : L}

lemma Acute.gain_le (hu : R.Acute u v) (z : X) : R.gain z u v ≤ R.excess u v :=
  (R.gain_bound_iff ..).mpr hu.overlap_le z

namespace Rebases

open Combinatorics.Langlands Langlands

variable {S : Prism L p}

lemma toll (h : R.Rebases S) (z : X) (u : L) : S.toll z u = R.toll z u - R.toll p u :=
  h.J (Score.bounded_ind u).l2 z

lemma gain (h : R.Rebases S) (z : X) (u v : L) :
    S.gain z u v = R.gain z u v - R.gain p u v := by
  simp only [Prism.gain, h.toll]
  ring

lemma overlap_le (h : R.Rebases S) (hu : R.Acute u v) (w : PosReal) :
    S.overlap w u v ≤ R.excess u v - R.gain p u v := by
  rw [← S.gain_meet, h.gain]
  exact sub_le_sub_right (hu.gain_le _) _

lemma acute (h : R.Rebases S) (hu : R.Acute u v) : S.Acute u v :=
  acute_of_bound (h.overlap_le hu)

lemma excess (h : R.Rebases S) (hu : R.Acute u v) :
    S.excess u v = R.excess u v - R.gain p u v := by
  refine le_antisymm (excess_le (h.overlap_le hu)) ?_
  have hg := excess_le (h.symm.overlap_le (h.acute hu))
  rw [h.gain,gain_self] at hg
  linarith only [hg]

variable [RankCC X] {ι : Type*} {x : ι → L}

lemma proper [Finite ι] (h : R.Rebases S) (hx : R.Proper x) : S.Proper x := by
  refine Bump.walk bot_le _ S.proper_bot ?_
  intro i a b _ hb hc _ _ _ ih
  have h' := hx.mono (hb.right bot_le)
  exact ⟨h'.indep, ih.finiteLoss.next_bump hc (h.acute (h'.acute_bump hc))⟩

lemma loss [Fintype ι] (h : R.Rebases S) (hx : R.Proper x) :
    S.loss x = R.loss x + R.toll p (⨆ i, x i) - ∑ i, R.toll p (x i) := by
  refine Bump.walk bot_le (fun x =>
      S.loss x = R.loss x + R.toll p (⨆ i, x i) - ∑ i, R.toll p (x i))
    (by simp) ?_
  intro i a b _ hb hc _ _ _ ih
  have h' := hx.mono (hb.right bot_le)
  have hg := (h.proper h').loss_bump hc
  rw [ih,h.excess (h'.acute_bump hc), ← h'.loss_bump hc,
    Prism.gain, hc.join, h'.indep.meet_single hc.le] at hg
  have he : ∑ j, R.toll p (b j) - ∑ j, R.toll p (a j) =
      R.toll p (b i) - R.toll p (a i) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    intro j _ hj
    rw [hc.eq hj,sub_self]
  linarith only [he,hg]

end Rebases

end OAI.NumberTheory.Langlands.Prism
