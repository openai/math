module

public import OAI.NumberTheory.Langlands.PrismChart
public import OAI.NumberTheory.Langlands.IsSolar
import OAI.NumberTheory.Langlands.IsSolarOps
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Specialization from a space of scores

Given a prism in an interval-complete BT space, and specializing
from any BT space charted by scores:

* radial laws agree;
* specialization contracts gaps (in particular d₂);
* if the target is complete we can specialize every score from
  this chart, getting a solar map.

The key application takes the chart to be the identity on Score2.
-/

public section

namespace OAI.NumberTheory.Langlands.IsScoreChart

open Filter Topology

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  {X Y : Type*} [Lattice X] [Ranked X] [BT X] [Lattice Y] [Ranked Y] [BT Y]
  {o x x' : X} {e : X → Score L} (h : IsScoreChart o e)
  {p y y' : Y} {R : Prism L p}
include h

private lemma bounded (hx : IsScalarBound o x) : (e x).Bounded := by
  obtain ⟨t, h₀, h₁⟩ := hx
  refine ⟨-t, t, ?_, ?_⟩
  · rw [← h.map_scalar, h.le_iff]
    exact h₀
  · rw [← h.map_scalar, h.le_iff]
    exact h₁

private lemma chop_map (x : X) (t : ℝ) :
    e (chop o x t) = e x ⊓ .constant t ⊔ .constant (-t) := by
  rw [chop, h.map_sup, h.map_inf, h.map_scalar, h.map_scalar]

section RankCC
variable [RankCC Y]

private lemma gap_le_bounded
    (hy : R.Sends (e x) y) (hy' : R.Sends (e x') y')
    (hx : IsScalarBound o x) (hx' : IsScalarBound o x') :
    gap y y' ≤ gap x x' := by
  have hz := R.sends_bounded (h.bounded (hx.sup hx'))
  have hr := rk_mono (sup_le (hy.mono hz (h.le_iff.mpr le_sup_left))
    (hy'.mono hz (h.le_iff.mpr le_sup_right)))
  rw [gap_eq, gap_eq]
  linarith [hy'.sandwich.rk_radial (h.sandwich x'),
    hz.sandwich.rk_radial (h.sandwich (x ⊔ x'))]

lemma gap_le (hy : R.Sends (e x) y) (hy' : R.Sends (e x') y') :
    gap y y' ≤ gap x x' := by
  let := BT.metricSpace X
  let := BT.metricSpace Y
  have A : Tendsto (fun t => gap (chop p y t) (chop p y' t)) atTop (𝓝 (gap y y')) :=
    BTMetric.continuous_gap.continuousAt.tendsto.comp
      ((tendsto_chop ..).prodMk_nhds (tendsto_chop ..))
  have B : Tendsto (fun t => gap (chop o x t) (chop o x' t)) atTop (𝓝 (gap x x')) :=
    BTMetric.continuous_gap.continuousAt.tendsto.comp
      ((tendsto_chop ..).prodMk_nhds (tendsto_chop ..))
  refine le_of_tendsto_of_tendsto' A B fun t => h.gap_le_bounded (R := R) ?_ ?_
    (isScalarBound_chop ..) (isScalarBound_chop ..)
  · rw [h.chop_map]
    exact (hy.inf_constant t).sup_constant _
  · rw [h.chop_map]
    exact (hy'.inf_constant t).sup_constant _

lemma d₂_le (hy : R.Sends (e x) y) (hy' : R.Sends (e x') y') :
    d₂ y y' ≤ d₂ x x' := by
  apply d₂_le_of_mixed
  · intro t
    apply h.gap_le hy
    rw [h.map_shift]
    exact hy'.addConst t
  · intro t
    apply h.gap_le hy'
    rw [h.map_shift]
    exact hy.addConst t

end RankCC

private lemma eventually_chop (x : X) (s : ℝ) :
    ∀ᶠ t in atTop,
      (e (chop o x t)).ge s = (e x).ge s ∧ (e (chop o x t)).gt s = (e x).gt s := by
  filter_upwards [eventually_gt_atTop s, eventually_gt_atTop (-s)] with t ht ht'
  have k := neg_lt.mp ht'
  rw [h.chop_map]
  simp [ht, ht.le, k.not_ge, not_lt_of_ge k.le]

variable [MetricSpace Y] [BTMetric Y] [CompleteSpace Y]

lemma sends (R : Prism L p) (x : X) :
    R.Sends (e x) (R.send (e x)) := by
  let := BT.metricSpace X
  have := BTMetric.rankCC Y
  have := BTMetric.orderClosedTopology Y
  have := BTMetric.topologicalLattice Y
  let y t := R.send (e (chop o x t))
  have hy t : R.Sends (e (chop o x t)) (y t) :=
    R.sends_bounded (h.bounded (isScalarBound_chop ..))
  obtain ⟨z, hz⟩ : ∃ z, Tendsto y atTop (𝓝 z) := by
    refine cauchy_iff_exists_le_nhds.mp (cauchy_map_iff.mpr ⟨inferInstance,
      tendsto_uniformity_iff_dist_tendsto_zero.mpr ?_⟩)
    have l := ((tendsto_chop o x).comp (tendsto_fst (g := atTop (α := ℝ)))).dist
      ((tendsto_chop o x).comp tendsto_snd)
    rw [dist_self] at l
    refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) l
    rw [dist_eq_d₂, dist_eq_d₂]
    exact h.d₂_le (hy _) (hy _)
  have hz' : R.Sends (e x) z := by
    apply Prism.Sandwich.sends
    constructor
    · intro s t hst
      refine ge_of_tendsto (hz.sup_nhds tendsto_const_nhds) ?_
      filter_upwards [h.eventually_chop x t] with u hu
      rw [← hu.1]
      exact (hy u).strip_le ..
    · intro s t hst
      refine le_of_tendsto
        ((hz.sup_nhds tendsto_const_nhds).inf_nhds tendsto_const_nhds) ?_
      filter_upwards [h.eventually_chop x s] with u hu
      rw [← hu.2]
      exact (hy u).clip_le hst.le
  rw [hz'.send_eq]
  exact hz'

lemma isSolar (R : Prism L p) : IsSolar o p (fun x => R.send (e x)) where
  norm x := by
    have := BTMetric.rankCC Y
    exact (h.sends R x).sandwich.d₂_radial (h.sandwich x)
  map_shift x t := by
    rw [h.map_shift]
    exact ((h.sends R x).addConst t).send_eq
  monotone _ _ hxx' := (h.sends R _).mono (h.sends R _) (h.le_iff.mpr hxx')

end OAI.NumberTheory.Langlands.IsScoreChart
