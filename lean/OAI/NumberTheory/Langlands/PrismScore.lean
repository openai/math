module

public import OAI.NumberTheory.Langlands.IsScoreChart.PrismSpecialize
public import OAI.NumberTheory.Langlands.Score2.ScoreBT
import OAI.NumberTheory.Langlands.RankedMoments
import Mathlib.MeasureTheory.Function.L2Space
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.Probability.Langlands.Call

/-!
# Specializing square integrable scores
-/

public section

namespace OAI.NumberTheory.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

theorem Score2.isScoreChart :
    IsScoreChart (0 : Score2 L) Score2.toScore where
  le_iff := Iff.rfl
  map_base := rfl
  map_shift x t := by rw [x.shift_eq]; rfl
  map_sup _ _ := rfl
  map_inf _ _ := rfl
  mass := mass_eq
  mean x := by simp [rk_eq]
  covers w u := ⟨(ind u).scale w, rfl⟩

namespace Prism

open Geometry.Langlands Probability.Langlands

variable {X : Type*} [Lattice X] [Ranked X] [BT X]
  {o : X} {R : Prism L o} {F G : Score L}

section

variable [RankCC X] {x y : X}

open _root_.MeasureTheory

theorem Sends.displacement (hx : R.Sends F x) :
    displacement o x = F.law := by
  apply (callSecants_callPayoff (integrable_displacement o x)).measure_unique
  intro a b h
  rw [Score.law_real_Ioi, Score.law_real_Ioi, callPayoff_displacement,
    callPayoff_displacement]
  constructor
  · linarith only [hx.sandwich.drop_upper h]
  · have k := rk_mono (F.gt_le_ge b)
    linarith only [mul_le_mul_of_nonneg_left k (sub_nonneg.mpr h.le), hx.drop_lower h.le]

lemma Sends.l2 (hx : R.Sends F x) : F.L2 := by
  unfold Score.L2
  rw [← hx.displacement]
  exact (memLp_displacement o x).integrable_sq

lemma Sends.rk_sub (hx : R.Sends F x) :
    rk x - rk o = F.mean :=
  (hx.sandwich.rk_radial (Score2.isScoreChart.sandwich ⟨F,hx.l2⟩)).trans
    (Score2.isScoreChart.mean _).symm

lemma Sends.d₂_base (hx : R.Sends F x) :
    d₂ x o = F.d2 0 := by
  rw [hx.sandwich.d₂_radial (Score2.isScoreChart.sandwich ⟨F,hx.l2⟩), ← dist_eq_d₂]
  rfl

lemma Sends.d₂_le (hx : R.Sends F x) (hy : R.Sends G y) :
    d₂ x y ≤ F.d2 G := by
  change d₂ x y ≤ dist (⟨F,hx.l2⟩ : Score2 L) ⟨G,hy.l2⟩
  rw [dist_eq_d₂]
  exact Score2.isScoreChart.d₂_le hx hy

lemma Sends.gap_le (hx : R.Sends F x) (hy : R.Sends G y) :
    gap x y ≤ gap (⟨F,hx.l2⟩ : Score2 L) ⟨G,hy.l2⟩ :=
  Score2.isScoreChart.gap_le hx hy

end

variable [MetricSpace X] [BTMetric X] [CompleteSpace X] (R)

theorem sends (hf : F.L2) : R.Sends F (R.send F) :=
  Score2.isScoreChart.sends R ⟨F,hf⟩

theorem isSolar : IsSolar (0 : Score2 L) o (fun F => R.send F.toScore) :=
  Score2.isScoreChart.isSolar R

end OAI.NumberTheory.Langlands.Prism
