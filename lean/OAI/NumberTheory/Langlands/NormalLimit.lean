module

public import OAI.NumberTheory.Langlands.ScoreRep
public import OAI.NumberTheory.Langlands.ScoreSpace
public import Mathlib.Probability.Distributions.Gaussian.Real

import OAI.NumberTheory.Langlands.RankLimit.ScoreWeakRep
import OAI.NumberTheory.Langlands.ScoreWeak
import OAI.NumberTheory.Langlands.RankedMoments

/-! Tightness in one step (weak limit and no escaped moment). -/

@[expose] public section

namespace OAI.NumberTheory.Langlands
open _root_.MeasureTheory ProbabilityTheory Filter Topology

namespace Score2

variable {M : Type*} [CompleteLattice M] [Ranked M] [CutOK M]

def NormalLaw (x : Score2 M) : Prop :=
  x.law = gaussianReal 0 (dist x 0 ^ 2).toNNReal

lemma NormalLaw.ge_eq_gt {x : Score2 M} (h : NormalLaw x) {t : ℝ} (ht : t ≠ 0) :
    x.ge t = x.gt t := by
  symm
  rw [← rdist_eq_zero, rdist_of_le (x.gt_le_ge _), ← x.law_real_Ici, ← x.law_real_Ioi]
  rw [h]
  by_cases e : (dist x 0 ^ 2).toNNReal = 0
  · rw [e, gaussianReal_zero_var]
    rcases lt_or_gt_of_ne ht with h|h
    · simp [measureReal_def, h.le, h]
    · simp [measureReal_def, not_le_of_gt h, not_lt_of_ge h.le]
  · have := nullSingletonClass_gaussianReal (μ := 0) e
    rw [measureReal_def, measureReal_def, measure_congr Ioi_ae_eq_Ici, sub_self]

private lemma d2z (x : Score2 M) : x.pair x = dist x 0^2 :=
  x.d2_zero_sq.symm

end Score2

lemma RankLimit.exists_normal
    {I : Type*} {U : UFrame I} {L : I → Type*} {M : Type*}
    [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
    [CompleteLattice M] [Ranked M] [CutOK M]
    (R : RankLimit U L (fun _ => 1) M)
    {x : ∀ i, Score2 (L i)} (hx : ∀ i, (x i).NormalLaw)
    (hb : ∃ c, ∀ i, dist (x i) 0 ≤ c) :
    ∃ y, R.Rep x y ∧ y.NormalLaw := by
  obtain ⟨c,hc⟩ := hb
  obtain ⟨a,ha,ta⟩ := isCompact_iff_ultrafilter_le_nhds'.mp
    (isCompact_Icc (a := (0 : ℝ)) (b := c))
    (U.ultra.map fun i => dist (x i) 0)
    (Eventually.of_forall (f := U.f) fun i => ⟨dist_nonneg,hc i⟩)
  change Tendsto (fun i => dist (x i) 0) U.f (𝓝 a) at ta
  have sl : U.SL2Bounded (fun _ => 1) x := by
    refine ⟨c^2, Eventually.of_forall fun i => ?_⟩
    rw [one_mul, Score2.d2z]
    exact pow_le_pow_left₀ dist_nonneg (hc _) _
  obtain ⟨y,hy⟩ := R.exists_weakRep sl
  have ht : Tendsto (fun i => (x i).fLaw) U.f (𝓝 y.fLaw) := by
    simpa using hy.hasScore.tendsto_law
  rw [FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ] at ht
  have he : y.law = gaussianReal 0 (a^2).toNNReal := by
    apply Measure.ext_of_charFun
    funext t
    refine tendsto_nhds_unique (l := U.f) (f := fun i => charFun (x i).law t) ?_ ?_
    · simp_rw [charFun_eq_integral_innerProbChar]
      exact ht _
    · unfold Score2.NormalLaw at hx
      simp_rw [hx]
      have hg : Continuous (fun a : ℝ => charFun (gaussianReal 0 (a^2).toNNReal) t) := by
        simp_rw [charFun_gaussianReal]
        fun_prop
      exact (hg.tendsto _).comp ta
  have hm : dist y 0^2 = a^2 := by
    rw [← Score2.d2z, Score.pair_self_eq_integral, he,
      ← variance_of_integral_eq_zero, variance_fun_id_gaussianReal,
      Real.coe_toNNReal _ (sq_nonneg _)]
    · exact measurable_id.aemeasurable
    · simp
  refine ⟨y,⟨hy.hasScore, ?_⟩, by rwa [Score2.NormalLaw, hm]⟩
  simp only [one_mul, Score2.d2z, hm]
  exact ta.pow 2

end OAI.NumberTheory.Langlands
