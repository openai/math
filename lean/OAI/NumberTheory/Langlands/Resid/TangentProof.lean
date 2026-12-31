module

public import OAI.NumberTheory.Langlands.TangentAPI
import OAI.NumberTheory.Langlands.Resid.Mixed
import OAI.NumberTheory.Langlands.CAT0FirstVariation
import OAI.NumberTheory.Langlands.Tits.TitsTangent
import OAI.NumberTheory.Langlands.CAT0Ray
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Gaussian.NonnegComb

/-! First variation and Gaussianity, completing the tangent law. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.Resid

open Geometry.Langlands

open _root_.MeasureTheory _root_.Filter Set Topology ProbabilityTheory

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [MetricSpace X] [BTMetric X] [BT.Flat X]
variable {o : X} {R : Type*} [CompleteLattice R] [Ranked R] [CutOK R] (D : Resid o R)

private theorem ray_log (ξ : Tits X) {t : ℝ} (ht : 0 ≤ t) :
    (D.log (ξ.ray o t)).toScore = (D.log (ξ.ray o 1)).toScore.scale t := by
  let := BT.cat X
  rcases le_total t 1 with h | h
  · rw [← ξ.interp_one_ray o ht h, D.log_interp _ ht h]; rfl
  rw [← ξ.interp_ray_div o zero_le_one h, one_div,
    D.log_interp _ (inv_nonneg.mpr ht) (inv_le_one_of_one_le₀ h),
    Score2.toScore_scale, Score.scale_scale _ (inv_nonneg.mpr ht) ht,
    mul_inv_cancel₀ (zero_lt_one.trans_le h).ne', Score.scale_one]

private theorem pair_log (x y : X) :
    (D.log x).pair (D.log y) = pairing (geoLog o x) (geoLog o y) := by
  let := BT.cat X
  rw [pairing, dist_geoLog_zero, dist_geoLog_zero,
    tendsto_nhds_unique (tendsto_dist_geoLog ..) (D.tendsto_d2 x y)]
  rw [Score.d2_sq (D.log x).l2 (D.log y).l2, norm_log, norm_log]
  ring

private theorem mixed_criterion {μ : Measure (ℝ × ℝ)}
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      ∃ v, μ.map (fun z => a * z.1 - b * z.2) = gaussianReal 0 v) :
    IsGaussian μ := by
  let f (z : ℝ × ℝ) := (z.1, -z.2)
  have hf : Measurable f := by unfold f; fun_prop
  have hh : IsGaussian (μ.map f) := by
    refine Gaussian.of_nonneg_pair fun a b ha hb => ?_
    obtain ⟨_, e⟩ := h a b ha hb
    rw [Measure.map_map (by fun_prop) hf]
    simp only [f, Function.comp_def, mul_neg, ← sub_eq_add_neg]
    rw [e]
    infer_instance
  refine Gaussian.of_pair fun a b => ?_
  have g := Gaussian.map_pair hh a (-b)
  rw [Measure.map_map (by fun_prop) hf] at g
  simpa [f, Function.comp_def] using g

private theorem gaussian_log {S : Set X} (h : GaussianStates S) (ho : o ∈ S)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    GaussianPair ((D.log x).pairLaw (D.log y)) (dist o x ^ 2)
      (dist o y ^ 2) ((D.log x).pair (D.log y)) := by
  have f := (D.log x).realizes_fst (D.log y)
  have g := (D.log x).realizes_snd (D.log y)
  refine ⟨mixed_criterion (D.mixed h ho hx hy), ?_, ?_, ?_, ?_, rfl⟩
  · rw [← Score.law_pairGrid, ← f.mean, Score.mean, D.law_log, h.gaussian ho hx]
    simp
  · rw [← Score.law_pairGrid, ← g.mean, Score.mean, D.law_log, h.gaussian ho hy]
    simp
  · rw [← Score.law_pairGrid, ← D.norm_log x, f.pair f]
    simp_rw [sq]
  · rw [← Score.law_pairGrid, ← D.norm_log y, g.pair g]
    simp_rw [sq]

public theorem logarithm_good : D.Good where
  law := D.law_log
  mean := D.rk_score
  log_shift x a := by rw [D.log_shift]; rfl
  log_interp x _ ht ht' := by rw [D.log_interp _ ht ht']; rfl
  ray := D.ray_log
  gap_le x y := by
    rw [LogFormulas.pair_gap]
    exact D.gap_log x y
  gap_inf x y := by
    rw [LogFormulas.pair_inf, ← D.gap_log_right]
    exact gap_mono_left (le_inf (D.mono_log inf_le_left) (D.mono_log inf_le_right)) _
  gap_sup x y := by
    rw [LogFormulas.pair_sup, ← D.gap_log_left]
    exact gap_anti_right (sup_le (D.mono_log le_sup_left) (D.mono_log le_sup_right)) _
  d2_le := D.d2_log
  rk_image_le := D.image_lower
  gap_lim x y := by
    rw [LogFormulas.pair_gap]
    exact D.tendsto_gap x y
  d2_lim := D.tendsto_d2
  first_variation x y := by
    let := BT.cat X
    rw [pair_log, neg_mul, ← mul_neg]
    refine ((first_variation o x y).const_mul 2).congr fun t => ?_
    rw [← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  busemann x ξ := by
    let := BT.cat X
    rw [Score.pair_comm, pair_log]
    exact ξ.variation o x
  tpair ξ η := by
    let := BT.cat X
    rw [Tits.tpair_eq, pair_log]; rfl
  gaussianPair := D.gaussian_log

end OAI.NumberTheory.Langlands.Resid
