module

public import Mathlib.Analysis.Convex.Continuous
public import OAI.NumberTheory.RankCircuits.Aero.Ticket

/-! # Local barrier principle -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


/-- Local convexity on a neighborhood suffices to go below a chord. -/
lemma below_chord {f : ℝ → ℝ}
    (h : ∀ s ∈ Set.Icc 0 1, ∃ U, IsOpen U ∧ s ∈ U ∧ ConvexOn ℝ U f)
    {t} (ht : t ∈ Set.Icc 0 1) :
    f t ≤ (1-t) * f 0 + t * f 1 := by
  have cont : ContinuousOn f (Set.Icc 0 1) := by
    intro s hs
    obtain ⟨U,o,m,c⟩ := h s hs
    exact ((c.continuousOn o).continuousAt (o.mem_nhds m)).continuousWithinAt
  let g s := f s - ((1-s) * f 0 + s * f 1)
  apply sub_nonpos.mp
  change g t ≤ 0
  by_contra! ht'
  let k s := g s + (g t)*s*(s-1)
  have cn : ContinuousOn k (Set.Icc 0 1) := by unfold k g; fun_prop
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨t,ht⟩ cn
  have pos : 0 < k u := lt_of_lt_of_le (by
    change 0 < k t
    rw [show k t = g t*((t-1/2)^2+3/4) by unfold k;ring]
    positivity) (hm ht)
  have iu : 0 < u := lt_of_le_of_ne hu.1 (by rintro rfl; simp [k,g] at pos)
  have ju : u < 1 := lt_of_le_of_ne hu.2 (by rintro rfl; simp [k,g] at pos)


  obtain ⟨U,o,m,c⟩ := h u hu
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (o.mem_nhds m) (Icc_mem_nhds iu ju))
  let d := r/2
  have hd : 0 < d := by positivity
  have hp := sub (show u+d ∈ Metric.ball u r by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; unfold d;constructor <;> linarith)
  have hq := sub (show u-d ∈ Metric.ball u r by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; unfold d;constructor <;> linarith)
  have hcv := c.2 hp.1 hq.1 (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, show 1/2*(u+d) + 1/2*(u-d) = u by ring] at hcv
  have gd := mul_pos ht' (sq_pos_of_pos hd)
  have gp := hm hp.2
  have gq := hm hq.2
  unfold k g at gp gq; unfold g at gd
  simp only [Set.mem_ofPred_eq] at gp gq
  linarith only [gp,gq,hcv,gd]
