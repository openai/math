module

public import OAI.NumberTheory.Langlands.Score.ScoreBounds
public import OAI.NumberTheory.Langlands.ScoreSpace
import OAI.NumberTheory.Langlands.RankedMoments
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Scalar Lipschitz maps and clipping scores
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

namespace OAI.NumberTheory.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

namespace Score

variable {F G : Score L} {φ : ℝ → ℝ} {K : NNReal}

private theorem memLp_lipschitz (hl : LipschitzWith K φ) {p : ENNReal}
    {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp id p μ) :
    MemLp φ p μ := by
  have h' := (hl.sub (LipschitzWith.const (φ 0))).comp_memLp (by simp) h
  change MemLp (fun x => φ x - φ 0) p μ at h'
  have : MemLp (fun x => φ x - φ 0 + φ 0) p μ := h'.add (memLp_const (φ 0))
  simpa using this

theorem L1.map_lipschitz (hf : F.L1) (hm : Monotone φ) (hl : LipschitzWith K φ) :
    (F.map φ hm).L1 :=
  (F.realizes.map φ hm).l1_iff.mpr (memLp_one_iff_integrable.mp (memLp_lipschitz hl
    (memLp_one_iff_integrable.mpr (F.realizes.integrable hf))))

theorem L2.map_lipschitz (hf : F.L2) (hm : Monotone φ) (hl : LipschitzWith K φ) :
    (F.map φ hm).L2 :=
  (F.realizes.map φ hm).l2_iff_memLp.mpr (memLp_lipschitz hl (F.realizes.memLp hf))

theorem d1_map_le (hf : F.L1) (hg : G.L1) (hm : Monotone φ) (hl : LipschitzWith K φ) :
    (F.map φ hm).d1 (G.map φ hm) ≤ K * F.d1 G := by
  have rf := F.realizes_fst G
  have rg := F.realizes_snd G
  have i := ((rf.integrable hf).sub (rg.integrable hg)).abs
  rw [(rf.map φ hm).d1 (rg.map φ hm), rf.d1 rg, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (i.const_mul _)
    (.of_forall fun p => ?_)
  exact hl.dist_le_mul _ _

theorem d2_map_le (hf : F.L2) (hg : G.L2) (hm : Monotone φ) (hl : LipschitzWith K φ) :
    (F.map φ hm).d2 (G.map φ hm) ≤ K * F.d2 G := by
  have rf := F.realizes_fst G
  have rg := F.realizes_snd G
  have i := ((rf.memLp hf).sub (rg.memLp hg)).integrable_sq
  rw [(rf.map φ hm).d2 (rg.map φ hm), rf.d2 rg, ← Real.sqrt_sq K.coe_nonneg,
    ← Real.sqrt_mul (sq_nonneg _), ← integral_const_mul]
  refine Real.sqrt_le_sqrt (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (i.const_mul _) (.of_forall fun p => ?_))
  change (φ p.1 - φ p.2)^2 ≤ (K : ℝ)^2 * (p.1 - p.2)^2
  rw [← mul_pow, sq_le_sq, abs_mul, abs_of_nonneg K.coe_nonneg]
  exact hl.dist_le_mul _ _

private theorem clip_lipschitz (a b : ℝ) : LipschitzWith 1 fun x => max (min x b) a := by
  exact (LipschitzWith.id.min_const b).max_const a

theorem clip_eq_map (F : Score L) (a b : ℝ) :
    F.clip a b = F.map (fun x => max (min x b) a)
      (fun _ _ h => max_le_max (min_le_min h le_rfl) le_rfl) := by
  have rf := (F.realizes.inf (F.grid.realizes_constant b)).sup (F.grid.realizes_constant a)
  exact (rf.eq_iff (F.realizes.map _ _)).mpr (.of_forall fun _ => rfl)

theorem d1_clip_le (hf : F.L1) (hg : G.L1) (a b : ℝ) :
    (F.clip a b).d1 (G.clip a b) ≤ F.d1 G := by
  rw [clip_eq_map, clip_eq_map]
  exact (d1_map_le hf hg _ (clip_lipschitz a b)).trans_eq (by simp)

theorem d2_clip_le (hf : F.L2) (hg : G.L2) (a b : ℝ) :
    (F.clip a b).d2 (G.clip a b) ≤ F.d2 G := by
  rw [clip_eq_map, clip_eq_map]
  exact (d2_map_le hf hg _ (clip_lipschitz a b)).trans_eq (by simp)

theorem d2_clip_eq (F : Score L) (a b : ℝ) :
    (F.clip a b).d2 F = √(∫ x, (max (min x b) a - x)^2 ∂F.law) := by
  erw [clip_eq_map, (F.realizes.map _ _).d2 F.realizes]
  rfl


theorem tendsto_d2_clip (hf : F.L2) {ι : Type*} {a b : ι → ℝ} {l : Filter ι}
    [l.IsCountablyGenerated] (ha : Tendsto a l atBot) (hb : Tendsto b l atTop) :
    Tendsto (fun i => (F.clip (a i) (b i)).d2 F) l (𝓝 0) := by
  rw [← show √(∫ _x : ℝ, (0 : ℝ) ∂F.law) = 0 by simp]
  simp_rw [d2_clip_eq]
  refine (tendsto_integral_filter_of_dominated_convergence (fun x => x^2)
    (.of_forall fun i => by fun_prop) ?_ hf (.of_forall fun x => ?_)).sqrt
  · filter_upwards [ha.eventually (eventually_le_atBot 0),
      hb.eventually (eventually_ge_atTop 0)] with i ai bi
    refine .of_forall fun x => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_sq]
    grind
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [ha.eventually (eventually_le_atBot x),
      hb.eventually (eventually_ge_atTop x)] with i ai bi
    rw [min_eq_left bi, max_eq_left ai, sub_self, zero_pow two_ne_zero]

end Score

namespace Score2

variable (F G : Score2 L) (a b : ℝ)

def clip := (F ⊓ constant b) ⊔ constant a

@[simp] theorem toScore_clip : (F.clip a b).toScore = F.toScore.clip a b := rfl

theorem dist_clip_clip_le : dist (F.clip a b) (G.clip a b) ≤ dist F G :=
  Score.d2_clip_le F.l2 G.l2 a b

theorem continuous_clip : Continuous (fun F : Score2 L => F.clip a b) :=
  (LipschitzWith.of_dist_le_mul (K := 1) (fun F G => by
    simpa using dist_clip_clip_le F G a b)).continuous

theorem tendsto_clip {ι : Type*} {u v : ι → ℝ} {l : Filter ι}
    [l.IsCountablyGenerated] (hu : Tendsto u l atBot) (hv : Tendsto v l atTop) :
    Tendsto (fun i => F.clip (u i) (v i)) l (𝓝 F) :=
  tendsto_iff_dist_tendsto_zero.mpr (Score.tendsto_d2_clip F.l2 hu hv)

theorem tendsto_clip_symm :
    Tendsto (fun t => F.clip (-t) t) atTop (𝓝 F) :=
  F.tendsto_clip tendsto_neg_atTop_atBot tendsto_id

end OAI.NumberTheory.Langlands.Score2
