module

public import OAI.Geometry.Langlands.DilationRecognition
public import OAI.NumberTheory.Langlands.Lamp.RecognitionEdge
import OAI.NumberTheory.Langlands.Score.RankedLaw
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.Score2.ScoreBT
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-! # Scan by lamps -/

noncomputable section

open OAI.Geometry.Langlands
open Filter Topology Set MeasureTheory
namespace OAI.NumberTheory.Langlands.Lamp

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [Zero X]
  [MetricSpace X] [BTMetric X] [BTCone X] [RankCC X] [LampOK X]

variable (X) in
/-- Displacement properties needed here. -/
public structure Data : Prop where
  fin (x : X) : IsFiniteMeasure (displacement 0 x)
  square (x : X) : Integrable (fun t => t ^ 2) (displacement 0 x)
  mass (x : X) : (displacement 0 x).real univ = BT.mass X
  mean (x : X) : ∫ t, t ∂(displacement 0 x) = rk x - rk (0:X)
  slope (x : X) (t : ℝ) : Tendsto
    (fun r : ℝ => r * (gap x (shift 0 (t-r⁻¹)) - gap x (shift 0 t))) atTop
    (𝓝 ((displacement 0 x).real (Ici t)))

omit [RankCC X] [LampOK X] in
lemma rk_pulse (x : X) {r} (hr : 0 < r) :
    rk (pulse x r) - rk (0:X) = r * (gap x (shift 0 (-r⁻¹)) - gap x 0) := by
  have hh : shift (0:X) (-r⁻¹) ≤ 0 := shift_le _ (neg_nonpos.mpr (by positivity))
  have h : gap (x ⊓ 0) (shift 0 (-r⁻¹)) = gap x (shift 0 (-r⁻¹)) - gap x 0 := by
    unfold gap; rw [inf_assoc,inf_eq_right.mpr hh]; ring
  rw [← h, ← gap_dilate _ _ hr.le,dilate_shift _ hr.le,dilate_zero,mul_neg,
    mul_inv_cancel₀ hr.ne']
  unfold pulse
  rw [← gap_eq,gap_shift_left]

variable (d : Data X)
include d

lemma rk_level (x : X) (t) : rk (level x t) = (displacement 0 x).real (Ici t) := by
  rw [rk_eq]
  refine tendsto_nhds_unique (((BTMetric.continuous_rk.tendsto _).comp
    (tendsto_pulse (shift x (-t)))).sub_const _) ?_
  refine (d.slope x t).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  dsimp only [Function.comp_apply]
  rw [rk_pulse _ hr,gap_shift_left,gap_shift_left,shift_shift,neg_neg]
  rw [show -r⁻¹ + t = t - r⁻¹ by ring]

lemma levels_top (x : X) : (⨆ t, level x t) = ⊤ := by
  have := d.fin x
  have h : Tendsto (fun t => (displacement 0 x).real (Ici t)) atBot
      (𝓝 (rk (⊤ : Lamp X))) := by
    rw [rk_top, ← d.mass x]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_Ici_atBot _)
  refine eq_of_le_of_rk_ge le_top (le_of_tendsto' h fun t => ?_)
  rw [← rk_level d]
  exact rk_mono (le_iSup _ _)

lemma levels_bot (x : X) : (⨅ t, level x t) = ⊥ := by
  have := d.fin x
  have h : Tendsto (fun t => (displacement 0 x).real (Ici t)) atTop
      (𝓝 (rk (⊥ : Lamp X))) := by
    have hlim := tendsto_measure_iInter_atTop
      (μ := displacement 0 x) (s := Ici)
      (fun _ => measurableSet_Ici.nullMeasurableSet)
      (fun _ _ h => Ici_subset_Ici.mpr h) ⟨0,measure_ne_top _ _⟩
    have hlim' := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hlim
    have he : (⋂ n : ℝ, Ici n) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t h
      obtain ⟨n,hn⟩ := exists_gt t
      exact hn.not_ge (mem_iInter.mp h n)
    simpa [he,Function.comp_def,measureReal_def] using hlim'
  symm
  refine eq_of_le_of_rk_ge bot_le (ge_of_tendsto' h fun t => ?_)
  rw [← rk_level d]
  exact rk_mono (iInf_le _ _)

def raw (d : Data X) (x : X) : Score (Lamp X) where
  ge := level x
  ge_eq _ := le_antisymm
    (le_iInf₂ fun _ h => level_anti x h.le)
    (level_left _ _ _ fun s h => iInf₂_le s h)
  iSup_ge_eq_top := levels_top d x
  iInf_ge_eq_bot := levels_bot d x

lemma raw_law (x : X) : (raw d x).law = displacement 0 x :=
  Score.law_unique _ ⟨d.fin x, fun t => (rk_level d x t).symm⟩


public def scan (d : Data X) (x : X) : Score2 (Lamp X) where
  toScore := raw d x
  l2 := by rw [Score.L2,raw_law]; exact d.square x

public lemma scan_level (x : X) (t) : (scan d x).ge t = level x t := by rfl

public lemma scan_law (x : X) : (scan d x).law = displacement 0 x := raw_law d x

public lemma scan_mean (x : X) : (scan d x).mean = rk x - rk (0:X) := by
  rw [Score.mean,scan_law]
  exact d.mean x

public lemma scan_inf (x y : X) : scan d (x ⊓ y) = scan d x ⊓ scan d y := by
  refine Score2.ext (funext fun t => ?_)
  rw [Score2.toScore_inf,Score.ge_inf,scan_level,scan_level,scan_level]
  unfold level
  rw [shift_inf,edge_inf]

public lemma scan_shift (x : X) (t) :
    scan d (shift x t) = (scan d x).addConst t := by
  refine Score2.ext (funext fun s => ?_)
  rw [Score2.toScore_addConst,Score.ge_addConst,scan_level,scan_level]
  unfold level
  rw [shift_shift,show t+-s=-(s-t) by ring]

public lemma scan_zero : scan d 0 = 0 := by
  refine Score2.ext (funext fun t => ?_)
  rw [scan_level,Score2.toScore_zero,Score.zero_def,Score.ge_constant]
  split
  · next h => exact level_top (shift_le _ h)
  · next h => exact level_bot (shift_zero _).symm.le (lt_of_not_ge h)

public lemma scan_lamp (u : Lamp X) :
    scan d u.val = Score2.ind u := by
  refine Score2.ext (funext fun t => ?_)
  rw [scan_level,Score2.toScore_ind,Score.ge_ind]
  split
  · next h => exact level_top ((shift_le _ h).trans u.nonneg)
  · next h =>
    split
    · next ht => exact edge_ind_eq u (lt_of_not_ge h) ht
    · next ht => exact level_bot u.le_one (lt_of_not_ge ht)

public lemma scan_covers (F : Score2 (Lamp X)) (hF : F.Bounded) :
    ∃ x, scan d x = F := by
  obtain ⟨l,r,hl,hr⟩ := hF
  obtain ⟨b,hb⟩ := exists_gt (max l r)
  have h₁ (t) (ht : t ≤ l) : F.ge t = ⊤ :=
    top_unique (by simpa [ht] using hl t)
  have h₂ (t) (ht : b < t) : F.ge t = ⊥ :=
    bot_unique (by simpa [((max_lt_iff.mp hb).2.trans ht).not_ge] using hr t)
  obtain ⟨x,hx⟩ := cover F.ge F.ge_antitone (by
    intro t u h
    rw [F.ge_eq t]
    exact le_iInf₂ h) (max_lt_iff.mp hb).1 h₁ h₂
  exact ⟨x, Score2.ext (funext hx)⟩

public lemma scan_le {x y : X} : scan d x ≤ scan d y ↔ x ≤ y := by
  rw [← inf_eq_left,← scan_inf]
  constructor
  · intro h
    apply inf_eq_left.mp
    have he := congrArg (fun F : Score2 (Lamp X) => F.mean) h
    rw [scan_mean,scan_mean] at he
    exact eq_of_le_of_rk_ge inf_le_left (by linarith)
  · intro h
    rw [inf_eq_left.mpr h]

end OAI.NumberTheory.Langlands.Lamp

/-! # Finishing recognition -/

namespace OAI.NumberTheory.Langlands.Lamp

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [Zero X]
  [MetricSpace X] [BTMetric X] [LampOK X]

section

variable [BTCone X] [RankCC X] (d : Data X)

lemma scan_rk (x : X) : rk (scan d x) = rk x - rk (0:X) := scan_mean d x

lemma scan_gap (x y : X) : gap (scan d x) (scan d y) = gap x y := by
  rw [gap,gap,← scan_inf,scan_rk,scan_rk]
  ring

lemma scan_dist (x y : X) : dist (scan d x) (scan d y) = d₂ x y := by
  rw [dist_eq_d₂,d₂,d₂]
  simp only [Score2.shift_eq,← scan_shift,scan_gap]

lemma scan_sup (x y : X) : scan d (x ⊔ y) = scan d x ⊔ scan d y := by
  symm
  refine eq_of_le_of_rk_ge (sup_le ((scan_le d).mpr le_sup_left)
    ((scan_le d).mpr le_sup_right)) ?_
  have h := rk_sup_add_rk_inf (scan d x) (scan d y)
  rw [← scan_inf,scan_rk,scan_rk,scan_rk] at h
  rw [scan_rk]
  linarith [rk_sup_add_rk_inf x y]

include d in
public theorem scannable : Scannable X := by
  let f : X ↪o Score2 (Lamp X) := OrderEmbedding.ofMapLEIff (scan d) (fun _ _ => scan_le d)
  exact ⟨f, scan_zero d, scan_shift d, scan_lamp d, scan_mean d, scan_dist d,
    scan_law d, scan_sup d, scan_inf d, scan_covers d⟩

end

lemma constant_shift {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] (t : ℝ) :
    (shift (0 : Score2 L) t).toScore = Score.constant t := by
  rw [Score2.shift_eq,Score2.toScore_addConst,Score2.toScore_zero,Score.addConst_eq_add,zero_add]

public theorem recognized [CompleteSpace X] [Scannable X] : Recognized X where
  onto f hf := by
    have hi : Isometry f := isometry_iff_dist_eq.mpr fun x y =>
      (hf.dist_eq x y).trans (dist_eq_d₂ _ _).symm
    intro F
    apply closure_minimal _ hi.isClosedEmbedding.isClosed_range (dense_isScalarBound 0 F)
    rintro G ⟨t,hl,hr⟩
    refine hf.covers G ⟨-t,t,?_,?_⟩
    · rw [← constant_shift]
      exact hl
    · rw [← constant_shift]
      exact hr

end OAI.NumberTheory.Langlands.Lamp
