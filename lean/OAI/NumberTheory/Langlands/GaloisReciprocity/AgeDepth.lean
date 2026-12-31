module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.SurfaceDrum
import OAI.NumberTheory.Langlands.Score.RankedLaw
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Screen.BareGrid
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.Score.Bounds
import OAI.NumberTheory.Langlands.RankedScoreGrid

/-!
# Clocks and their depth cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open MeasureTheory

instance : IsProbabilityMeasure ageLaw :=
  ⟨by simp [ageLaw]⟩

instance : NullSingletonClass ageLaw := by
  unfold ageLaw
  infer_instance

theorem ageLaw_Ioi (t : ℝ) : ageLaw (Set.Ioi t) = ENNReal.ofReal (min (-t) 1) := by
  have : Set.Ioi t ∩ Set.Ioc (-1) 0 = Set.Ioc (max t (-1)) 0 := by
    ext
    simp [and_assoc]
  rw [ageLaw, Measure.restrict_apply measurableSet_Ioi, this, Real.volume_Ioc,
    zero_sub, show -max t (-1) = min (-t) 1 by grind]

theorem ageLaw_Ici (t : ℝ) : ageLaw (Set.Ici t) = ENNReal.ofReal (min (-t) 1) :=
  (measure_congr Ioi_ae_eq_Ici).symm.trans (ageLaw_Ioi t)

theorem int_ageLaw : (∫ x, x ∂ageLaw) = -1 / 2 := by
  rw [ageLaw, ← intervalIntegral.integral_of_le (by norm_num), integral_id]
  norm_num

namespace Screen.IsAge

variable {S : Static} {A : Alphabet} {X : Screen S} {r : X.Flag A} (h : X.IsAge r)

include h

theorem law : r.law = X.rank.toNNReal • ageLaw := by
  apply r.law_unique
  refine ⟨inferInstance, fun t => ?_⟩
  rw [measureReal_def, Measure.smul_apply, ageLaw_Ici, h.rk_ge]
  rw [ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal']
  simp [X.rank_nonneg]

theorem mean : r.mean = X.rank * (-1 / 2) := by
  rw [Score.mean, h.law]
  rw [integral_smul_nnreal_measure, int_ageLaw, NNReal.smul_def, Real.coe_toNNReal _ X.rank_nonneg]
  rfl

theorem noAtoms : NullSingletonClass r.law := by
  rw [h.law]
  exact ⟨fun x => by simp⟩

theorem ge_bot {t : ℝ} (ht : 0 ≤ t) : r.ge t = ⊥ := by
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  rw [h.rk_ge, max_eq_right ((min_le_left ..).trans (neg_nonpos.mpr ht)), mul_zero, rk_bot]

theorem ge_top {t : ℝ} (ht : t ≤ -1) : r.ge t = ⊤ := by
  refine eq_of_le_of_rk_ge le_top ?_
  rw [h.rk_ge, min_eq_right (by linarith), max_eq_left zero_le_one, mul_one, Rack.rk_top]

theorem inRange : r.InRange (-1) 0 := by
  refine ⟨fun t => ?_, fun t => ?_⟩ <;> rw [Score.ge_constant] <;> split
  · exact (h.ge_top (by assumption)).ge
  · exact bot_le
  · exact le_top
  · exact (h.ge_bot (not_le.mp (by assumption)).le).le

end Screen.IsAge

end OAI.NumberTheory.Langlands.GaloisReciprocity

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Screen

open MeasureTheory

variable {S : Static} {X : Screen S} {A : Alphabet}

theorem depth_constant (r : X.Flag A) (a : ℝ) :
    X.depth r (.constant a) = r.ge (-a) := by
  rw [depth, play_constant]
  change (r.toScore + .constant a).ge 0 = _
  rw [← Score.addConst_eq_add, Score.ge_addConst, zero_sub]

theorem ge_slope (r : X.Flag A) (d : S.Flag A) {κ : ℝ} (h : 0 < κ) (t : ℝ) :
    (r.scale κ + X.play d).ge t =
      X.depth r ((d.addConst (-t)).scale κ⁻¹) := by
  symm
  rw [depth, play_scale, play_addConst]
  change (r.toScore + ((X.play d).toScore.addConst _).scale _).ge _ = _
  rw [← show (r.scale κ).toScore.scale κ⁻¹ = r.toScore by
    change (r.toScore.scale κ).scale κ⁻¹ = _
    rw [Score.scale_scale _ h.le (inv_nonneg.mpr h.le), inv_mul_cancel₀ h.ne', Score.scale_one]]
  rw [← Score.add_scale, Score.ge_scale _ (inv_pos.mpr h), zero_div, Score.add_addConst,
    Score.ge_addConst, zero_sub, neg_neg]
  rfl

theorem rectangle_le_depth (r : X.Flag A) (d : S.Flag A) (s : ℝ) :
    r.ge (-s) ⊓ X.st (d.ge s) ≤ X.depth r d := by
  change r.ge (-s) ⊓ (X.play d).ge s ≤ (r.toScore + (X.play d).toScore).ge 0
  rw [Score.ge_eq (_ + _)]
  refine le_iInf₂ fun t ht => le_trans ?_ (Score.gt_le_ge _ _)
  rw [Score.gt_add]
  exact le_iSup₂_of_le (-s, s) (by simpa using ht) le_rfl

namespace IsAge

variable {r : X.Flag A} (h : X.IsAge r)

include h

theorem depth_clip (d : S.Flag A) :
    X.depth r (.constant 0 ⊔ (d ⊓ .constant 1)) = X.depth r d := by
  rw [h.bare.depth_sup, h.bare.depth_inf, depth_constant, depth_constant,
    h.ge_bot (by simp), h.ge_top le_rfl, inf_top_eq, bot_sup_eq]

theorem noAtoms_add_play (d : S.Flag A) :
    NullSingletonClass (r + X.play d).law := by
  let := h.noAtoms
  rw [h.bare.law_add_play]
  constructor
  intro t
  let f : ℝ × ℝ → ℝ := fun p => p.1 + p.2
  have hf : Measurable f := measurable_fst.add measurable_snd
  rw [Measure.map_apply hf (measurableSet_singleton t),
    Measure.prod_apply_symm (hf (measurableSet_singleton t))]
  have zero (y : ℝ) : r.law ((fun x => (x, y)) ⁻¹' f ⁻¹' {t}) = 0 := by
    have hset : (fun x => (x, y)) ⁻¹' f ⁻¹' {t} = {t-y} := by
      ext
      simp [f, eq_sub_iff_add_eq]
    rw [hset, measure_singleton]
  simp_rw [zero, lintegral_zero]

theorem depth_eq_gt (d : S.Flag A) : X.depth r d = (r + X.play d).gt 0 := by
  let := h.noAtoms_add_play d
  rw [depth]
  symm
  refine eq_of_le_of_rk_ge (Score.gt_le_ge ..) ?_
  rw [← Score.law_real_Ici, ← Score.law_real_Ioi, measureReal_def, measureReal_def,
    measure_congr Ioi_ae_eq_Ici]

theorem depth_eq_iSup (d : S.Flag A) :
    X.depth r d = ⨆ s ∈ Set.Icc (0:ℝ) 1, (r.ge (-s) ⊓ X.st (d.ge s)) := by
  apply le_antisymm _ (iSup₂_le fun s _ => rectangle_le_depth r d s)
  rw [h.depth_eq_gt]
  change (r.toScore + (X.play d).toScore).gt 0 ≤ _
  rw [Score.gt_add]
  refine iSup₂_le ?_
  rintro ⟨x, y⟩ (hxy : 0 < x + y)
  change r.ge x ⊓ (X.play d).ge y ≤ _
  by_cases hx : 0 ≤ x
  · rw [h.ge_bot hx, bot_inf_eq]; exact bot_le
  have hy : 0 ≤ y := by linarith
  refine le_iSup₂_of_le (min y 1) (show min y 1 ∈ Set.Icc 0 1 from
    ⟨le_min hy zero_le_one, min_le_right ..⟩) (inf_le_inf ?_ ?_)
  · rcases le_total y 1 with h1|h1
    · rw [min_eq_left h1]
      exact r.ge_antitone (by linarith)
    · rw [min_eq_right h1, h.ge_top le_rfl]
      exact le_top
  · exact (X.play d).ge_antitone (min_le_left ..)

theorem depth_ind (x : S.Cut A) : X.depth r (.ind x) = X.st x := by
  apply le_antisymm
  · rw [h.depth_eq_iSup]
    refine iSup₂_le fun t ht => ?_
    rcases ht.1.eq_or_lt with e|pos
    · subst t
      rw [h.ge_bot (by simp), bot_inf_eq]; exact bot_le
    · change _ ⊓ X.st ((Score.ind x).ge t) ≤ X.st x
      simp [Score.ge_ind, not_le.mpr pos, ht.2]
  · have g := rectangle_le_depth r (.ind x) 1
    change _ ⊓ X.st ((Score.ind x).ge 1) ≤ _ at g
    simpa [h.ge_top le_rfl, not_le.mpr zero_lt_one] using g

end IsAge

end OAI.NumberTheory.Langlands.GaloisReciprocity.Screen

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Screen.IsAge

open MeasureTheory

variable {S : Static} {X : Screen S} {A : Alphabet} {r : X.Flag A} (h : X.IsAge r)

include h

theorem rk_depth (d : S.Flag A) (hd : d.InRange 0 1) :
    rk (X.depth r d) = X.rank * d.mean := by
  let f : ℝ × ℝ → ℝ := fun p => p.1 + p.2
  have hf : Measurable f := measurable_fst.add measurable_snd
  have lift (x : ℝ) (hx : x ∈ Set.Icc 0 1) :
      r.law ((fun y => (y, x)) ⁻¹' f ⁻¹' Set.Ici 0) =
        ENNReal.ofReal X.rank * ENNReal.ofReal x := by
    have : (fun y => (y, x)) ⁻¹' f ⁻¹' Set.Ici 0 = Set.Ici (-x) := by
      ext; simp [f, neg_le_iff_add_nonneg]
    rw [this, h.law, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, ageLaw_Ici,
      neg_neg, min_eq_left hx.2]
    rfl
  have hae := Score.ae_mem_iff.mpr hd
  rw [depth, ← Score.law_real_Ici, h.bare.law_add_play, measureReal_def,
      Measure.map_apply hf measurableSet_Ici, Measure.prod_apply_symm (hf measurableSet_Ici),
      lintegral_congr_ae (hae.mono lift),
      lintegral_const_mul _ (by fun_prop), ENNReal.toReal_mul, ENNReal.toReal_ofReal X.rank_nonneg,
      Score.mean,
      integral_eq_lintegral_of_nonneg_ae (hae.mono fun _ hx => hx.1)
        measurable_id.aestronglyMeasurable]

theorem rdist_depth (d e : S.Flag A) (hd : d.InRange 0 1) (he : e.InRange 0 1) :
    rdist (X.depth r d) (X.depth r e) = X.rank * d.d1 e := by
  have hu : (d.toScore ⊔ e.toScore).InRange 0 1 :=
    ⟨hd.1.trans le_sup_left, sup_le hd.2 he.2⟩
  have hl : (d.toScore ⊓ e.toScore).InRange 0 1 :=
    ⟨le_inf hd.1 he.1, inf_le_left.trans hd.2⟩
  rw [rdist_eq, ← h.bare.depth_sup, ← h.bare.depth_inf, h.rk_depth _ hu, h.rk_depth _ hl,
    ← mul_sub]
  congr 1
  have rd := d.realizes_fst e
  have re := d.realizes_snd e
  change (d.toScore ⊔ e.toScore).mean - (d.toScore ⊓ e.toScore).mean = _
  rw [(rd.sup re).mean, (rd.inf re).mean, rd.d1 re,
    ← integral_sub ((rd.sup re).l1_iff.mp (d ⊔ e).l2.l1) ((rd.inf re).l1_iff.mp (d ⊓ e).l2.l1)]
  simp only [max_sub_min_eq_abs, abs_sub_comm]

theorem rk_depth_inf_st (d : S.Flag A) (hd : d.InRange 0 1) (x : S.Cut A) :
    rk (X.depth r d ⊓ X.st x) = X.rank * d.pair (.ind x) := by
  have rd := d.realizes_fst (.ind x)
  have re := d.realizes_snd (.ind x)
  have rx := (d.pairGrid (.ind x)).realizes_ind (re.event_ge 1)
  rw [re.cut_ge, Score.ge_ind, ite_eq_right (not_le.mpr zero_lt_one), ite_eq_left le_rfl] at rx
  have hr : (d.toScore ⊓ Score.ind x).InRange 0 1 := by
    refine ⟨le_inf hd.1 (fun t => ?_), inf_le_left.trans hd.2⟩
    rw [Score.ge_constant, Score.ge_ind]; split <;> simp
  rw [← h.depth_ind x, ← h.bare.depth_inf, h.rk_depth _ hr]
  congr 1
  change (d.toScore ⊓ Score.ind x).mean = _
  rw [(rd.inf rx).mean, rd.pair rx]
  apply integral_congr_ae
  filter_upwards [(rd.inRange_iff ..).mp hd] with y hy
  simp only [Set.indicator]
  split
  · rw [mul_one, min_eq_left hy.2]
  · rw [mul_zero, min_eq_right hy.1]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Screen.IsAge
