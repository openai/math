module

public import OAI.NumberTheory.Langlands.DiffLaw
public import OAI.Probability.Langlands.ECall
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Calls of score differences by gap integration

`eCall (F.diffLaw G) s` equals the integral of directed cut gaps between `F.ge (t+s)`
and `G.ge t`. Prove by integrating the indicator that the first coordinate passes
its threshold and the second does not. This applies without moment hypotheses;
the extended formula is useful for Fatou arguments.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.Score

open Probability.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  (F G : Score L)

theorem pairLaw_gap (s t : ℝ) :
    (F.pairLaw G).real (Ici s ×ˢ Iio t) = gap (F.ge s) (G.ge t) := by
  have hm : (F.pairLaw G).map Prod.fst = F.law := by
    rw [(F.realizes_fst G).law, law_pairGrid]
  have h : (F.pairLaw G).real (Prod.fst ⁻¹' Ici s) = rk (F.ge s) := by
    rw [← law_real_Ici, ← hm, measureReal_def, measureReal_def,
      Measure.map_apply measurable_fst measurableSet_Ici]
  have he : Ici s ×ˢ Iio t = Prod.fst ⁻¹' Ici s \ Ici s ×ˢ Ici t := by
    ext p
    change (s ≤ p.1 ∧ p.2 < t) ↔ (s ≤ p.1 ∧ ¬(s ≤ p.1 ∧ t ≤ p.2))
    rw [← not_le]
    tauto
  have hs : Ici s ×ˢ Ici t ⊆ Prod.fst ⁻¹' Ici s := fun _ hp => hp.1
  rw [he, measureReal_sdiff hs (measurableSet_Ici.prod measurableSet_Ici),
    h, pairLaw_real_Ici_prod_Ici]
  rfl

theorem eCall_diffLaw (s : ℝ) :
    eCall (F.diffLaw G) s =
      ∫⁻ t, ENNReal.ofReal (gap (F.ge (t + s)) (G.ge t)) := by
  let k (p : ℝ × ℝ) (t : ℝ) : ℝ≥0∞ := (Ici (t + s) ×ˢ Iio t).indicator 1 p
  have hm : Measurable (Function.uncurry k) := by
    classical
    exact measurable_const.ite
      ((measurableSet_le (measurable_snd.add_const s) measurable_fst.fst).inter
        (measurableSet_lt measurable_fst.snd measurable_snd))
      measurable_const
  have hi (p : ℝ × ℝ) :
      ENNReal.ofReal (max (p.1 - p.2 - s) 0) = ∫⁻ t, k p t := by
    have hk : k p = (Ioc p.2 (p.1 - s)).indicator 1 := by
      ext t
      simp [k, indicator, le_sub_iff_add_le, and_comm]
    rw [hk, lintegral_indicator_one measurableSet_Ioc, Real.volume_Ioc,
      sub_right_comm, ENNReal.ofReal_max]
    simp
  have hj (t : ℝ) :
      (∫⁻ p, k p t ∂F.pairLaw G) = ENNReal.ofReal (gap (F.ge (t + s)) (G.ge t)) := by
    rw [← pairLaw_gap, ofReal_measureReal]
    exact lintegral_indicator_one (measurableSet_Ici.prod measurableSet_Iio)
  rw [eCall, diffLaw, lintegral_map (by fun_prop) (by fun_prop),
    lintegral_congr hi, lintegral_lintegral_swap hm.aemeasurable, lintegral_congr hj]

omit [CutOK L] in
theorem measurable_gap_ge (s : ℝ) :
    Measurable (fun t => gap (F.ge (t + s)) (G.ge t)) := by
  have h : Antitone fun t => F.ge (t + s) :=
    fun _ _ ht => F.ge_antitone (by gcongr)
  have h' : Antitone fun t => F.ge (t + s) ⊓ G.ge t :=
    fun _ _ ht => inf_le_inf (h ht) (G.ge_antitone ht)
  exact (rk_mono.comp_antitone h).measurable.sub (rk_mono.comp_antitone h').measurable

variable {F G}

theorem integrable_gap_ge (hf : F.L1) (hg : G.L1) (s : ℝ) :
    Integrable (fun t => gap (F.ge (t + s)) (G.ge t)) := by
  rw [integrable_iff_lintegral_ofReal_lt_top (F.measurable_gap_ge G s).aestronglyMeasurable
    (.of_forall (fun _ => gap_nonneg ..)), ← eCall_diffLaw,
    eCall_eq (integrable_diffLaw hf hg)]
  exact ENNReal.ofReal_lt_top

variable (F G)

theorem integral_gap_ge (s : ℝ) :
    (∫ t, gap (F.ge (t + s)) (G.ge t)) = callPayoff (F.diffLaw G) s := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (fun _ => gap_nonneg ..))
    (F.measurable_gap_ge G s).aestronglyMeasurable,
    ← eCall_diffLaw, callPayoff]
  symm
  exact integral_eq_lintegral_of_nonneg_ae (.of_forall (fun _ => le_max_right ..)) (by fun_prop)

theorem eMoment2_diffLaw :
    eMoment2 (F.diffLaw G) =
      2 * ∫⁻ t in Ioi 0, eCall (F.diffLaw G) t + eCall (G.diffLaw F) t := by
  rw [eMoment2_eq_lintegral_eCall, map_neg_diffLaw]

omit [CutOK L] in
theorem d2_sq_eq_toReal :
    F.d2 G ^ 2 = (eMoment2 (F.diffLaw G)).toReal := by
  rw [d2_sq_eq_diffLaw,
    integral_eq_lintegral_of_nonneg_ae (.of_forall (fun _ => sq_nonneg _)) (by fun_prop)]
  rfl

omit [CutOK L] in
theorem l2_iff_eMoment2_lt : F.L2 ↔ eMoment2 F.law < ∞ := eMoment2_lt_top.symm

variable {F G}

theorem eMoment2_diffLaw_eq (hf : F.L2) (hg : G.L2) :
    eMoment2 (F.diffLaw G) = ENNReal.ofReal (F.d2 G ^ 2) := by
  rw [d2_sq_eq_diffLaw]
  exact eMoment2_eq (memLp_diffLaw hf hg).integrable_sq

variable (F G)

theorem lintegral_rdist_ge :
    (∫⁻ t, ENNReal.ofReal (rdist (F.ge t) (G.ge t))) =
      eCall (F.diffLaw G) 0 + eCall (G.diffLaw F) 0 := by
  rw [eCall_diffLaw, eCall_diffLaw,
    ← lintegral_add_left (F.measurable_gap_ge G 0).ennreal_ofReal]
  apply lintegral_congr
  intro t
  rw [add_zero, rdist, ENNReal.ofReal_add (gap_nonneg ..) (gap_nonneg ..)]

omit [CutOK L] in
theorem measurable_rdist_ge :
    Measurable (fun t => rdist (F.ge t) (G.ge t)) := by
  simpa only [add_zero] using! (F.measurable_gap_ge G 0).add (G.measurable_gap_ge F 0)

theorem d1_eq_toReal :
    F.d1 G = (eCall (F.diffLaw G) 0 + eCall (G.diffLaw F) 0).toReal := by
  rw [d1_eq_diffLaw, ← F.map_neg_diffLaw G, eCall_add_neg_zero]
  exact integral_eq_lintegral_of_nonneg_ae (.of_forall (fun _ => abs_nonneg _)) (by fun_prop)

theorem d1_eq_integral :
    F.d1 G = ∫ t, rdist (F.ge t) (G.ge t) := by
  rw [d1_eq_toReal, ← lintegral_rdist_ge]
  exact (integral_eq_lintegral_of_nonneg_ae (.of_forall (fun _ => rdist_nonneg ..))
    (F.measurable_rdist_ge G).aestronglyMeasurable).symm

theorem integrable_rdist_ge_iff :
    Integrable (fun t => rdist (F.ge t) (G.ge t)) ↔ Integrable id (F.diffLaw G) := by
  rw [integrable_iff_lintegral_ofReal_lt_top (F.measurable_rdist_ge G).aestronglyMeasurable
    (.of_forall (fun _ => rdist_nonneg ..)), lintegral_rdist_ge, ENNReal.add_lt_top,
    integrable_id_iff_eCall, map_neg_diffLaw]

theorem l1_iff_integrable_rdist :
    F.L1 ↔ Integrable (fun t => rdist (F.ge t) ((0 : Score L).ge t)) := by
  rw [integrable_rdist_ge_iff, diffLaw_zero]
  rfl

variable {F G}

theorem integrable_rdist_ge (hf : F.L1) (hg : G.L1) :
    Integrable (fun t => rdist (F.ge t) (G.ge t)) :=
  (F.integrable_rdist_ge_iff G).mpr (integrable_diffLaw hf hg)

end OAI.NumberTheory.Langlands.Score
