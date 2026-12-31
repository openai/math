module

public import OAI.NumberTheory.Langlands.MassBasic
public import OAI.NumberTheory.Langlands.Price.PhaseDef
public import OAI.Analysis.Langlands.Sine
import all OAI.NumberTheory.Langlands.Price.PhaseDef
import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# The phase measure

P4, `windows:measure`. We use the CDF (right limits of lower masses) to
work even without completeness. This means some endpoints need care:
there could be an atom at `p` in an object of `High p`. For complete prices,
`Price.Regular` excludes this (see also `Price.Regular.Phase`).
-/

public section

namespace OAI.NumberTheory.Langlands

open MeasureTheory Filter Topology CategoryTheory Limits
open scoped Real

lemma ext_measure_of_real_Iic {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ t, μ.real (Set.Iic t) = ν.real (Set.Iic t)) : μ = ν :=
  Measure.ext_of_Iic _ _ (fun t => by rw [← measureReal_eq_measureReal_iff]; exact h t)

lemma exists_measure_of_cdf {f : ℝ → ℝ} (h : Monotone f) {a b m : ℝ}
    (ha : ∀ t ≤ a, f t = 0) (hb : ∀ t, b ≤ t → f t = m) :
    ∃ μ : FiniteMeasure ℝ, (∀ t, Tendsto f (𝓝[>] t) (𝓝 (μ.toMeasure.real (Set.Iic t)))) ∧
      μ.toMeasure.real Set.univ = m := by
  let F := h.stieltjesFunction
  have hf (t) : Tendsto f (𝓝[>] t) (𝓝 (F t)) := h.tendsto_rightLim t
  have ha' : Tendsto F atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot a] with t ht
    apply tendsto_nhds_unique _ (hf t)
    exact tendsto_const_nhds.congr'
      (mem_of_superset (Ioo_mem_nhdsGT ht) fun {_} hu => (ha _ hu.2.le).symm)
  have hb' : Tendsto F atTop (𝓝 m) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop b] with t ht
    apply tendsto_nhds_unique _ (hf t)
    exact tendsto_const_nhds.congr'
      (mem_of_superset self_mem_nhdsWithin fun {u} hu =>
        (hb _ (ht.trans (show t < u from hu).le)).symm)
  have hn (t) : 0 ≤ F t :=
    le_of_tendsto ha' ((eventually_le_atBot t).mono fun _ hu => F.mono hu)
  refine ⟨⟨F.measure, F.isFiniteMeasure ha' hb'⟩, fun t => ?_, ?_⟩
  · change Tendsto f _ (𝓝 (F.measure (Set.Iic t)).toReal)
    rw [F.measure_Iic ha', sub_zero, ENNReal.toReal_ofReal (hn t)]
    exact hf t
  · change (F.measure Set.univ).toReal = _
    rw [F.measure_univ ha' hb', sub_zero, ENNReal.toReal_ofReal
      (ge_of_tendsto hb' (.of_forall hn))]

namespace Price

open Analysis.Langlands

variable {C : TriCat} (P : Price C) {X A B : C} {p : ℝ}

private lemma phase_spec (X : C) :
    (∀ t, Tendsto (fun u => P.mass (P.lower u X)) (𝓝[>] t)
      (𝓝 ((P.τ X).real (Set.Iic t)))) ∧
    (P.τ X).real Set.univ = P.mass X := by
  obtain ⟨a, b, ha, hb⟩ := P.bounded X
  obtain ⟨μ, hμ, hm⟩ := exists_measure_of_cdf (P.monotone_mass_lower X)
    (fun t ht => P.mass_of_isZero (P.lower_zero (P.high_mono ha ht)))
    (fun t ht => P.mass_lower_low (P.low_mono hb ht))
  have hτ : ∀ t, Tendsto (fun u => P.mass (P.lower u X)) (𝓝[>] t)
      (𝓝 ((P.τ X).real (Set.Iic t))) :=
    Classical.epsilon_spec (p := fun ν : FiniteMeasure ℝ =>
      ∀ t, Tendsto (fun u => P.mass (P.lower u X)) (𝓝[>] t)
        (𝓝 (ν.toMeasure.real (Set.Iic t)))) ⟨μ, hμ⟩
  have he : P.τ X = μ.toMeasure :=
    ext_measure_of_real_Iic (fun t => tendsto_nhds_unique (hτ t) (hμ t))
  exact ⟨hτ, by rw [he]; exact hm⟩

lemma tendsto_mass_lower (X : C) (t : ℝ) :
    Tendsto (fun u => P.mass (P.lower u X)) (𝓝[>] t) (𝓝 ((P.τ X).real (Set.Iic t))) :=
  (P.phase_spec X).1 t

lemma real_τ_univ (X : C) : (P.τ X).real Set.univ = P.mass X :=
  (P.phase_spec X).2

lemma phase_mass (X : C) : ((P.phase X).mass : ℝ) = P.mass X := P.real_τ_univ X

lemma τ_split (h : P.IsCut p A X B) : P.τ X = P.τ A + P.τ B := by
  apply ext_measure_of_real_Iic
  intro t
  apply tendsto_nhds_unique (P.tendsto_mass_lower X t)
  rw [measureReal_add_apply]
  exact ((P.tendsto_mass_lower A t).add (P.tendsto_mass_lower B t)).congr'
    (.of_forall fun u => (P.mass_split (h.map_lower u)).symm)

lemma phase_split (h : P.IsCut p A X B) : P.phase X = P.phase A + P.phase B :=
  FiniteMeasure.toMeasure_injective (P.τ_split h)

lemma mass_lower_le_real_τ (X : C) (t : ℝ) : P.mass (P.lower t X) ≤ (P.τ X).real (Set.Iic t) := by
  apply ge_of_tendsto (P.tendsto_mass_lower X t)
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact P.monotone_mass_lower X (show t < u from hu).le

lemma real_τ_le_mass_lower (X : C) {t u : ℝ} (h : t < u) :
    (P.τ X).real (Set.Iic t) ≤ P.mass (P.lower u X) := by
  apply le_of_tendsto (P.tendsto_mass_lower X t)
  filter_upwards [Ioo_mem_nhdsGT h] with _ hv
  exact P.monotone_mass_lower X hv.2.le

lemma ae_le_of_low (h : P.Low p X) : ∀ᵐ u ∂P.τ X, u ≤ p := by
  rw [ae_iff, ← measureReal_eq_zero_iff]
  change (P.τ X).real (Set.Iic p)ᶜ = 0
  apply measureReal_nonneg.antisymm'
  rw [measureReal_compl measurableSet_Iic, P.real_τ_univ, sub_nonpos,
    ← P.mass_lower_low h]
  exact P.mass_lower_le_real_τ ..

lemma ae_ge_of_ge (h : P.Ge p X) : ∀ᵐ u ∂P.τ X, p ≤ u := by
  have hall : ∀ᵐ u ∂P.τ X, ∀ q : {q : ℚ // (q : ℝ) < p}, ¬u ≤ (q.val : ℝ) := by
    refine ae_all_iff.mpr fun q => ?_
    rw [ae_iff, ← measureReal_eq_zero_iff]
    simp only [not_not]
    obtain ⟨t, hqt, htp⟩ := exists_between q.prop
    exact le_antisymm ((P.real_τ_le_mass_lower X hqt).trans_eq
      (P.mass_of_isZero (P.lower_zero (h htp)))) measureReal_nonneg
  filter_upwards [hall] with u hu
  by_contra! hlt
  obtain ⟨q, haq, hqp⟩ := exists_rat_btwn hlt
  exact hu ⟨q, hqp⟩ haq.le

lemma ae_ge_of_high (h : P.High p X) : ∀ᵐ u ∂P.τ X, p ≤ u :=
  P.ae_ge_of_ge (P.high_ge h)

lemma ae_Icc {q : ℝ} (h : P.Icc p q X) : ∀ᵐ u ∂P.τ X, u ∈ Set.Icc p q :=
  (P.ae_ge_of_ge h.1).and (P.ae_le_of_low h.2)

lemma ae_Icc_of_ioc {q : ℝ} (h : P.Ioc p q X) : ∀ᵐ u ∂P.τ X, u ∈ Set.Icc p q :=
  (P.ae_ge_of_high h.1).and (P.ae_le_of_low h.2)

lemma integrable_ray (X : C) : Integrable ray (P.τ X) :=
  .of_bound continuous_ray.aestronglyMeasurable 1 (.of_forall fun u => (norm_ray u).le)

private lemma norm_integral_ray_sub {d : ℝ} (h : P.Ioc (p - d) (p + d) X) :
    ‖(∫ u, ray u ∂P.τ X) - P.mass X • ray p‖ ≤ π * d * P.mass X := by
  rw [← P.real_τ_univ, ← integral_const, ← integral_sub (P.integrable_ray _)
    (integrable_const _)]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [P.ae_Icc_of_ioc h] with u hu
  obtain ⟨h1, h2⟩ := hu
  exact (norm_ray_sub_le u p).trans
    (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) Real.pi_pos.le)

/-- Integration recovers the charge. -/
lemma integral_ray (X : C) : ∫ u, ray u ∂P.τ X = P.Z X := by
  let E (d) := π * d + (1 - Real.cos (π * d) + π * d)
  have aux (d) (hd : 0 < d) (hd' : d < 1 / 2) :
      ∀ Y, ‖(∫ u, ray u ∂P.τ Y) - P.Z Y‖ ≤ E d * P.mass Y := by
    refine P.induction_centered hd ?_ ?_
    · intro p Y h
      unfold E
      rw [add_mul]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (P.mass Y • ray p) _).trans
        (add_le_add (P.norm_integral_ray_sub h) ?_)
      rw [norm_sub_rev]
      exact P.norm_Z_sub_mass_smul hd hd' h
    · intro p A Y B h ha hb
      rw [P.τ_split h, integral_add_measure (P.integrable_ray _) (P.integrable_ray _),
        P.add h.ext, add_sub_add_comm, P.mass_split h, mul_add]
      exact (norm_add_le ..).trans (add_le_add ha hb)
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  have ht : Tendsto (fun d => E d * P.mass X) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun d => E d * P.mass X) := by unfold E; fun_prop
    simpa [E] using (h.continuousAt (x := 0)).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with d hd
  exact aux d hd.1 hd.2 X

lemma integral_sin (X : C) (p : ℝ) :
    ∫ u, Real.sin (π * (u - p)) ∂P.τ X = turnIm p (P.Z X) := by
  simpa only [turnImCLM_apply, turnIm_ray, P.integral_ray] using
    (turnImCLM p).integral_comp_comm (P.integrable_ray X)

lemma integral_cos (X : C) (p : ℝ) :
    ∫ u, Real.cos (π * (u - p)) ∂P.τ X = turnRe p (P.Z X) := by
  simpa only [turnReCLM_apply, turnRe_ray, P.integral_ray] using
    (turnReCLM p).integral_comp_comm (P.integrable_ray X)

/-- `r` as a convolution test on the phase measure. -/
lemma r_eq_sineTransform (p : ℝ) (X : C) : P.r p X = sineTransform (P.τ X) p := by
  have l : sineTransform (P.τ (P.lower p X)) p = 0 := by
    rw [sineTransform_eq_zero_iff]
    filter_upwards [P.ae_le_of_low (P.lower_low p X)] with _ h
    exact fun hm => h.not_gt hm.1
  have u : sineTransform (P.τ (P.upper (p + 1) X)) p = 0 := by
    rw [sineTransform_eq_zero_iff]
    filter_upwards [P.ae_ge_of_high (P.upper_high (p + 1) X)] with _ h
    exact fun hm => h.not_gt hm.2
  rw [P.τ_split (P.cut p X), sineTransform_add, l, add_zero,
    P.τ_split (P.cut_upper (by linarith : p ≤ p + 1) X), sineTransform_add, u, zero_add,
    r, ← P.integral_sin, sineTransform]
  symm
  apply integral_congr_ae
  filter_upwards [P.ae_Icc_of_ioc (P.piece_ioc p (p + 1) X)] with t ht
  obtain ⟨h1, h2⟩ := ht
  exact sineHat_of_mem ⟨sub_nonneg.mpr h1, by linarith⟩

lemma ge_iff_ae : P.Ge p X ↔ ∀ᵐ u ∂P.τ X, p ≤ u := by
  refine ⟨P.ae_ge_of_ge, ?_⟩
  intro h a ha
  rw [(P.cut a X).high_iff, ← P.mass_eq_zero_iff]
  have hz : (P.τ X).real (Set.Iic a) = 0 := by
    rw [measureReal_eq_zero_iff, ← compl_compl (Set.Iic a), ← mem_ae_iff]
    exact h.mono fun _ hu => (ha.trans_le hu).not_ge
  exact le_antisymm ((P.mass_lower_le_real_τ X a).trans_eq hz) (P.mass_nonneg _)

lemma low_iff_ae : P.Low p X ↔ ∀ᵐ u ∂P.τ X, u ≤ p := by
  refine ⟨P.ae_le_of_low, ?_⟩
  intro h
  have h' : P.Low (p + 1 / 2) X := by
    have hz : (P.τ X).real (Set.Iic p)ᶜ = 0 := by
      rw [measureReal_eq_zero_iff, ← mem_ae_iff]
      exact h
    rw [measureReal_compl measurableSet_Iic, P.real_τ_univ, sub_eq_zero] at hz
    rw [(P.cut _ _).low_iff, ← P.mass_eq_zero_iff, P.mass_upper, sub_eq_zero]
    exact le_antisymm (hz.trans_le (P.real_τ_le_mass_lower X (by linarith))) (P.mass_lower_le ..)
  have c := P.cut p X
  rw [c.low_iff]
  by_contra hn
  obtain ⟨u, ⟨hu, hu'⟩, hpos, hr⟩ := P.sector (by linarith) (by linarith) c.high (c.low_A h') hn
  have him := OnRay.turnIm_pos hr (norm_pos_iff.mp hpos) hu (by linarith)
  apply him.ne'
  rw [← P.integral_sin]
  rw [P.τ_split c, ae_add_measure_iff] at h
  refine (integral_congr_ae (g := fun _ => 0) ?_).trans (integral_zero ..)
  filter_upwards [h.1, P.ae_ge_of_high c.high] with v hv hv'
  rw [hv.antisymm hv', sub_self, mul_zero, Real.sin_zero]

lemma integrable_r (X : C) : Integrable (fun p => P.r p X) := by
  simp_rw [P.r_eq_sineTransform]
  exact integrable_sineTransform _

lemma integral_r (X : C) : ∫ p, P.r p X = 2 / π * P.mass X := by
  simp_rw [P.r_eq_sineTransform, integral_sineTransform, P.real_τ_univ]

end Price
end OAI.NumberTheory.Langlands
