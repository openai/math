module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.BoundaryEnergy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Crossing paths

The Motion step (*Arithmetic estimates*, Lemma C.7). Interpret the force formula along a
geodesic path. Get the inward and forward velocities and the value
variation in the standard a.e. form, and cost uniqueness from that form.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open OAI.Analysis.Harmonic
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

open Tangent
variable {ι : Type} {P : ι → Port S} {X : Type*} [MetricSpace X] [Space X]
  {l r t : ℝ} {a : ℝ → ι → X}

theorem tracks_slide (b c : ι → X) : Tracks (slide b c) 0 1 := by
  intro i
  refine ⟨dist (b i) (c i), fun s hs t ht => ?_⟩
  rw [slide, slide, dist_chord_time, Subtype.dist_eq, coe_step hs, coe_step ht,
    Real.dist_eq, abs_sub_comm, mul_comm]

theorem Tracks.slide_to (ha : Tracks a l r) (ht : t ∈ Ico l r)
    {s : ℝ} (hs : s ∈ Icc t r) :
    a s = slide (a t) (a r) ((s-t)/(r-t)) := by
  have nt := Ico_subset_Icc_self ht
  have ns : s ∈ Icc l r := ⟨ht.1.trans hs.1,hs.2⟩
  have nr : r ∈ Icc l r := ⟨ht.1.trans nt.2,le_rfl⟩
  have hp := sub_pos.mpr ht.2
  have hd := sub_nonneg.mpr hs.1
  have hu : (s-t)/(r-t) ∈ I :=
    ⟨by positivity, (div_le_one hp).mpr (sub_le_sub_right hs.2 _)⟩
  ext i
  obtain ⟨v,h⟩ := ha i
  apply eq_chord
  · rw [dist_comm, h t nt s ns, h t nt r nr, coe_step hu, abs_of_nonneg hd, abs_of_pos hp]
    apply le_of_eq
    field_simp
  · rw [h s ns r nr, h t nt r nr, coe_step hu, abs_of_pos hp, abs_of_nonneg (sub_nonneg.mpr hs.2)]
    apply le_of_eq
    field_simp
    ring

theorem Tracks.velocity (ha : Tracks a l r) (ht : t ∈ Ico l r) (i : ι) :
    Tendsto (fun s => scale s⁻¹ (log (a t i) (a (t+s) i))) (𝓝[>] 0)
      (𝓝 (scale (r-t)⁻¹ (log (a t i) (a r i)))) := by
  have hp := sub_pos.mpr ht.2
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hp] with s hs
  have hm : s / (r-t) ∈ I :=
    ⟨div_nonneg hs.1.le hp.le, (div_le_one hp).mpr hs.2⟩
  have m : t+s ∈ Icc t r := by constructor <;> linarith [hs.1,hs.2]
  rw [ha.slide_to ht m, add_sub_cancel_left, slide, log_chord, coe_step hm,
    scale_scale _ (inv_nonneg.mpr hs.1.le) hm.1,
    ← mul_div_assoc, inv_mul_cancel₀ hs.1.ne', one_div]

theorem Tracks.forward_eq (ha : Tracks a l r) (ht : t ∈ Ico l r) (i : ι) :
    forward a t i = scale (r-t)⁻¹ (log (a t i) (a r i)) :=
  (ha.velocity ht i).limUnder_eq

variable [WSpace X] {J K : (ι → X) → ℝ}

-- As Rate.right, now an arbitrary compact parameter interval.
theorem Rate.for_tracks (h : Rate P J) (ha : Tracks a l r)
    (ht : t ∈ Ico l r) {f : S → X} (hf : Filled P (a t) f) :
    HasDerivWithinAt (J ∘ a)
      (-(∑' i, flux f (P i) (a t i) (a r i)) / (r-t)) (Ici t) t := by
  let q := fun s : ℝ => (s - t) / (r - t)
  have hr : HasDerivWithinAt q (1 / (r - t)) (Ici t) t :=
    ((hasDerivWithinAt_id _ _).sub_const _).div_const _
  have hm : MapsTo q (Ici t) (Ici 0) := fun s hs =>
    div_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht.2.le)
  have hd : HasDerivWithinAt (fun s => J (slide (a t) (a r) s))
      (-(∑' i, flux f (P i) (a t i) (a r i))) (Ici 0) (q t) := by
    rw [show q t = 0 by simp [q]]
    exact h.value _ _ hf
  have c := hd.comp t hr hm
  rw [mul_one_div] at c
  refine c.congr_of_eventuallyEq ?_ (by simp [q])
  filter_upwards [Icc_mem_nhdsGE ht.2] with s hs
  exact congrArg _ (ha.slide_to ht hs)

theorem Balance.unique [Nonempty X]
    (h : Balance P J) (sol : ∀ a : ι → X, ∃ f, Filled P a f) (k : Balance P K) :
    J = K := by
  obtain ⟨x⟩ := ‹Nonempty X›
  ext b
  let c : ι → X := fun _ => x
  obtain ⟨hj,dj⟩ := h.value zero_le_one _ (tracks_slide c b)
  obtain ⟨hk,dk⟩ := k.value zero_le_one _ (tracks_slide c b)
  have h0 : ∀ᵐ t : ℝ, t ∈ uIcc 0 1 →
      HasDerivAt (J ∘ slide c b - K ∘ slide c b) 0 t := by
    rw [uIcc_of_le zero_le_one, ← ae_restrict_iff' measurableSet_Icc]
    filter_upwards [dj,dk] with t d e
    obtain ⟨_,hf⟩ := sol (slide c b t)
    simpa only [sub_self] using (d _ hf).sub (e _ hf)
  obtain ⟨_,hC⟩ := (hj.sub hk).const_of_ae_hasDerivAt_zero h0
  simpa [c, h.const, k.const, sub_eq_zero] using
    (hC _ right_mem_uIcc).trans (hC _ left_mem_uIcc).symm

omit [WSpace X] in
theorem slide_diameter {b c : ι → X} {D : ℝ}
    (hb : ∀ i j, dist (b i) (b j) ≤ D) (hc : ∀ i j, dist (c i) (c j) ≤ D)
    (s : ℝ) (i j : ι) :
    dist (slide b c s i) (slide b c s j) ≤ D :=
  (dist_chord_le ..).trans ((add_le_add
    (mul_le_mul_of_nonneg_left (hb i j) (sub_nonneg.mpr (step s).prop.2))
    (mul_le_mul_of_nonneg_left (hc i j) (step s).prop.1)).trans_eq (by ring))

omit [WSpace X] in
theorem Tracks.bounded [Finite ι] (ha : Tracks a l r) :
    ∃ D : ℝ, ∀ t ∈ Icc l r, ∀ i j, dist (a t i) (a t j) ≤ D := by
  obtain ⟨c,-,hc⟩ := diameter_bound (a l)
  obtain ⟨d,-,hd⟩ := diameter_bound (a r)
  refine ⟨max c d, fun t ht => ?_⟩
  rcases ht.1.eq_or_lt with h | h
  · rw [← h]; exact fun i j => (hc i j).trans (le_max_left ..)
  rw [ha.slide_to (left_mem_Ico.mpr (h.trans_le ht.2)) ht]
  exact slide_diameter (fun i j => (hc i j).trans (le_max_left ..))
    (fun i j => (hd i j).trans (le_max_right ..)) _

variable [IsSurface S] [CompactSpace S] [Finite ι] [CompleteSpace X] [DiskSpace X]
  [MeromorphicJets.ImmersionExistence] {F : (ι → Port S) → (ι → X) → ℝ}

theorem Rates.ac (h : Rates P F) (hp : Legal P) (hle : l ≤ r) (ha : Tracks a l r) :
    AbsolutelyContinuousOnInterval (F P ∘ a) l r := by
  let := Fintype.ofFinite ι
  obtain ⟨D,hd⟩ := ha.bounded
  choose v hv using ha
  obtain ⟨w,hw,H⟩ := hp.buffer
  let M := (2 * Real.pi * D / w) * ∑ i, v i
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := M.toNNReal)
  rw [uIcc_of_le hle]
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
  apply le_trans (b := M * dist s t)
  · rw [Real.dist_eq]
    refine (h.lip hp (H.width hw) (hd s hs) (hd t ht)).trans_eq ?_
    rw [tsum_fintype, Real.dist_eq, abs_sub_comm]
    simp_rw [fun i => hv i s hs t ht, ← Finset.sum_mul]
    exact (mul_assoc ..).symm
  · rw [Real.coe_toNNReal']
    gcongr
    exact le_max_left ..

omit [WSpace X] [IsSurface S] [CompactSpace S] [CompleteSpace X] [DiskSpace X] [MeromorphicJets.ImmersionExistence] in
theorem Landfall.angle_flux {f : S → X} {p : Port S} {x : X} (h : Landfall f p x) (y : X) :
    flux f p x y = ∫ θ in 0..2 * Real.pi, pair (normal f p x (Circle.exp θ)) (log x y) := by
  rw [h.flux_log, OAI.Analysis.Harmonic.integral_circleMeasure, smul_eq_mul,
    mul_inv_cancel_left₀ (by positivity)]
  simp_rw [Tangent.pair_comm (log x y)]

theorem Rates.balance (h : Rates P F) (hp : Legal P) : Balance P (F P) where
  const := h.const
  value {l r} hle a ha := by
    have hac := h.ac hp hle ha
    refine ⟨hac, (ae_restrict_iff' measurableSet_Icc).mpr ?_⟩
    have hn : ∀ᵐ t : ℝ, t ≠ r := by simp [ae_iff]
    filter_upwards [hn,hac.ae_differentiableAt] with t hn hd ht f hf
    rw [uIcc_of_le hle] at hd
    have ht' : t ∈ Ico l r := ⟨ht.1,ht.2.lt_of_ne hn⟩
    have e := (h.for_tracks ha ht' hf).derivWithin (uniqueDiffWithinAt_Ici _)
    rw [(hd ht).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _)] at e
    simp_rw [ha.forward_eq ht', pair_scale_right _ _ (inv_nonneg.mpr (sub_nonneg.mpr ht.2)),
      intervalIntegral.integral_const_mul, ← fun i => (hf.land hp i).angle_flux]
    rw [tsum_mul_left, ← mul_neg, inv_mul_eq_div, ← e]
    exact (hd ht).hasDerivAt

variable (X) [Nonempty X] [PureSpace X]

theorem Legal.boundaryVariationBounds (hp : Legal P) : BoundaryVariation P X where
  moving ha _ ht i := by
    rw [ha.forward_eq ht i]
    exact ha.velocity ht i
  balance := (hp.rates X).balance hp
  unique h := h.unique (hp.rates X).solve ((hp.rates X).balance hp)
  radius a _ hf i := by
    have h := (hp.rates X).radius i a hf
    rw [OAI.Analysis.Harmonic.integral_circleMeasure, smul_eq_mul, ← mul_assoc,
      show Real.pi * (2 * Real.pi)⁻¹ = 1/2 by field_simp] at h
    simp_rw [(hf.land hp i).speed_eq] at h
    exact h

theorem Motion.of_prerequisites.{u} : Motion.{u} where
  land hp := by intros; apply Filled.land _ hp; assumption
  error hp hc := by intros _ _ _ _ _ _ _ _ hf; exact hc.normal_error hp hf
  boundaryVariationBounds hp X := by intros; exact hp.boundaryVariationBounds X

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
