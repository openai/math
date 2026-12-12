module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.SweepOscillation
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Averages

/-!
# Barycenters of finite paint; the profile source

*Arithmetic estimates* §G4. Barycenter computations needed for the recurrence comparison.
We can do these on the finite-band paints.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.MeshScale

open SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter MeasureTheory
open scoped unitInterval ENNReal

section ArithmeticOrbits

variable {Ω : Type*} [MeasurableSpace Ω]
variable {M N : Type*} [MetricSpace M] [MetricSpace N]

structure ArithmeticOrbits (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → M) (x : M) : Prop where
  isL1 : IsL1 μ f
  eq : x = bary μ f

variable [Space M] [CompleteSpace M] [Space N] [CompleteSpace N]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem ArithmeticOrbits.compare {f g : Ω → M} {x y : M} (hx : ArithmeticOrbits μ f x) (hy : ArithmeticOrbits μ g y) :
    dist x y ≤ ∫ i, dist (f i) (g i) ∂μ := by
  rw [hx.eq, hy.eq]
  exact hx.isL1.dist_bary hy.isL1

theorem ArithmeticOrbits.map {f : Ω → M} {x : M} (hx : ArithmeticOrbits μ f x) {g : M → N} (h : Isometry g) :
    ArithmeticOrbits μ (fun i => g (f i)) (g x) :=
  ⟨hx.isL1.map h.lipschitzWith, by rw [hx.eq]; exact hx.isL1.isometry_bary h⟩

open scoped Alphabet

variable [Digit] {A : Arena} {U V : Type}

private theorem ArithmeticOrbits.pack {x : A U} {y : A V} {f : Ω → A U} {g : Ω → A V}
    (hx : ArithmeticOrbits μ f x) (hy : ArithmeticOrbits μ g y) :
    ArithmeticOrbits μ (fun i => f i ⊠ g i) (x ⊠ y) :=
  ⟨Arena.isL1_pack hx.isL1 hy.isL1, by rw [Arena.bary_pack hx.isL1 hy.isL1, hx.eq, hy.eq]⟩

private theorem mean_anchor (A : Arena) (U : Type) [Alphabet U] {f : Ω → ℝ} (hf : Integrable f μ) :
    ArithmeticOrbits μ (fun i => A.anchor U (f i)) (A.anchor U (∫ i, f i ∂μ)) := by
  have lip : LipschitzWith ⟨√(width U), Real.sqrt_nonneg _⟩ (A.anchor U) :=
    .of_dist_le_mul fun _ _ => by rw [A.dist_anchor, mul_comm]; exact le_rfl
  have h : IsL1 μ (fun i => A.anchor U (f i)) := (IsL1.real hf).map lip
  refine ⟨h, h.jensen hf (fun x s => A.anchor U s = x)
    (isClosed_eq (lip.continuous.comp continuous_snd) continuous_fst)
    ?_ (Eventually.of_forall fun _ => rfl)⟩
  rintro _ s _ u rfl rfl t
  -- cf. D.CapProof.anchor_chord, now with SurfaceEnergy.real_chord API
  rw [← real_chord]
  apply eq_chord <;> simp [Arena.dist_anchor, mul_assoc]

private theorem mean_hue (A : Arena) (f : Ω → Trace) (g : Trace)
    (hf : ∀ j, Integrable (fun i => f i j) μ) (hg : ∀ j, g j = ∫ i, f i j ∂μ) (J : Region) :
    ArithmeticOrbits μ (fun i => hue A J (f i)) (hue A J g) := by
  induction n : J.len using Nat.strong_induction_on generalizing J with
  | h n ih =>
  by_cases h : 1 < J.len
  · let p := cut J (J.lo+1)
    simp only [hue_splice A p]
    have l := ih _ (n ▸ (smaller h).1) _ rfl
    have r := ih _ (n ▸ (smaller h).2) _ rfl
    exact (l.pack r).map (isometry_run (X := A) p.split.symm)
  · have hu u : hue A J u = A.anchor _ (u J.lo) := by rw [hue, dite_eq_right h]
    simp only [hu, hg]
    exact mean_anchor A _ (hf J.lo)

theorem mean_daub [AmbientSpace.AmbientFacts] (A : Arena) [A.FlagInterpolation] [A.Fold] (t : Therm)
    (f : Ω → Trace) (g : Trace) (n : ℕ)
    (hf : ∀ j, Integrable (fun i => f i j) μ) (hg : ∀ j, g j = ∫ i, f i j ∂μ) :
    ArithmeticOrbits μ (fun i => daub A t (f i) n) (daub A t g n) :=
  (mean_hue A f g hf hg _).map (AmbientSpace.isometry_embed _)

end ArithmeticOrbits

variable {R : ℝ}

open Set

theorem alloy_prob (hR : 2 < R) : IsProbabilityMeasure (alloy R) where
  measure_univ := by
    rw [alloy, Measure.smul_apply, smul_eq_mul, Measure.add_apply, Measure.add_apply,
        Measure.restrict_apply_univ, Real.volume_Icc, measure_univ, measure_univ,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by linarith) (by norm_num),
        ← ENNReal.ofReal_add (by linarith) (by norm_num),
        show R - -R + 1 + 1 = 2*R+2 by ring, ENNReal.ofReal_one]
    exact ENNReal.inv_mul_cancel ((ENNReal.ofReal_pos.mpr (by linarith)).ne') ENNReal.ofReal_ne_top

theorem alloy_ae (hR : 2 < R) : ∀ᵐ v ∂alloy R, v ∈ Icc (-R) R := by
  unfold alloy
  apply Eventually.filter_mono (Measure.ae_smul_measure_le _)
  rw [ae_add_measure_iff, ae_add_measure_iff, ae_dirac_eq, ae_dirac_eq,
      eventually_pure, eventually_pure]
  exact ⟨⟨ae_restrict_mem measurableSet_Icc, left_mem_Icc.mpr (by linarith)⟩,
    right_mem_Icc.mpr (by linarith)⟩

theorem alloy_real (hR : 2 < R) (x : ℝ) : (alloy R).real (Iic x) = wash R x := by
  have := alloy_prob hR
  unfold wash
  split
  next h =>
    have e : Iic x =ᵐ[alloy R] (∅ : Set ℝ) :=
      (alloy_ae hR).mono fun _ hv =>
        propext ⟨fun hy => ((h.trans_le hv.1).not_ge hy).elim, False.elim⟩
    rw [measureReal_congr e, measureReal_empty]
  next h =>
    split
    next h' =>
      have eq : Iic x ∩ Icc (-R) R = Icc (-R) x :=
        Set.ext fun _ => ⟨fun e => ⟨e.2.1, e.1⟩, fun e => ⟨e.2, e.1, e.2.trans h'.le⟩⟩
      rw [Measure.real_def, alloy, Measure.smul_apply, smul_eq_mul, Measure.add_apply,
          Measure.add_apply, Measure.restrict_apply measurableSet_Iic, eq, Real.volume_Icc,
          Measure.dirac_apply_of_mem (mem_Iic.mpr (le_of_not_gt h)),
          Measure.dirac_apply, indicator_of_notMem (mt mem_Iic.mp h'.not_ge),
          add_zero, sub_neg_eq_add, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by linarith)
            (by norm_num), ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal
            (by linarith), ENNReal.toReal_ofReal (by linarith), inv_mul_eq_div]
    next h' =>
      have e : Iic x =ᵐ[alloy R] univ :=
        (alloy_ae hR).mono fun _ hv =>
          propext ⟨fun _ => trivial, fun _ => hv.2.trans (le_of_not_gt h')⟩
      rw [measureReal_congr e, probReal_univ]

variable [Digit] (t : Therm) {k : ℝ}

private theorem wash_mean (hR : 2 < R) (hk : 0 < k) (s : ℝ) (j : ℤ) :
    Integrable (fun v => switch t (s+k*v) j) (alloy R) ∧
    wave t (wash R) k s j = ∫ v, switch t (s+k*v) j ∂(alloy R) := by
  have := alloy_prob hR
  have e (v : ℝ) : switch t (s+k*v) j =
      t.l + (Iic (point k s j)).indicator (fun _ => t.width) v := by
    simp only [switch, indicator, mem_Iic, point, le_div_iff₀ hk, le_sub_iff_add_le',
        mul_comm v k]
    split
    · rw [Therm.width]; ring
    · rw [add_zero]
  simp only [e]
  have h := (integrable_const (μ := alloy R) t.width).indicator
    (measurableSet_Iic (a := point k s j))
  refine ⟨(integrable_const _).add h, ?_⟩
  rw [integral_add (integrable_const _) h, integral_const, probReal_univ, one_smul,
      integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, alloy_real hR,
      mul_comm, wave]

open AmbientSpace

variable [AmbientFacts] {A : Arena} [A.FlagInterpolation] [A.Fold]

private theorem uniform_switch (A : Arena) [A.FlagInterpolation] [A.Fold] (a b : ℝ) :
    ∀ᶠ n in atTop, ∀ u ∈ Icc a b, daub A t (switch t u) n = paint A t (switch t u) := by
  have mono : Monotone notch := fun _ _ h =>
    Int.ceil_mono (div_le_div_of_nonneg_right h log_pos.le)
  filter_upwards [eventually_ge_atTop (-notch a).toNat, eventually_ge_atTop (notch b).toNat]
    with n left right u hu
  have lo := mono hu.1
  have hi := mono hu.2
  rw [daub, hue_switch, paint_switch]
  exact (steps_embed _ (B := strip (Region.radius n))
    (fun _ => show -(n:ℤ) ≤ notch u by omega)
    (fun _ => show notch u ≤ (n:ℤ) by omega)).symm

theorem source_control {C : ℝ} [IsProbabilityMeasure (alloy R)] (hR : 2 < R)
    (hk : 0 < k) (s : ℝ) {z : ℝ → AmbientSpace A t TwoWire} {x : AmbientSpace A t TwoWire}
    (hx : ArithmeticOrbits (alloy R) z x)
    (hz : ∀ v, dist (z v) (paint A t (switch t (s+k*v))) ≤ C) :
    ∀ᶠ n in atTop, dist x (daub A t (wave t (wash R) k s) n) ≤ C := by
  filter_upwards [uniform_switch t A (s+k*(-R)) (s+k*R)] with n hn
  have hm := mean_daub A t _ _ n (fun j => (wash_mean t hR hk s j).1)
    (fun j => (wash_mean t hR hk s j).2)
  apply (hx.compare hm).trans
  refine (integral_mono_ae (hx.isL1.dist_int hm.isL1) (integrable_const C) ?_).trans (by simp)
  filter_upwards [alloy_ae hR] with v hv
  rw [hn]
  · exact hz v
  · constructor
    · gcongr; exact hv.1
    · gcongr; exact hv.2

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.MeshScale
