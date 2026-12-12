module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.CostMinimizer
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Assembling the calibrated ruler

*Arithmetic estimates* §G4. Uniform single-index results, including
comparison to the predicted profile.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.MeshScale

open Vec OAI.NumberTheory.Transcendence.Schanuel.CAT Filter ENNReal MeasureTheory
open scoped Kinetic Topology

variable [Digit] [Kinetic] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}
variable {R k : ℝ}

-- Unlike in our alternative G4 proof, here we need the specified marker and
-- speed-penalty minimizer as such. But we'll still use the interval
-- rollers as competitors (to bound the cost).

private def source (A : Arena) [A.Fold] (t : Therm) (k : ℝ) (v : ℝ) : X A t :=
  (lantern A t).dial (k*v)

private theorem cont_source : Continuous (source A t k) :=
  -- dial orbit continuity, cf. Kinetics.nodeStage
  (nodeStage.cont (lantern A t)).comp (continuous_const.mul continuous_id)

section

variable [IsProbabilityMeasure (alloy R)]

omit [Digit] [Kinetic] in
private theorem compact_integrable (hR : 2 < R) {f : ℝ → ℝ} (h : Continuous f) :
    Integrable f (alloy R) := by
  have h' : IntegrableOn f (Set.Icc (-R) R) (alloy R) :=
    h.continuousOn.integrableOn_compact isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (alloy_ae hR)] at h'

private theorem moment (hR : 2 < R) (y : X A t) :
    Integrable (fun v => dist (source A t k v) y ^ 2) (alloy R) :=
  compact_integrable hR ((cont_source.dist continuous_const).pow 2)

private theorem moment1 (hR : 2 < R) : SurfaceEnergy.IsL1 (alloy R) (source A t k) :=
  ⟨cont_source.aestronglyMeasurable, fun _ =>
    compact_integrable hR (cont_source.dist continuous_const)⟩

-- As in Rolling.average_iff_bary.
private theorem center_iff (hR : 2 < R) (y : X A t) :
    centerPin R k y ↔ y = SurfaceEnergy.bary (alloy R) (source A t k) := by
  constructor
  · intro h
    refine (moment1 hR).eq_bary fun z => ?_
    rw [integral_sub (moment hR _) (moment hR _)]
    exact sub_nonneg.mpr (h z)
  · rintro rfl z
    have h := (moment1 (k := k) hR).variance z
    rw [integral_sub (moment hR _) (moment hR _)] at h
    exact sub_nonneg.mp ((sq_nonneg _).trans h)

private theorem center_mean (hR : 2 < R) :
    ArithmeticOrbits (alloy R) (source A t k) (center R k) :=
  ⟨moment1 hR, (center_iff hR _).mp
    (Classical.epsilon_spec ⟨_, (center_iff hR _).mpr rfl⟩)⟩

end

private theorem center_node (hR : 2 < R) : (center R k : X A t).Maxwell := by
  have := alloy_prob hR
  rw [(center_mean hR).eq]
  change SurfaceEnergy.bary _ _ ∈ nodeStage.D
  exact (moment1 hR).bary_mem nodeStage.complete.isClosed nodeStage.convex
    (.of_forall fun _ => lantern_maxwell.dial _)

theorem center_close (hR : 2 < R) (t : Therm) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {k : ℝ},
      1 ≤ k → (center R k : X A t).Close b k := by
  have := alloy_prob hR
  obtain ⟨a, ha⟩ := lantern_close t
  obtain ⟨b, hb⟩ := StateSpace.dial_close (ι := TwoWire) t.width a R
  refine ⟨b, ?_⟩
  intro A _ _ k hk
  rw [(center_mean hR).eq]
  refine (StateSpace.length_bary (moment1 hR) ?_).1
  filter_upwards [alloy_ae hR] with v hv
  refine hb le_rfl (amplify ha hk) ?_
  have k0 : 0 ≤ k := zero_le_one.trans hk
  rw [abs_mul, abs_of_nonneg k0, max_eq_right hk, mul_comm R]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr hv) k0

private theorem resolves_uniform (hR : 2 < R) (t : Therm) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {k : ℝ},
      1 ≤ k → Resolves k C (center R k : X A t) (stylus R k) := by
  obtain ⟨b, hb⟩ := center_close hR t
  obtain ⟨a, ha⟩ := lantern_close t
  obtain ⟨d, hd⟩ := roll_close a 0 t
  obtain ⟨D, -, hD⟩ := close_diam (ι := TwoWire) t.width b d
  refine ⟨(32*t.width)^2 + D^2, by positivity, ?_⟩
  intro A _ _ k hk
  have k0 := zero_lt_one.trans_le hk
  let x := roll k 0 (lantern A t)
  apply resolves_stylus (x := x) (by positivity) k0 (center_node hR)
  have dx : dist (center R k) x ≤ D * Real.sqrt k :=
    hD le_rfl hk (hb hk) (hd hk (amplify ha hk)).1
  have p : 0 ≤ 32 * t.width / Real.sqrt k := by have := t.width_nonneg; positivity
  have sx : speed x ≤ ENNReal.ofReal _ :=
    (Speed.atA.dial_iff p).mp ⟨p, fun s => by
      simpa only [StateSpace.dial_zero, sub_zero] using
        (roll_slow (A := A) (t := t) (C := 0) lantern_maxwell (tame ha) k0 s 0)⟩
  rw [cost, add_div, ofReal_add (by positivity) (by positivity)]
  apply add_le_add
  · exact (pow_le_pow_left' sx 2).trans_eq (by rw [← ofReal_pow p, div_pow, Real.sq_sqrt k0.le])
  · apply ofReal_le_ofReal
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg dx 2) (by positivity)).trans_eq
    rw [mul_pow, Real.sq_sqrt k0.le]
    field_simp

-- Ceiling convention. Cf. FullBand.DigitTailLaws (floor): tick/tail laws.
private theorem marker (t : Therm) :
    ∃ M : ℝ, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] (s : ℝ),
      dist ((lantern A t).dial s).val (paint A t (switch t s)) ≤ M := by
  obtain ⟨a, ha⟩ := lantern_close t
  obtain ⟨K, hK⟩ := StateSpace.tail_bounds (ι := TwoWire) t.width a
  refine ⟨100 * t.width * Real.log Digit.val + K, ?_⟩
  intro A _ _ s
  have p := Speed.atA.local_dial (A := A) lantern_maxwell (tame ha)
  rw [paint_switch]
  apply (dist_triangle _ ((lantern A t).dial (line (notch s))).val _).trans
  apply add_le_add
  · rw [StateSpace.isometry_val.dist_eq]
    apply (MoreSpeed.atA.dial_dist p ..).trans
    rw [abs_sub_comm, abs_of_nonneg (notch_gap s).1]
    exact mul_le_mul_of_nonneg_left (notch_gap s).2 p.1
  · obtain ⟨l, r⟩ := StateSpace.close_tails_zero (ha (A := A))
    rw [line, ← Digit.log_tick_eq]
    simpa only [zero_add] using (hK le_rfl).2 (StateSpace.tails_tick l (notch s)) (StateSpace.tails_tick r (notch s))

-- FTC part as in Kinetics.osc.
private theorem tracks {w : X A t} (hw : w.Maxwell) (h : speed w ≠ ⊤) :
    Tracks w := by
  let d (a : X A t) (s : ℝ) := dist (w.dial s) a
  let g (a : X A t) (s : ℝ) := (d a s) ^ 2
  have lip : LipschitzWith (speed w).toNNReal (fun s => w.dial s) :=
    LipschitzWith.of_dist_le_mul (MoreSpeed.atA.dial_dist (Speed.atA.bound_speed h))
  have dl (a : X A t) : LipschitzWith _ (d a) := (LipschitzWith.dist_left a).comp lip
  have ac (a : X A t) (k : ℝ) : AbsolutelyContinuousOnInterval (g a) 0 k := by
    have dd : AbsolutelyContinuousOnInterval (d a) 0 k :=
      (dl a).lipschitzOnWith.absolutelyContinuousOnInterval
    simp only [g, pow_two]
    exact dd.mul dd
  have ae (a : X A t) : ∀ᵐ s, DifferentiableAt ℝ (g a) s := by
    exact (dl a).ae_differentiableAt_real.mono fun _ hs => hs.pow 2
  refine ⟨hw.dial, fun s => ?_, ?_, ?_, ?_⟩
  · exact ⟨_, Speed.atA.pair_self (hw.dial _)
      (Speed.atA.bound_speed (by rwa [MoreSpeed.atA.speed_dial]))⟩
  · intro a b
    filter_upwards [ae a, ae b] with s h1 h2
    exact ⟨_, _, h1.hasDerivAt, h2.hasDerivAt,
      congrArg Neg.neg (h1.hasDerivAt.sub h2.hasDerivAt).deriv⟩
  · intro a b k
    exact ((ac a k).sub (ac b k)).intervalIntegrable_deriv.neg
  · intro a b k
    change ∫ s in (0 : ℝ)..k, -deriv (g a - g b) s = _
    rw [intervalIntegral.integral_neg, ((ac a k).sub (ac b k)).integral_deriv_eq_sub, cross]
    simp only [Pi.sub_apply, g, d]
    ring

private theorem center_profile {M : ℝ} (hR : 2 < R) (hk : 0 < k)
    (mark : ∀ s, dist ((lantern A t).dial s).val (paint A t (switch t s)) ≤ M)
    (s : ℝ) :
    ∀ᶠ n in atTop, dist ((center R k).dial s).val (daub A t (wave t (wash R) k s) n) ≤ M := by
  have := alloy_prob hR
  have iso : Isometry fun x : X A t => (x.dial s).val := StateSpace.isometry_val.comp (StateSpace.isometry_dial s)
  have h := (center_mean (k := k) hR).map iso
  refine source_control _ hR hk s h fun v => ?_
  rw [source, ← StateSpace.dial_add]
  exact mark _

variable [Arena.Facts]

theorem calibrated (hR : 2 < R) (ht : 0 < t.width) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {k : ℝ}, 1 ≤ k →
      Calibrated R k C (paletteMap A t) (center R k) (stylus R k) ∧
      dist (center R k) (stylus R k : X A t) ≤ C * Real.sqrt k := by
  have := alloy_prob hR
  obtain ⟨L, hl, res⟩ := resolves_uniform hR t
  obtain ⟨M, mark⟩ := marker t
  let C := max (max L (2 * Real.sqrt L)) (max M (M + (layerBond t + 1)))
  have hL : L ≤ C := le_max_of_le_left (le_max_left ..)
  have h2 : 2 * Real.sqrt L ≤ C := le_max_of_le_left (le_max_right ..)
  refine ⟨C, hl.trans hL, ?_⟩
  intro A _ _ k hk
  have k0 := zero_lt_one.trans_le hk
  have hw := res (A := A) hk
  refine ⟨?_, (hw.near hl k0).trans
    (mul_le_mul_of_nonneg_right ((le_mul_of_one_le_left (by positivity)
      (by norm_num : (1:ℝ) ≤ 2)).trans h2) (by positivity))⟩
  constructor
  · exact palette A t
  · refine ⟨inferInstance, moment hR, center_node hR, fun y => ?_,
      hw.node, hw.least, hw.unique k0⟩
    rw [center_iff hR, (center_mean hR).eq]
  · apply tracks hw.node
    exact fun e => (hw.low.trans_lt ofReal_lt_top).ne
      (ENNReal.pow_eq_top_iff.mpr ⟨e, by decide⟩)
  · exact fun s => (mark (A := A) s).trans (le_max_of_le_right (le_max_left ..))
  · exact trace_l2 t hR k0
  · exact fun s => (hw.profile R M hR (center_profile hR k0 mark) s).trans
      (le_max_of_le_right (le_max_right ..))
  · exact div_ne_zero (neg_ne_zero.mpr ht.ne') (by linarith only [hR])
  · exact hw.low.trans (ofReal_le_ofReal (by gcongr))
  · intro s y B r hr h
    have hB : 0 ≤ B := nonneg_of_mul_nonneg_left
      (nonneg_of_mul_nonneg_left (dist_nonneg.trans h) (by positivity)) hr
    exact (hw.support hl k0 s y B r h).trans (by gcongr)

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.MeshScale
