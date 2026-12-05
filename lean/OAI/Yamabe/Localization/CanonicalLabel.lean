module
public import OAI.Yamabe.Localization.CanonicalSolution
public import OAI.Yamabe.Localization.CanonicalLines
public import OAI.Yamabe.TorusCap.Marking.Restriction
public import OAI.Yamabe.TorusCap.DiskBundle.Space
public import OAI.Yamabe.Localization.InitialCore
import OAI.Yamabe.Manifolds.Bundle.GaugeTransform
import OAI.Yamabe.Manifolds.Lie.LogDerivative
import OAI.Yamabe.Monopole.SpinCorrection
import OAI.Yamabe.Monopole.AlmostKahlerAdapted
import OAI.Yamabe.Localization.CoreChart
public import OAI.Yamabe.TorusCap.Marking.LabelData
public import OAI.Yamabe.TorusCap.Chambers.Labels
import OAI.Yamabe.Localization.LiftedHolonomy
import OAI.Yamabe.Manifolds.ChartCalculus

namespace OAI

/-!
# Calculation on the initial core

In physical coordinates the calibration has standard coframe
and α vanishes on the core; while the cap coframe differs by a known
rotation `R`. Hence in this cap framing:

* Along the core the canonical gauge connection has contributions only
  from the logarithmic derivative of `R`.
* The deck symmetry is given by the sheet element conjugated by split of `R`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8
@[expose] public noncomputable section

namespace Yamabe.Localization.InitialSolution.Canonical
open Monopole Manifolds
open Monopole.CalibratedOrbit (regularOrbit)
open scoped Yamabe.NormedInstances

open Set Filter Topology TorusCap Holonomy TorusCap.Marking Clutching.MarkedFillings
open scoped Real

/-- Change of coframe from physical standard to cap. -/
def R (M : TangentialFrame) (w : E4) : SO4 := Spin4.rot (twist (d M w))

private def vel : Manifolds.Lie SO4 := (π • ImaginaryQuaternion.Z, -π • ImaginaryQuaternion.Z)

private def step (s : ℝ) : SO4 := Manifolds.Lie.exp SO4 (s • vel)

private lemma inv_R (M : TangentialFrame) :
    (R M)⁻¹ = fun w => (Spin4.rot switch)⁻¹ * step (d M w) := by
  funext w
  rw [Pi.inv_apply, R, twist, map_mul, mul_inv_rev, step, mul_right_inj, inv_eq_iff_eq_inv]
  rw [← Lie.exp_neg, SO4.exp_def]
  rw [Sp1.diag_exp, Sp1.diag_exp]
  congr 1
  apply Prod.ext
  · change Sp1.exp _ = Sp1.exp (-(d M w • π • ImaginaryQuaternion.Z))
    rw [neg_mul, mul_comm π, neg_smul, smul_smul]
  · change Sp1.exp _ = Sp1.exp (-(d M w • (-π) • ImaginaryQuaternion.Z))
    rw [smul_smul, mul_neg, neg_smul, neg_neg, mul_comm π]

private lemma smooth_step : Smooth ⊤ step :=
  (Lie.smooth_exp _).comp (smooth_id.smul smooth_const)

lemma smooth_d (M : TangentialFrame) : Smooth ⊤ (d M) :=
  .of_contDiff (d M).contDiff

lemma smooth_R (M : TangentialFrame) : Smooth ⊤ (R M) := by
  have h : Smooth ⊤ (R M)⁻¹ := by
    rw [inv_R]
    exact smooth_const.gmul (smooth_step.comp (smooth_d M))
  rw [← inv_inv (R M)]
  exact h.ginv

open scoped LieCharts in
private lemma d_R (M : TangentialFrame) (w v : E4) :
    Lie.logDerivative (R M)⁻¹ w v = d M v • vel := by
  have hs := smooth_step.of_le (show (1 : ℕ∞) ≤ ⊤ from le_top)
  have hd := (smooth_d M).of_le (show (1 : ℕ∞) ≤ ⊤ from le_top) w
  rw [inv_R]
  change Lie.logDerivative (fun x => _ * (step ∘ (d M)) x) w v = _
  rw [Lie.logDerivative_mul_apply smoothAt_const ((hs _).comp hd)]
  unfold Lie.logDerivative
  rw [diff_const, zero_apply, map_zero, zero_add, diff_comp (hs _) hd,
    diff_selfModel (d M), (d M).hasFDerivAt.fderiv]
  exact Lie.logDerivative_exp_smul_apply _ _ _ _

/-- In standard twisted almost-Kähler presentation the diagonal contribution is zero, so after
changing frame only the log-derivative of `R` survives. -/
private lemma gauge_R (M : TangentialFrame) (w v : E4) (c : Connection E4 SO4)
    (hc : SO4.posProj (c w v) = 0) :
    diagonal.dLie ((1 : Bundle E4 SO4).gauge 1 (R M) c w v) = (π * d M v) • regularOrbit.grade := by
  have hz := diagonal_dLie (c w v) (a := 0) (by rw [hc, zero_smul])
  unfold Bundle.gauge
  rw [Bundle.one_gaugeWithin]
  change diagonal.dLie (Lie.Ad SO4 (R M w) (c w v) + Lie.logDerivative (R M)⁻¹ w v) = _
  rw [map_add, diagonal.dLie_Ad, hz, zero_smul, map_zero, zero_add,
    d_R, map_smul, diagonal_dLie _ (a := π) rfl,
    smul_smul, mul_comm _ π]

venue X E4

variable {P : Bundle X SO4} {q : Equation X} {a : X → TwistedAlmostKahler E4}

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
/-- Core identities after pulling back to the physical chart. -/
private lemma chart_calc (h : AlmostKahlerEndpoint P q a)
    {M : TangentialFrame} {w : E4} {f : E4 → X} (hf : SmoothAt ⊤ f w) (hi : (diff f w).IsInvertible)
    {k : E4 → SO4} (hk : (P.pull f).SmoothBundleMapAt 1 ⊤ k w)
    {o : Orientation E4} {g : Riemannian E4} {α : Form E4 ℝ 1} {e : Solder E4 E4}
    (hp : TwistedAlmostKahler.Presents o g (TwistedAlmostKahler.mpull f a) e α w)
    (hz : α w = 0)
    (he : q.solderForm.pull f =ᶠ[𝓝 w] e.rotate (k⁻¹ * R M)) :
    (∀ v, diagonal.dLie ((P.pull f).gauge 1 k (Connection.pull f q.rotationConnection) w v)
      = (π * d M v) • regularOrbit.grade) ∧
    SpinGaugeGroup.split (k w) * gauge q a (f w) * (SpinGaugeGroup.split (k w))⁻¹ =
      SpinGaugeGroup.split (R M w) * deck₀ * (SpinGaugeGroup.split (R M w))⁻¹ := by
  let t := k⁻¹ * R M
  have hkt : k * t = R M := mul_inv_cancel_left ..
  constructor
  · -- Gauge connection
    have ht : Bundle.SmoothBundleMapAt 1 (P.pull f) ⊤ t w :=
      hk.inv.mul ((Bundle.smoothFrameAt_one.mpr (smooth_R M w)).smoothBundleMapAt)
    have hb := (h.bundle _).pull hf
    have se : (1 : Bundle E4 SO4).SmoothSolderAt ⊤ e w := by
      rw [Bundle.SmoothSolderAt, Bundle.push_one]
      refine ⟨hp.theta, ?_⟩
      exact (hp.local_match.mono (fun y hy => hy.inv)).filter_mono nhdsWithin_le_nhds
    let c := TwistedAlmostKahler.conn 1 e (TwistedAlmostKahler.mpull f a)
    have hc : Connection.pull f q.rotationConnection w = Bundle.gaugeWithin 1 (P.pull f) t c univ w := by
      rw [h.alpha, ← TwistedAlmostKahler.conn_pull a (h.bundle _) (h.theta _) hf hi,
        TwistedAlmostKahler.conn_congr he rfl]
      exact TwistedAlmostKahler.conn_rotate _ Bundle.regularAt_one se hb ht
    intro v
    unfold Bundle.gauge
    rw [Bundle.gaugeWithin_congr_right hc,
      Bundle.gaugeWithin_gaugeWithin (mem_univ _) uniqueDiffOnLeaves_univ Bundle.regularAt_one
        (hb.of_le le_top) Bundle.regularAt_one (ht.of_le le_top) (hk.of_le le_top), hkt]
    refine gauge_R M w v c ?_
    unfold c
    rw [hp.conn_one, hz]
    change (- (0 : ℝ) / 2) • ImaginaryQuaternion.Z = 0
    simp
  · -- Gauge symmetry
    have hew : TwistedAlmostKahler.inFrame (q.solderForm.pull f w) (t w) = e w := by
      rw [he.eq_of_nhds]
      apply ContinuousLinearMap.ext
      intro v
      change SO4.val (t w)⁻¹ (SO4.val (t w) (e w v)) = _
      rw [map_inv]
      exact (SO4.val (t w)).symm_apply_apply _
    have ha : TwistedAlmostKahler.Adapted (a (f w)) (q.solderForm (f w)) (t w) :=
      (TwistedAlmostKahler.adapted_pull_iff hi).mp (hp.adapted hew)
    rw [gauge, deck_eq (h.regular _) ha, ← hkt, Pi.mul_apply, map_mul, mul_inv_rev]
    simp only [mul_assoc]

/-- Split marking. -/
def mark (r : DiskBundle → SO4) : DiskBundle → SpinGaugeGroup := SpinGaugeGroup.split ∘ r

variable {j : DiskBundle → X} {r : DiskBundle → SO4}

omit [TopologicalSpace X] [Space X] [Model X E4] [MeasurableSpace X] [T2Space X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem isMark (hr : (P.pull j).SmoothBundleMap 1 ⊤ r) :
    IsMark j r (B P) (mark r) := by
  have hm := hr.push SpinGaugeGroup.split
  rw [Bundle.push_one] at hm
  exact ⟨hm, fun _ => SpinGaugeGroup.rot_split _⟩

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
private lemma cap_A (hr : (P.pull j).SmoothBundleMap 1 ⊤ r) :
    (restriction j (B P) (mark r) (configuration q a)).A =
      Connection.push diagonal ((P.pull j).gauge 1 r (Connection.pull j q.rotationConnection)) := by
  have iadj : (1 : Bundle DiskBundle SpinGaugeGroup).adjointGaugeBundle = (1 : Bundle DiskBundle SO4).push diagonal := by
    rw [Bundle.adjointGaugeBundle, Bundle.push_one, Bundle.push_one]
  funext y
  change ((P.pull j).push diagonal).gaugeWithin (1 : Bundle DiskBundle SpinGaugeGroup).adjointGaugeBundle
    (diagonal ∘ r) (Connection.pullWithin j univ (Connection.push diagonal q.rotationConnection)) univ y = _
  rw [iadj, Connection.pullWithin_push]
  exact Bundle.gaugeWithin_push _ (mem_univ _) uniqueDiffOnLeaves_univ (hr.of_le le_top y) _

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
private lemma pull_cap_A (hj : Smooth ⊤ j) (hr : (P.pull j).SmoothBundleMap 1 ⊤ r)
    {u : E4 → DiskBundle} {w : E4} (hu : SmoothAt ⊤ u w) (v : E4) :
    Connection.pull u (restriction j (B P) (mark r) (configuration q a)).A w v =
      diagonal.dLie ((P.pull (j ∘ u)).gauge 1 (r ∘ u) (Connection.pull (j ∘ u) q.rotationConnection) w v) := by
  rw [cap_A hr]
  unfold Connection.pull Bundle.gauge
  rw [Connection.pullWithin_push, Connection.push_apply, ContinuousLinearMap.comp_apply,
    ← Bundle.gaugeWithin_pullWithin (mem_univ _) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ (hu.of_le le_top)
      (mapsTo_univ _ _) (hr.of_le le_top _),
    Bundle.gaugeWithin_congr_right
      (Connection.pullWithin_comp (mem_univ _) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ (hj.of_le le_top _)
        (hu.of_le le_top) (mapsTo_univ _ _) q.rotationConnection).symm]
  rfl

/-- Output for holonomy and winding. -/
structure CoreConnectionFormula (z : Configuration DiskBundle) (g : DiskBundle → SpinGaugeGroup)
    (M : TangentialFrame) : Prop where
  conn : ∀ w, (channels w).1 = 0 → ∀ v,
    Connection.pull (coreMap M) z.A w v = (π * d M v) • regularOrbit.grade
  deck : ∀ w, (channels w).1 = 0 →
    g (coreMap M w) = SpinGaugeGroup.split (R M w) * deck₀ * (SpinGaugeGroup.split (R M w))⁻¹

lemma sa_core (M : TangentialFrame) {w : E4} (hw : (channels w).1 = 0) :
    SmoothAt ⊤ (coreMap M) w :=
  coreMap_sa M (by simp [tube, hw])

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
theorem AlmostKahlerEndpoint.coreLaw {o : Orientation X} {b : HybridGeometry X}
    (h : AlmostKahlerEndpoint P q b.kahlerData)
    (hj : Smooth ⊤ j) (hr : (P.pull j).SmoothBundleMap 1 ⊤ r)
    (hb : InitialCore o b j ((q.solderForm.pull j).rotate r)) :
    ∃ M, CoreConnectionFormula (restriction j (B P) (mark r) (configuration q b.kahlerData))
      (capGauge j (mark r) (mark r) (gauge q b.kahlerData)) M := by
  obtain ⟨M, α, hM⟩ := hb
  let u := coreMap M
  have main (w) (hw : (channels w).1 = 0) :
      (∀ v, Connection.pull u (restriction j (B P) (mark r) (configuration q b.kahlerData)).A w v
        = (π * d M v) • regularOrbit.grade) ∧
      capGauge j (mark r) (mark r) (gauge q b.kahlerData) (u w)
        = SpinGaugeGroup.split (R M w) * deck₀ * (SpinGaugeGroup.split (R M w))⁻¹ := by
    have hu : SmoothAt ⊤ u w := sa_core M hw
    obtain ⟨hf, hi, hp, hz, he⟩ := hM w hw
    simp_rw [pull_cap_A hj hr hu]
    refine chart_calc h hf hi ((hr _).pull hu) hp hz ?_
    filter_upwards [he, hu.eventually] with y hey huy
    apply ContinuousLinearMap.ext
    intro v
    have hr1 : SO4.val (r (u y))
        (q.solderForm (j (u y)) (diff j (u y) (diff u y v))) =
        SO4.val (R M y) v :=
      (hey v).trans (val_twist _ v).symm
    change q.solderForm (j (u y)) (diff (j ∘ u) y v) =
      SO4.val ((r (u y))⁻¹ * R M y) v
    rw [diff_comp (hj.of_le le_top _) (huy.of_le le_top),
      ContinuousLinearMap.comp_apply, map_mul, map_inv]
    exact (SO4.val (r (u y))).eq_symm_apply.mpr hr1
  exact ⟨M, fun w hw => (main w hw).1, fun w hw => (main w hw).2⟩

end Yamabe.Localization.InitialSolution.Canonical

end
end OAI

namespace OAI

/-!
# Holonomy label and sheet symmetry

Exact lifted calculations on the core longitude loops.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8
@[expose] public noncomputable section

namespace Yamabe.Localization.InitialSolution.Canonical
open Monopole Manifolds
open Monopole.CalibratedOrbit (regularOrbit)
open scoped Yamabe.NormedInstances

open TorusCap TorusCap.Marking TorusCap.Chambers Holonomy
open scoped Real

variable {z : Configuration DiskBundle} {g : DiskBundle → SpinGaugeGroup} {M : TangentialFrame}

private lemma holonomy_line (h : CoreConnectionFormula z g M) (v : ℝ × ℝ) :
    liftedHolonomy z.A (coreMap M ∘ line M v) =
      Lie.exp UniversalGaugeCover (-((π * v.1) • regularOrbit.grade)) := by
  apply liftedHolonomy_const
  intro t ht
  have hu : UniqueDiffOnLeaves (Set.Icc (0 : ℝ) 1) := uniqueDiffOnLeaves_selfModel.mpr (uniqueDiffOn_Icc zero_lt_one)
  have hf : SmoothAt 1 (coreMap M) (line M v t) := (sa_core M (line_normal ..)).of_le le_top
  have hl : SmoothAt 1 (line M v) t := Smooth.of_contDiff (line M v).contDiff t
  rw [diffWithin_eq_diff ht hu (hf.comp hl), diff_comp hf hl, diff_selfModel (line M v),
    (line M v).hasFDerivAt.fderiv]
  change Connection.pull (coreMap M) z.A (line M v t) (line M v 1) = _
  rw [h.conn _ (line_normal ..), d_line, one_mul]

private lemma exp_grade :
    Lie.exp UniversalGaugeCover (-((π * (1 / 2)) • regularOrbit.grade)) = Label.liftedExponential (-active₂) := by
  rw [Label.liftedExponential]
  apply UniversalGaugeCover.ext
  · intro i
    have hi : active₂ i.castSucc = 1 / 4 := by fin_cases i <;> rfl
    rw [UniversalGaugeCover.pr_exp, map_neg, map_smul, pr_grade, ← neg_smul, UniversalGaugeCover.pr_mk]
    unfold TorusAngles.diag
    rw [Pi.neg_apply, hi, Real.fourierChar_apply', Sp1.diag_exp,
      show 2 * π * -(1 / 4) = -(π * (1 / 2)) by ring]
    rfl
  · rw [UniversalGaugeCover.last_exp, map_neg, map_smul, last_grade, UniversalGaugeCover.last_mk]
    simp [active₂]

theorem CoreConnectionFormula.liftPair (h : CoreConnectionFormula z g M) :
    Label.liftedHolonomy z = (Label.liftedExponential (-active₂), 1) := by
  rw [Label.liftedHolonomy, loop_A M, loop_B M, holonomy_line h, holonomy_line h]
  rw [exp_grade]
  simp

/-- Chosen lifted conjugated deck element. -/
private def D (s : ℝ) : UniversalGaugeCover := UniversalGaugeCover.mk (flipped s) 0

private lemma continuous_D : Continuous D :=
  UniversalGaugeCover.continuous_mk continuous_flipped continuous_const

private lemma split_D (s : ℝ) :
    SpinGaugeGroup.split (Spin4.rot (twist s)) * deck₀ * (SpinGaugeGroup.split (Spin4.rot (twist s)))⁻¹ =
      SpinGaugeGroup.gauge (UniversalGaugeCover.toGau0 (D s)) := by
  let p := CoveringGaugeGroup.mk (fun _ => (twist s).1) 1
  have hp : p * sheet = UniversalGaugeCover.toLift0 (D s) * p := by
    apply CoveringGaugeGroup.ext
    · intro i; simp [p, D, flipped]
    · simp [D, sheet]
  rw [mul_inv_eq_iff_eq_mul, SpinGaugeGroup.split_rot, ← SpinGaugeGroup.spin_mul_gauge, deck₀,
    mul_assoc, ← map_mul, ← map_mul, hp, map_mul, map_mul,
    ← mul_assoc, (SpinGaugeGroup.commute ..).eq, mul_assoc]
  rfl

private lemma D_half : (D 0)⁻¹ * D (1 / 2) = Label.centralInvolution := by
  rw [inv_mul_eq_iff_eq_mul]
  unfold D Label.centralInvolution
  apply UniversalGaugeCover.ext
  · intro i
    rw [map_mul, UniversalGaugeCover.pr_mk, UniversalGaugeCover.pr_mk, UniversalGaugeCover.pr_mk, flipped_half]
    fin_cases i <;> simp
  · simp

private lemma wind_line (h : CoreConnectionFormula z g M) (v : ℝ × ℝ) :
    UniversalGaugeCover.wind (fun s => SpinGaugeGroup.vert (g ((coreMap M ∘ line M v) s))) =
      (D 0)⁻¹ * D v.1 := by
  rw [UniversalGaugeCover.wind_of_lift (g := fun s => D ((s : ℝ) * v.1))
    (continuous_D.comp (continuous_subtype_val.mul continuous_const))]
  · simp
  · intro s
    rw [Function.comp_apply, h.deck _ (line_normal ..), R, d_line, split_D, SpinGaugeGroup.vert_gauge]

theorem CoreConnectionFormula.windPair (h : CoreConnectionFormula z g M) :
    Label.windingPair g = (Label.centralInvolution, 1) := by
  change (UniversalGaugeCover.wind (fun s => SpinGaugeGroup.vert (g ((DiskBundle.core ∘ CoreTorus.loopA) s))),
          UniversalGaugeCover.wind (fun s => SpinGaugeGroup.vert (g ((DiskBundle.core ∘ CoreTorus.loopB) s)))) = _
  rw [loop_A M, loop_B M, wind_line h, wind_line h, D_half]
  simp

end Yamabe.Localization.InitialSolution.Canonical

end

end OAI
