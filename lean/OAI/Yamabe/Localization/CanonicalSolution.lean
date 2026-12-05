module
public import OAI.Yamabe.Localization.CanonicalFiber
public import OAI.Yamabe.Monopole.AlmostKahlerValidDef
public import OAI.Yamabe.Monopole.SpinCorrectionDef
public import OAI.Yamabe.Monopole.CurvaturePrescriptionDef
public import OAI.Yamabe.Monopole.Operator
public import OAI.Yamabe.Monopole.BackgroundDefs
public import OAI.Yamabe.Manifolds.MeasuredManifold
import OAI.Yamabe.Monopole.AlmostKahlerValid
import OAI.Yamabe.Monopole.SpinCorrection
import OAI.Yamabe.Monopole.CurvaturePrescription
import OAI.Yamabe.Manifolds.Bundle.CovariantDerivative
import OAI.Yamabe.Manifolds.Bundle.Curvature

namespace OAI

/-!
# The canonical solution

Split combined structure. Connection induced by split.
Spinor and deck gauge from the `Pin`-invariant objects.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8
@[expose] public noncomputable section

namespace Yamabe.Localization.InitialSolution.Canonical
open Monopole Manifolds
open Monopole.CalibratedOrbit (regularOrbit)
open scoped Yamabe.NormedInstances

open Set Filter Topology
venue X E4

variable (P : Bundle X SO4) (q : Equation X) (a : X → TwistedAlmostKahler E4)

/-- Canonical combined bundle. -/
def B : Bundle X SpinGaugeGroup := P.push SpinGaugeGroup.split

/-- Canonical configuration: diagonal connection, regular spinor. -/
def configuration : Configuration X :=
  .pair (Connection.push diagonal q.rotationConnection) (fun x => spinor (a x) (q.solderForm x))

/-- Canonical deck gauge. -/
def gauge (x : X) : SpinGaugeGroup := deck (a x) (q.solderForm x)

/-- Initial endpoint hypotheses, requiring purely twisted almost-Kähler prescription everywhere. -/
structure AlmostKahlerEndpoint : Prop where
  bundle : P.Regular ⊤
  equation : q.RegularBackground P
  valid : ∀ x, TwistedAlmostKahler.Valid q.solderForm.orient q.solderForm.metric a x
  alpha : q.rotationConnection = TwistedAlmostKahler.conn P q.solderForm a
  prescription : ∀ x, ∃ (k : Calibration.Coefficients) (t H : ℝ), k.CalibrationConditions ∧ q.prescription x = TwistedAlmostKahler.prescription k t H (a x) (q.solderForm x)

omit [TopologicalSpace X] [Space X] [Model X E4] [MeasurableSpace X] [T2Space X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma rot_B : (B P).rotationBundle = P := by
  apply Bundle.ext
  funext x y
  exact SpinGaugeGroup.rot_split _

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma dReg_configuration (x : X) : (a x).distRegularOrbit (q.solderForm x)
    ((configuration q a).v x) = 0 :=
  dReg_spinor _ _

variable {P q a}

namespace AlmostKahlerEndpoint

variable (h : AlmostKahlerEndpoint P q a)
include h

section

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤]

theorem good : (B P).Regular ⊤ := h.bundle.push _

theorem theta (x : X) : P.SmoothSolderAt ⊤ q.solderForm x := h.equation.solder x (mem_univ _)

theorem inv (x : X) : (q.solderForm x).IsInvertible := by
  have hv := (h.theta x).2
  simp at hv
  exact hv.self_of_nhds

theorem regular (x : X) : TwistedAlmostKahler.Regular (a x) (q.solderForm x) :=
  (h.valid x).regular (h.inv x)

theorem ca : P.SmoothConnection ⊤ q.rotationConnection := fun x => h.equation.alpha x (mem_univ _)

end

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
/-- Smooth frame adapted to the calibration. -/
private lemma frame (x : X) :
    ∃ r e α,
      P.SmoothFrameAt ⊤ r x ∧
      TwistedAlmostKahler.Presents q.solderForm.orient q.solderForm.metric a e α x ∧
      (∀ᶠ y in 𝓝 x, TwistedAlmostKahler.inFrame (q.solderForm y) (r y) = e y) ∧
      (∀ᶠ y in 𝓝 x, TwistedAlmostKahler.Adapted (a y) (q.solderForm y) (r y)) := by
  obtain ⟨e, α, hp⟩ := h.valid x
  obtain ⟨r, hr, he⟩ := hp.frame (h.bundle x) (h.theta x)
  refine ⟨r, e, α, hr, hp, he, ?_⟩
  exact (hp.eventually.and he).mono (fun y hy => hy.1.adapted hy.2)

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
theorem isGauge : (B P).Gauge (B P) ⊤ (gauge q a) := by
  refine ⟨?_, fun x => rot_deck _ _⟩
  intro x
  obtain ⟨r, _, _, hr, _, _, ha⟩ := h.frame x
  have hf := hr.push SpinGaugeGroup.split
  refine (Bundle.smoothBundleMapAt_iff hf hf).mpr ((smoothAt_const (y := deck₀)).congr_of_eventuallyEq ?_)
  filter_upwards [ha] with y hy
  rw [gauge, deck_eq (h.regular _) hy]
  group

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
private lemma coord {x : X} {r : X → SO4}
    (ha : ∀ᶠ y in 𝓝 x, TwistedAlmostKahler.Adapted (a y) (q.solderForm y) (r y)) :
    (fun y => (SpinGaugeGroup.pos (SpinGaugeGroup.split (r y))).symm ((configuration q a).v y))
      =ᶠ[𝓝 x] fun _ => v₀ := by
  filter_upwards [ha] with y hy
  have hz := spinor_in_frame (h.regular _) hy
  rw [map_inv] at hz
  exact hz

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
theorem smooth : (B P).SmoothConfig ⊤ (configuration q a) := by
  refine Bundle.SmoothConfig.mk (h.ca.push diagonal (h.bundle.of_le le_top)) ?_
  intro x
  obtain ⟨r, _, _, hr, _, _, ha⟩ := h.frame x
  exact ((hr.push SpinGaugeGroup.split).push SpinGaugeGroup.pos).smoothSectionAt_iff.mpr
    (smoothAt_const.congr_of_eventuallyEq (h.coord ha))

end AlmostKahlerEndpoint

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
/-- Combined connection obtained by splitting. -/
lemma configuration_conn (q : Equation X) (a : X → TwistedAlmostKahler E4) :
    q.conn (configuration q a).A = Connection.push SpinGaugeGroup.split q.rotationConnection := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  change (q.rotationConnection x v, diagonal.dLie (q.rotationConnection x v)) = SpinGaugeGroup.split.dLie (q.rotationConnection x v)
  rw [diagonal, SmoothGroupHom.dLie_comp, ContinuousLinearMap.comp_apply,
    SpinGaugeGroup.dLie_split, SpinGaugeGroup.dLie_adj]
  rfl

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
/-- Constancy in a frame and annihilation by its potential imply parallelism. -/
private lemma cov_const
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (ρ : SO4 →G (V ≃L[ℝ] V)) (A : Connection X SO4)
    {r : X → SO4} {x : X}
    (hP : P.Regular ⊤) (hr : P.SmoothFrameAt ⊤ r x)
    {v : X → V} {w : V} (hv : (P.push ρ).SmoothSectionAt ⊤ v x)
    (hc : (fun y => ((ρ ∘ r) y).symm (v y)) =ᶠ[𝓝 x] fun _ => w)
    (hp : ∀ t, (ρ.dLie (P.potential r A x t) : V →L[ℝ] V) w = 0) :
    (P.push ρ).covariantDerivative (Connection.push ρ A) v x = 0 := by
  have hu : (1 : VectorBundle X V).covariantDerivativeWithin ((P.push ρ).potentialWithin (ρ ∘ r) (Connection.push ρ A) univ)
      (fun y => ((ρ ∘ r) y).symm (v y)) univ x = 0 := by
    rw [Bundle.covariantDerivativeWithin_congr (mem_univ _) rfl (hc.filter_mono nhdsWithin_le_nhds)]
    rw [Bundle.one_covariantDerivativeWithin, diffWithin_const, zero_add,
      Bundle.potentialWithin_push ρ (mem_univ _) uniqueDiffOnLeaves_univ (hr.of_le le_top)]
    exact ContinuousLinearMap.ext hp
  rw [Bundle.covariantDerivativeWithin_potentialWithin (g := ρ ∘ r) (mem_univ _) uniqueDiffOnLeaves_univ (hP.push ρ x).1
    ((hr.of_le le_top).push ρ) (hv.of_le le_top)] at hu
  apply ContinuousLinearMap.ext
  intro t
  apply (ρ (r x)).symm.injective
  rw [zero_apply, map_zero]
  exact DFunLike.congr_fun hu t

namespace AlmostKahlerEndpoint

variable (h : AlmostKahlerEndpoint P q a)
include h

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
theorem parallel : q.nabla (B P) (configuration q a).A (configuration q a).v = 0 := by
  unfold Equation.nabla Equation.nablaW
  rw [configuration_conn, ← Connection.push_comp]
  funext x
  obtain ⟨r, _, _, hr, hp, he, ha⟩ := h.frame x
  refine cov_const (SpinGaugeGroup.pos.comp SpinGaugeGroup.split) q.rotationConnection h.bundle hr (h.smooth.v x)
    (h.coord ha) ?_
  intro t
  rw [h.alpha]
  exact dLie_v₀ _ _ (hp.pot_conn (h.bundle x) (h.theta x) hr he t)

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
theorem curvature (x : X) :
    ∃ r, TwistedAlmostKahler.Adapted (a x) (q.solderForm x) r ∧
      SpinGaugeGroup.selfDual (SpinGaugeGroup.split r)⁻¹ (q.Fplus (B P) (configuration q a).A x) = DualityComponents.single 0 (-regularOrbit.grade) ∧
      q.Fminus (B P) (configuration q a).A x = 0 := by
  obtain ⟨r, _, _, hr, hp, he, ha⟩ := h.frame x
  refine ⟨_, ha.self_of_nhds,
    sd_curvature (h.inv x) (r x) (P.curvature q.rotationConnection x)
      ((P.push diagonal).curvature (Connection.push diagonal q.rotationConnection) x) ?_ ?_⟩
  · intro v
    rw [h.alpha, he.self_of_nhds]
    exact hp.curv_conn (h.bundle x) (h.theta x) hr he v
  · intro v
    exact DFunLike.congr_fun
      (Bundle.curvatureWithin_push diagonal (mem_univ _) uniqueDiffOnLeaves_univ (h.bundle.of_le le_top x)
        ((h.ca x).of_le le_top)) v

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
theorem op : q.operator (B P) (configuration q a) = 0 := by
  funext x
  apply (q.operatorWithin_eq_zero _ _ _ _).mpr
  constructor
  · obtain ⟨r, hr, hp, _⟩ := h.curvature x
    apply (SpinGaugeGroup.selfDual (SpinGaugeGroup.split r)⁻¹).injective
    obtain ⟨k, t, H, hk, hx⟩ := h.prescription x
    have hv : SpinGaugeGroup.pos (SpinGaugeGroup.split r)⁻¹ ((configuration q a).v x) = v₀ :=
      spinor_in_frame (h.regular _) hr
    rw [hx, (h.regular x).prescription_eq hk (by rwa [SpinGaugeGroup.rot_split]), hv, prescription_v₀ hk]
    exact hp
  · change Dirac.contract Spinor.cliff (q.solderForm x)
      (q.nabla (B P) (configuration q a).A (configuration q a).v x) = _
    rw [h.parallel, Pi.zero_apply, map_zero]

end AlmostKahlerEndpoint
end Yamabe.Localization.InitialSolution.Canonical

end

end OAI
