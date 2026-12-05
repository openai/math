module

import OAI.Yamabe.Monopole.SpinPositive
public import OAI.Yamabe.Localization.EquationConstruction
public import OAI.Yamabe.Localization.UniformBoundsDef
import OAI.Yamabe.Monopole.SpinCorrection
import OAI.Yamabe.Monopole.CurvaturePrescription
import OAI.Yamabe.Monopole.Background
import OAI.Yamabe.Monopole.MaximumBounds
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Monopole.AlmostKahlerTorsion
import OAI.Yamabe.Monopole.CalibrationExistence

namespace OAI

/-! Uniform maximum-principle control. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace Yamabe.Localization.HybridGeometry
open Yamabe Manifolds Monopole
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace CoefficientBounds

venues X E
variable {P : Bundle X SO4} {θ : Solder X E4} {x : X}

open Equation TwistedAlmostKahler

-- The calibrated curvature has a universal norm bound in the solder frame,
-- independent even of our geometry constants.
def curvCost : ℝ :=
  ‖omega (.id ℝ E4)‖ * ‖ImaginaryQuaternion.Z‖ / 2

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
theorem norm_spinCurv_le {a : X → TwistedAlmostKahler E}
    (hv : Valid θ.orient θ.metric a x)
    (hp : P.RegularAt ⊤ x) (hθ : P.SmoothSolderAt ⊤ θ x) :
    ‖spinCurvature P θ (conn P θ a) x‖ ≤ curvCost := by
  obtain ⟨e, β, he⟩ := hv
  obtain ⟨r, hr, her⟩ := he.frame hp hθ
  unfold curvCost
  apply ContinuousAlternatingMap.opNorm_le_bound _ (by positivity)
  intro v
  let w : Fin 2 → E := (θ x).inverse ∘ v
  have hw (i) : ‖e x (w i)‖ = ‖v i‖ := by
    rw [← her.self_of_nhds]
    simp only [inFrame, w, ContinuousLinearMap.comp_apply, Function.comp_apply,
      hθ.isInvertible.self_apply_inverse, SO4.mat_apply, LinearIsometryEquiv.norm_map]
  have hom : ‖omega (e x) w‖ ≤ ‖omega (.id ℝ E4)‖ * ∏ i, ‖v i‖ := by
    rw [← ContinuousLinearMap.id_comp (e x), omega_comp]
    change ‖omega (.id ℝ E4) (e x ∘ w)‖ ≤ _
    simpa only [Function.comp_apply, hw] using (omega (.id ℝ E4)).le_opNorm (e x ∘ w)
  change ‖SO4.posProj (P.curvature _ x w)‖ ≤ _
  rw [← SO4.norm_adPos (r x)⁻¹, ← SO4.posProj_Ad, he.curv_conn hp hθ hr her]
  rw [norm_smul, norm_div, norm_neg, Real.norm_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
  linear_combination (‖ImaginaryQuaternion.Z‖ / 2) * hom

def diffCost : ℝ := norm_adjust_bound.choose

variable {b : HybridGeometry X} {o : Orientation X} {q : Equation X} {B C t K : ℝ}

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
theorem almostKahler_spinControl
    (hs : b.AssociatedEquation o P q B t) (hp : P.RegularAt ⊤ x) (hg : b.Regular o)
    (hb : b.BoundAt B C x) (hx : 0 < b.σ x)
    (hd : diffCost * C ≤ K) (hc : curvCost ≤ K) :
    SpinControl P q.solderForm (conn P q.solderForm b.kahlerData) K x := by
  have hv := hs.valid hg hx
  have hθ : P.SmoothSolderAt ⊤ q.solderForm x := hs.good.solder x (mem_univ _)
  refine SpinControl.of_curv ?_ ((norm_spinCurv_le hv hp hθ).trans hc)
  let T := adjust (b.kahlerData x) (q.solderForm x) ∘L (q.solderForm x).inverse
  calc
    _ ≤ ‖T‖ := by
      rw [spinDifference, conn, Pi.add_apply, add_sub_cancel_left]
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      exact fun v => (SO4.norm_posProj_le (T v)).trans (T.le_opNorm v)
    _ ≤ diffCost * (torsion (q.metric x) (b.kahlerData x)).bare :=
      norm_adjust_bound.choose_spec.2 hv hθ.isInvertible
    _ ≤ diffCost * C := by
      rw [hs.metric]
      exact mul_le_mul_of_nonneg_left (hb.almostKahler hx).bare norm_adjust_bound.choose_spec.1.le
    _ ≤ _ := hd

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
theorem norm_equationCutoffDerivative
    (hs : b.AssociatedEquation o P q B t) (hg : b.RegularAt o x)
    (hb : b.BoundAt B C x) (hC : 1 ≤ C) :
    ‖diff b.equationCutoff x ∘L (q.solderForm x).inverse‖ ≤ cutoffBound * C := by
  have := one_le_cutoffBound
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [ContinuousLinearMap.comp_apply, Real.norm_eq_abs, sq_abs]
  apply (hb.equationCutoffDerivative hg _).trans
  have hi := (hs.good.solder x (mem_univ _)).isInvertible
  rw [← hs.metric, Equation.metric, Solder.metric_apply, hi.self_apply_inverse,
    show Gram.std E4 v v = ‖v‖ ^ 2 from real_inner_self_eq_norm_sq v,
    mul_pow (cutoffBound * C)]
  exact mul_le_of_le_one_right (by positivity) (equationCutoff_le_one _ _)

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma lower_ca {α : Connection X SO4} (h : P.SmoothConnectionAt ⊤ α x) :
    P.SmoothConnectionAt 1 α x := by
  unfold Bundle.SmoothConnectionAt Bundle.SmoothConnectionWithin at *
  exact h.of_le le_top

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma α_equationCutoff (hs : b.AssociatedEquation o P q B t) :
    q.rotationConnection =ᶠ[𝓝 x] fun y =>
      q.solderForm.leviCivita P y + b.equationCutoff y • (conn P q.solderForm b.kahlerData y - q.solderForm.leviCivita P y) := by
  filter_upwards with y
  rw [conn, Pi.add_apply, add_sub_cancel_left]
  exact congrArg (fun z => z.rotationConnection y) hs.equation

lemma le_quad (hK : 1 ≤ K) : K ≤ 13 * K ^ 2 := by nlinarith

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
theorem spinControl
    (hs : b.AssociatedEquation o P q B t) (hp : P.Regular ⊤) (hg : b.Regular o)
    (hb : b.BoundAt B C x) (hC : 1 ≤ C)
    (hd : diffCost * C ≤ K) (hc : curvCost ≤ K)
    (hm : cutoffBound * C ≤ K) :
    SpinControl P q.solderForm q.rotationConnection (13 * K ^ 2) x := by
  have hCK := (le_mul_of_one_le_left (zero_le_one.trans hC) one_le_cutoffBound).trans hm
  have hK := hC.trans hCK
  rcases lt_or_ge (b.σ x) 1 with h1|h1
  · -- scalar bound available
    have ord : SpinControl P q.solderForm (q.solderForm.leviCivita P) K x := by
      apply SpinControl.lc (by positivity)
      change -K ≤ q.metric.scalar x
      rw [hs.metric]
      exact (neg_le_neg hCK).trans (hb.scalar h1)
    rcases le_or_gt (b.σ x) 0 with h0|h0
    · -- ordinary connection on a neighborhood
      exact (ord.mono (le_quad hK)).congr (hs.α_eq_lc hg (h0.trans_lt (by norm_num)))
    · -- interpolate
      have hθ : P.SmoothSolder ⊤ q.solderForm := fun y => hs.good.solder y (mem_univ _)
      exact ord.mix (almostKahler_spinControl hs (hp x) hg hb h0 hd hc) hK (hp x)
        (lower_ca ((Equation.good_ordinary hp hθ).alpha x (mem_univ _)))
        (lower_ca ((hs.valid hg h0).ca_conn (hp x) (hθ x)))
        ((hg x).equationCutoff.of_le le_top) ⟨equationCutoff_nonneg _ _, equationCutoff_le_one _ _⟩
        ((norm_equationCutoffDerivative hs (hg x) hb hC).trans hm) (α_equationCutoff hs)
  · -- pure calibration on a neighborhood
    have ak := almostKahler_spinControl hs (hp x) hg hb (zero_lt_one.trans_le h1) hd hc
    exact (ak.mono (le_quad hK)).congr (hs.α_eq_almostKahler hg (lt_of_lt_of_le (by norm_num) h1))

lemma coerce_aux {r a : ℝ} (hK : 0 < K) (h : K⁻¹ * r - K ≤ a) :
    r ≤ K * a + K ^ 2 := by
  linear_combination K*h - r*mul_inv_cancel₀ hK.ne'

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem prescription_bounds
    (hs : b.AssociatedEquation o P q B t) (hb : b.BoundAt B C x)
    (hB : 1 ≤ B) (hm : momentBound ≤ K) (hk : calibrationBound B ≤ K) :
    q.Coercive K x ∧ q.Growth K x := by
  rcases le_or_gt (b.σ x) 0 with h0|h0
  · have hord : q.prescription x = Spinor.moment := hs.prescription_eq_ordinary (h0.trans_lt (by norm_num))
    exact ⟨(coercive_moment hord).mono one_le_momentBound hm, (growth_moment hord).mono hm⟩
  · let q₀ := Equation.ordinary P q.solderForm
    have hord : q₀.prescription x = Spinor.moment := rfl
    let q₁ : Equation X := { q with prescription := fun y => TwistedAlmostKahler.prescription Calibration.coefficients t (weightFactor B) (b.kahlerData y) (q.solderForm y) }
    have hw := hb.weight hB h0
    have hp := one_le_calibrationBound hB
    have hc : q₁.Coercive (calibrationBound B) x := fun v =>
      coerce_aux (by positivity) (TwistedAlmostKahler.quartic Calibration.coefficients_good hw.1 hw.2 t (q.solderForm x) v)
    have hg : q₁.Growth (calibrationBound B) x :=
      TwistedAlmostKahler.norm_prescription Calibration.coefficients_good hw.1 hw.2 t (q.solderForm x)
    have hm' : b.equationCutoff x ∈ Icc (0:ℝ) 1 := ⟨equationCutoff_nonneg _ _, equationCutoff_le_one _ _⟩
    have hr (v) : q.prescription x v = (1 - b.equationCutoff x) • q₀.prescription x v + b.equationCutoff x • q₁.prescription x v :=
      congrArg (fun z => z.prescription x v) hs.equation
    exact ⟨((coercive_moment hord).mono one_le_momentBound hm).mix (hc.mono hp hk) hm' hr,
      ((growth_moment hord).mono hm).mix (hg.mono hk) hm' hr⟩

theorem isControl_controlConstant (B C : ℝ) : IsControl B C (controlConstant B C) := by
  unfold controlConstant
  apply Classical.epsilon_spec
  obtain ⟨K, hd, hc, hm⟩ : ∃ K, diffCost * C ≤ K ∧ curvCost ≤ K ∧ cutoffBound * C ≤ K :=
    ⟨_, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨D, hn, hk, hs⟩ : ∃ D, momentBound ≤ D ∧ calibrationBound B ≤ D ∧ 13 * K ^ 2 ≤ D :=
    ⟨_, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨D, one_le_momentBound.trans hn, ?_⟩
  intro hB hC E _ _ _ X b o P q t hp hg hb hq x
  have s := spinControl hq hp hg (hb x) hC hd hc hm
  have r := prescription_bounds hq (hb x) hB hn hk
  exact ⟨⟨s.mono hs, r.1⟩, r.2⟩

end CoefficientBounds

public theorem one_le_controlConstant (B C : ℝ) : 1 ≤ controlConstant B C :=
  (CoefficientBounds.isControl_controlConstant B C).1

venues X E
variable {b : HybridGeometry X} {B C t : ℝ} {o : Orientation X} {P : Bundle X SO4} {q : Equation X}

public theorem AssociatedEquation.control (hs : b.AssociatedEquation o P q B t)
    (hp : P.Regular ⊤) (hb : b.Regular o) (hbound : b.Bound B C)
    (hB : 1 ≤ B) (hC : 1 ≤ C) (x : X) :
    q.ControlAt P (controlConstant B C) x :=
  ((CoefficientBounds.isControl_controlConstant B C).2 hB hC E (MeasuredManifold.of X) b o P q t hp hb hbound hs x).1

public theorem AssociatedEquation.growth (hs : b.AssociatedEquation o P q B t)
    (hp : P.Regular ⊤) (hb : b.Regular o) (hbound : b.Bound B C)
    (hB : 1 ≤ B) (hC : 1 ≤ C) (x : X) :
    q.Growth (controlConstant B C) x :=
  ((CoefficientBounds.isControl_controlConstant B C).2 hB hC E (MeasuredManifold.of X) b o P q t hp hb hbound hs x).2

end Yamabe.Localization.HybridGeometry

end
end OAI

namespace OAI

/-! Uniform maximum-principle control. -/

set_option autoImplicit false
public section
open Set Filter Topology

namespace Yamabe.Localization.HybridGeometry
open Yamabe Manifolds Monopole
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

venues X E
variable {b : HybridGeometry X} {B C t : ℝ} {o : Orientation X} {P : Bundle X SO4} {q : Equation X}

end Yamabe.Localization.HybridGeometry

end

end OAI
