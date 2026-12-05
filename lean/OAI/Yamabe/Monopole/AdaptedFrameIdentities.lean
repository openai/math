module

public import OAI.Yamabe.Monopole.CalibrationConditions
public import OAI.Yamabe.Monopole.DefectFrame
public import OAI.Yamabe.Monopole.DefectDefs

namespace OAI

/-!
Translation to an adapted frame. `Certificate` records the identities
between the geometric data in the theorem and their expression in the
chosen local frame.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section
namespace Yamabe.Monopole.Defect.PointwiseIdentity
open Manifolds
open scoped NormedInstances
open Complex (I)

open Filter Topology

def residual (k : Calibration.Coefficients) (t h : ℝ)
    (v : Spinor) (w : Fin 4 → Spinor) (F : DualityComponents GaugeAlgebra) :=
  (F - k.prescription t h v, cliffSum w)

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Certificate (k : Calibration.Coefficients) (t H : ℝ) (a : X → TwistedAlmostKahler E)
    (q : Equation X) (B : Bundle X SpinGaugeGroup) (z : Configuration X)
    (J₁ J₂ : Form X ℝ 3) (x : X) (f : Frame X) : Prop where
  good : f.FrameIdentitiesAt x
  weight : H * (a x).q = f.h x
  norm : ‖z.v x‖ = ‖f.v x‖
  kineticDensity : q.kineticDensity B z x = energy (f.w x)
  residual_eq : ‖q.operator B z x‖ =
    ‖residual k t (f.h x) (f.v x) (f.w x) (f.F x)‖
  normB : ‖DualityComponents.partB (q.Fplus B z.A x)‖ = ‖DualityComponents.partB (f.F x)‖
  normH : ‖DualityComponents.partH (q.Fplus B z.A x)‖ = ‖DualityComponents.partH (f.F x)‖
  wedgeCoefficients : (TwistedAlmostKahler.torsion (q.metric x) (a x)).norm = ‖f.wedgeCoefficients x‖
  short : (TwistedAlmostKahler.torsion (q.metric x) (a x)).p = Calibration.short (f.wedgeCoefficients x)
  reg : (a x).distRegularOrbit (q.solderForm x) (z.v x) = Spinor.distRegularOrbit (f.v x)
  all : (a x).distCalibratedOrbits (q.solderForm x) (z.v x) = Spinor.distCalibratedOrbits (f.v x)
  topScalar (p : Form X ℝ 4) : q.solderForm.topScalar p x = f.e.topScalar p x
  altNorm (p : Form X ℝ 3) : q.solderForm.altNorm p x = f.e.altNorm p x
  germ₁ : J₁ =ᶠ[𝓝 x] f.J₁ k.potentialCorrection
  germ₂ : J₂ =ᶠ[𝓝 x] f.J₂ k.auxiliaryForm

/-! ## Scalar estimate -/

structure Scalar (k : Calibration.Coefficients) (t K C h : ℝ) (b : Calibration.WedgeCoefficients)
    (v : Spinor) (w : Fin 4 → Spinor) (F : DualityComponents GaugeAlgebra) : Prop where
  primary (err : ℝ) (he : Error C K t ‖b‖ (Spinor.distRegularOrbit v) err) :
    K⁻¹ * (energy w + (Spinor.distCalibratedOrbits v)^2) + ‖DualityComponents.partB F‖^2 ≤
      1 + dj₁ k.potentialCorrection h b v w F + C * ‖residual k t h v w F‖^2 + err
  secondary (hr : residual k t h v w F = 0) :
    ‖DualityComponents.partH F‖^2 ≤
      2 + dj₂ k.auxiliaryForm v w F + C * (energy w + (Spinor.distRegularOrbit v)^2)

def UniformScalar (k : Calibration.Coefficients) (L M C : ℝ) : Prop :=
  ∀ (t : ℝ) {h : ℝ} {b : Calibration.WedgeCoefficients} {v : Spinor}
    (w : Fin 4 → Spinor) (F : DualityComponents GaugeAlgebra),
    k.lowerThreshold ≤ h → h ≤ L → Calibration.short b ≤ 0.8 → ‖b‖^2 ≤ h/8 →
    ‖v‖ ≤ M → Scalar k t (k.estimateConstant L) C h b v w F

variable {k : Calibration.Coefficients}

lemma phiNatural (hk : k.CalibrationConditions) :
    NaturalPhi k.potentialCorrection :=
  ⟨hk.smooth_phi, by simp_rw [← Spinor.gaugeLift_eq]; exact hk.phi_gaugeLift,
    hk.phi_phase, hk.phi_j⟩

lemma thetaNatural (hk : k.CalibrationConditions) :
    NaturalReal k.auxiliaryForm :=
  ⟨hk.smooth_theta, by simp_rw [← Spinor.gaugeLift_eq]; exact hk.theta_gaugeLift,
    hk.theta_phase, hk.theta_j⟩

variable [InfinitesimalGaugePaths]

lemma source_eq (hk : k.CalibrationConditions) (h : ℝ) (b : Calibration.WedgeCoefficients)
    (v : Spinor) (w : Fin 4 → Spinor) (F : DualityComponents GaugeAlgebra) :
    k.source h b v w F = dj₁ k.potentialCorrection h b v w F + 2 * h * ‖cliffSum w‖^2 := by
  have hp := phiNatural hk
  have he : Calibration.kinetic h w = 2 * energy w + (2 * h - 2) * qs w := rfl
  have ht : (∑ i, b i * k.adjustedPotential v (w i)) = torsionTerm (tau k.potentialCorrection) b v w := rfl
  rw [Calibration.Coefficients.source, he, ht, dj₁, delta_eta, Complex.add_re,
    gamma_re _ _ _ _ (skew_tau hp v) (tau_act hp v),
    DualityComponents.inner_eq_sum, Fin.sum_univ_three]
  simp +decide only [DualityComponents.up_apply, ↓reduceIte, real_inner_smul_left]
  ring

private theorem scalar (hk : k.CalibrationConditions) {h L C t : ℝ}
    {b : Calibration.WedgeCoefficients} {v : Spinor}
    (w : Fin 4 → Spinor) (F : DualityComponents GaugeAlgebra)
    (hl : k.lowerThreshold ≤ h) (hu : h ≤ L) (hb : Calibration.Ramp h b)
    (hr : 1 + 2 * h ≤ C)
    (hc : k.estimateConstant L * (1 + ‖v‖^2) * (1 + ‖b‖^2) ≤ C)
    (hd : ‖fderiv ℝ k.auxiliaryForm v‖ ≤ C/2) :
    Scalar k t (k.estimateConstant L) C h b v w F where
  primary err he := by
    have hh : 0 ≤ h := le_trans (by norm_num) (hk.two_le_low.trans hl)
    have he' : Calibration.ErrorBounds (k.estimateConstant L) t h b v err := by
      rcases he with h | h | h
      · exact .crude (hc.trans h)
      · exact .small h.1 h.2
      · exact .sharp hb h.1 h.2
    have ha := hk.defect hl hu t b v w F he'
    change (k.estimateConstant L)⁻¹ * (v.distCalibratedOrbits^2 + energy w) ≤ _ at ha
    rw [source_eq hk] at ha
    let r := ‖residual k t h v w F‖
    have h1 : ‖F - k.prescription t h v‖^2 ≤ r^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (le_max_left ..) _
    have h2 : ‖cliffSum w‖^2 ≤ r^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (le_max_right ..) _
    linear_combination ha + h1 + 2*h*h2 + r^2*hr
  secondary he := by
    have hF : F = k.prescription t h v := sub_eq_zero.mp (congrArg Prod.fst he)
    have hk0 : 0 ≤ k.estimateConstant L := zero_le_one.trans (hk.one_le_high L)
    have hc' : k.estimateConstant L * (1 + ‖v‖^2) ≤ C :=
      le_trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (sq_nonneg _))) hc
    have hs := hk.secondary hl hu t v
    rw [← hF] at hs
    rw [dj₂]
    linear_combination hs + 2 * delta_lower k.auxiliaryForm v w F hd + v.distRegularOrbit^2 * hc'

lemma uniformScalar_exists (hk : k.CalibrationConditions) (L M D : ℝ) :
    ∃ C ≥ D, UniformScalar k L M C := by
  obtain ⟨T,hT⟩ := (isCompact_closedBall (0 : Spinor) M).exists_bound_of_continuousOn
    (hk.smooth_theta.continuous_fderiv (by simp)).continuousOn
  obtain ⟨C,hC⟩ : ∃ C, max (max D (1 + 2*L)) (max
      (k.estimateConstant L * (1 + M^2) * (1 + L/8)) (T * 2)) ≤ C := ⟨_, le_rfl⟩
  simp only [max_le_iff] at hC
  obtain ⟨⟨hD, hr⟩, hc, ht⟩ := hC
  refine ⟨C, hD, ?_⟩
  intro t h b v w F hl hu short torque norm
  apply scalar hk w F hl hu ⟨short,torque⟩
  · exact le_trans (by gcongr) hr
  · have hk0 : 0 ≤ k.estimateConstant L := zero_le_one.trans (hk.one_le_high L)
    have : ‖b‖^2 ≤ L/8 := torque.trans (by gcongr)
    exact le_trans (by gcongr) hc
  · exact (hT v (mem_closedBall_zero_iff.mpr norm)).trans ((le_div_iff₀ (by norm_num)).mpr ht)

end Yamabe.Monopole.Defect.PointwiseIdentity

end

end OAI
