module

public import OAI.Yamabe.Monopole.CalibrationConditions
public import OAI.Yamabe.Monopole.DefectDefs
import OAI.Yamabe.Monopole.AlmostKahlerTorsion
import OAI.Yamabe.Monopole.DefectIdentity
import OAI.Yamabe.Monopole.GlobalCurrents
import OAI.Yamabe.Manifolds.Form.Linearity
import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Monopole.SpinorLiftLie
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace OAI

/-!
Uniform current bounds and final assembly of twisted almost-Kähler defect inequalities.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section
namespace Yamabe.Monopole.Defect.PointwiseIdentity
open Manifolds
open scoped NormedInstances
open Complex (I)

open Filter Topology

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [RegularModel X ⊤]
variable {k : Calibration.Coefficients} {t H : ℝ} {a : X → TwistedAlmostKahler E} {q : Equation X}
  {B : Bundle X SpinGaugeGroup} {z : Configuration X} {x : X} {J₁ J₂ : Form X ℝ 3} {f : Frame X}

private theorem gaugePaths : InfinitesimalGaugePaths where
  path T := by
    refine ⟨fun t => Lie.exp CoveringGaugeGroup (t • T), by simp only [zero_smul, Lie.exp_zero], ?_⟩
    have h : HasDerivAt (fun t : ℝ =>
        (Spinor.gaugeLift0 (Lie.exp CoveringGaugeGroup (t • T))).toContinuousLinearMap)
        (Spinor.act T) 0 := by
      simp_rw [← Spinor.gaugeLift_eq, Spinor.gaugeLift_exp, map_smul]
      simpa using! hasDerivAt_exp_smul_const (Spinor.act T) (0:ℝ)
    intro v
    simpa only [map_zero, add_zero, zero_add] using! h.clm_apply (hasDerivAt_const 0 v)

private abbrev W₀ := TwistedAlmostKahler.omega (ContinuousLinearMap.id ℝ E4)
private abbrev H₀ := TwistedAlmostKahler.beta (ContinuousLinearMap.id ℝ E4)

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
private lemma alt_congr {J J' : Form X ℝ 3} (h : J =ᶠ[𝓝 x] J')
    (e : Solder X E4) :
    e.altNorm J x = e.altNorm J' x := by
  rw [Solder.altNorm, Solder.altNorm, Solder.unsolder, Solder.unsolder, h.eq_of_nhds]

omit [FiniteDimensional ℝ E] in
private lemma top_congr {J J' : Form X ℝ 3} (h : J =ᶠ[𝓝 x] J')
    (e : Solder X E4) :
    e.topScalar (exteriorDerivative J) x = e.topScalar (exteriorDerivative J') x := by
  rw [Solder.topScalar, Solder.topScalar, exteriorDerivative_congr h]

variable {L M D C : ℝ}

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
private lemma bounds (h : Certificate k t H a q B z J₁ J₂ x f)
    (hd : CurrentBound k.potentialCorrection k.auxiliaryForm W₀ H₀ M k.lowerThreshold L D)
    (hv : ‖f.v x‖ ≤ M) (hw : f.h x ∈ Set.Icc k.lowerThreshold L) (hc : D ≤ C) :
    q.solderForm.altNorm J₁ x ≤ C * Real.sqrt (q.kineticDensity B z x) ∧
    q.solderForm.altNorm J₂ x ≤ C * Real.sqrt (q.kineticDensity B z x) := by
  rw [h.altNorm J₁, h.altNorm J₂, alt_congr h.germ₁, alt_congr h.germ₂]
  have ep : (f.e x) ∘L (f.e x).inverse = ContinuousLinearMap.id ℝ E4 :=
    ContinuousLinearMap.ext h.good.inv.self_apply_inverse
  have hW : Alternating.pull (f.e x).inverse (f.W x) = W₀ := by
    rw [Frame.W, ← TwistedAlmostKahler.omega_comp, ep]
  have hH : Alternating.pull (f.e x).inverse (f.H x) = f.h x • H₀ := by
    rw [Frame.H, Alternating.pull_smul, ← TwistedAlmostKahler.beta_comp, ep]
  obtain ⟨b₁,b₂⟩ := hd (f.e x).inverse (f.U x) hv hw hW hH
  have mono := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg (energy (f.w x)))
  rw [h.kineticDensity]
  exact ⟨le_trans b₁ mono, le_trans b₂ mono⟩

public theorem exists_estimates {k : Calibration.Coefficients} (hk : k.CalibrationConditions)
    {L : ℝ} (_hL : k.lowerThreshold ≤ L) (M : ℝ) :
    ∃ C, 1 ≤ C ∧ Estimates k L M C := by
  have := gaugePaths
  have hφ := phiNatural hk
  have hθ := thetaNatural hk
  obtain ⟨D, hd⟩ := exists_currBound hφ hθ W₀ H₀ M k.lowerThreshold L
  obtain ⟨C, hc, hs⟩ := uniformScalar_exists hk L M (max 1 D)
  obtain ⟨hc1, hcd⟩ := max_le_iff.mp hc
  refine ⟨C, hc1, ?_⟩
  intro X _ _ E _ _ _ _ _ t H a q B z hB hq hz
  obtain ⟨J₁, J₂, hcert⟩ := certificate_exists (a:=a) (t:=t) (H:=H) hk hB hq hz
  refine ⟨J₁, J₂, ?_⟩
  intro x valid conn rx low high short torque norm
  obtain ⟨f, h⟩ := hcert x valid conn rx
  rw [h.weight] at low high torque
  rw [h.wedgeCoefficients] at torque
  rw [h.short] at short
  rw [h.norm] at norm
  have scalar := hs t (f.w x) (f.F x) low high short torque norm
  obtain ⟨b₁, b₂⟩ := bounds h hd norm ⟨low,high⟩ hcd
  refine ⟨?_, ?_, b₁, b₂, ?_, ?_⟩
  · exact (h.good.smooth₁ hφ).congr_of_eventuallyEq h.germ₁
  · exact (h.good.smooth₂ hθ).congr_of_eventuallyEq h.germ₂
  · intro err he
    rw [h.wedgeCoefficients, h.reg] at he
    rw [h.kineticDensity, h.all, h.normB, h.residual_eq, h.topScalar, top_congr h.germ₁,
      h.good.derivative₁ hφ]
    exact scalar.primary err he
  · intro zero
    rw [← norm_eq_zero, h.residual_eq, norm_eq_zero] at zero
    rw [h.normH, h.kineticDensity, h.reg, h.topScalar, top_congr h.germ₂, h.good.derivative₂ hθ]
    exact scalar.secondary zero

end Yamabe.Monopole.Defect.PointwiseIdentity

end

end OAI
