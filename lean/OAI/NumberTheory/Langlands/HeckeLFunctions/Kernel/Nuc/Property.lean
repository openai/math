module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Prime
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Conclusion
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveContact.Wave
public import OAI.NumberTheory.Langlands.LocalBasic
public import OAI.NumberTheory.Langlands.FullFiniteContact.FiniteContact
public import OAI.NumberTheory.Langlands.FullArchContact.ArchContact
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Basic
import OAI.NumberTheory.Langlands.Schatten.TCIdeal
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Energy.Done
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.ContactAbs
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Witness
import OAI.NumberTheory.Langlands.SU2.PoissonTransform
import OAI.NumberTheory.Langlands.FiniteOffOne

/-!
# Weight comparison and stability of finite-norm class

Paper 3 §28
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc

open _root_.MeasureTheory TimeGroup Schatten FundamentalCurve _root_.OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Bracket CompactlySupported
open scoped NNReal ENNReal ComplexConjugate

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [Wave K]

variable (K) in
structure WeightPrime : Prop where
  compare : PrimeBound K
  formula (ρ : UDual K) (t) :
    weight' ρ t = 1 + ∫⁻ x, (∫⁻ z in Energy.near K, defect' ρ t z ∂x.symContact) ∂placeMeasure K
  sFinite : SFinite (Wave.omega K)

theorem weightPrime [WaveContact K] [FullLocal K] [FullLocalBasic K]
    [FullFiniteContact K] [FullArchContact K]
    (e : Energy.Estimates K) (w : Wave.Basic (Wave.L K) (Wave.omega K)) :
    WeightPrime K where
  compare := by
    have := SU2.probability_poissonMeasure (Set.right_mem_Icc.mpr zero_le_one)
    obtain ⟨c,hc⟩ := omega_abs (K := K) finiteCost infiniteCost
    exact compare_defect' e (defectBound e (fun ρ t => good ρ t) (fun ρ t => tame ρ t) hc)
  formula ρ t := by
    have m : Measurable (defect' ρ t) :=
      ((continuous_defect' ρ).comp (continuous_const.prodMk continuous_id)).measurable
    unfold weight' nearOmega
    simp_rw [← lintegral_indicator Energy.near_meas]
    rw [WaveContact.omega_lintegral (m.indicator Energy.near_meas)]
  sFinite := by have := w.finite.sigmaFinite; infer_instance

omit [Stabilizers K] [HasContact K] in
private lemma gauge_star {f : TimeGroup K → ℂ} (hf : Test f) :
    weightedGauge K (fun z => conj (f z⁻¹)) = weightedGauge K f := by
  have h (ρ : UDual K) (t) :
      transform (fun z => conj (f z⁻¹)) ρ t = (transform f ρ t).adjoint := by
    unfold transform
    have h : ∀ F : TimeGroup K → Op ρ, Integrable F (kappa K) →
        (∫ z, (F z).adjoint ∂kappa K) = (∫ z, F z ∂kappa K).adjoint := by
      intro F hF
      let L : Op ρ →L⋆[ℂ] Op ρ :=
        ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
      exact L.integral_comp_commSL (by simp [Complex.real_smul]) hF
    rw [← integral_inv_eq_self, ← h _ ((transform_view ρ).int hf t)]
    simp_rw [map_smulₛₗ, xi_star, inv_inv]
  simp_rw [weightedGauge, h, eTraceNorm_adjoint]

/-- Stability of compact-support finite weighted norm profiles under translation,
inversion and complex conjugation. -/
theorem Conclusion.stable {H : Harmonic K} [(land K).DivPull] (p : Conclusion H)
    (g : Geometry H) (b : C_c(TimeGroup K, ℂ)) (hb : weightedGauge K b < ⊤) :
    (∀ r s, weightedGauge K (fun z => b (r*z*s)) < ⊤) ∧
    weightedGauge K (fun z => b z⁻¹) < ⊤ ∧
    weightedGauge K (fun z => conj (b z)) < ⊤ := by
  have bn := (p.price.nuclear b).mp hb
  constructor
  · intro r s
    let c := ((scale r : ℂ)⁻¹ • swing r s⁻¹ b)
    have hc : c ∈ nuclearGraphs H :=
      (nuclearGraphs H).smul_mem _ (g.swing_nuclear _ _ bn)
    have e : ⇑c = (fun z => b (r*z*s)) := by
      funext z
      change (scale r : ℂ)⁻¹ * _ = _
      rw [swing_apply, inv_inv, Complex.real_smul, inv_mul_cancel_left₀]
      exact_mod_cast scale_ne_zero r
    rw [← e]
    exact (p.price.nuclear _).mpr hc
  have hm : ContDiff ℝ (⊤ : ℕ∞) (fun x => (Real.exp x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Real.contDiff_exp
  have hi := Dom.lt_top (p.price.criterion.mul hm) (test_cc (checkGraph b))
    ((p.price.nuclear _).mpr (g.check_nuclear bn))
  let f (z : TimeGroup K) := b z⁻¹
  have e : (fun z => scale z * checkGraph b z) = f := by
    funext z
    rw [checkGraph_apply, Complex.real_smul, scale_inv, Complex.ofReal_inv, mul_inv_cancel_left₀]
    · exact_mod_cast scale_ne_zero z

  have hf : Test f := by
    rw [← e]
    exact (test_cc _).mul (by fun_prop)
  have hf' : weightedGauge K f < ⊤ := by rw [← e]; exact hi
  refine ⟨hf', ?_⟩
  simpa [f, inv_inv] using lt_of_eq_of_lt (gauge_star hf) hf'

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
