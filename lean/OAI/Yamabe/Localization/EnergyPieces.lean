module

public import OAI.Yamabe.Localization.BootstrapConstants
import OAI.Yamabe.Localization.CutoffProperties
import OAI.Yamabe.Localization.DensityRegularity
import OAI.Yamabe.Manifolds.Density.MetricMeasure
import OAI.Yamabe.Monopole.KineticEnergy

namespace OAI

/-!
Integration of the pointwise estimates on each piece of the decomposition.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section

namespace Yamabe.Localization.Energy.Bootstrap

open Manifolds Monopole Clutching
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Yamabe.NormedInstances

venues X E
variable [CompactSpace X]

variable {A C ε e t : ℝ}
variable {b : HybridGeometry X} {o : Orientation X} {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : Configuration X}
variable {d r : X → ℝ}

omit [CompactSpace X] [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
private theorem cost_le_action (b : HybridGeometry X) (q : Equation X)
    (B : Bundle X SpinGaugeGroup) (z : Configuration X)
    (x : X) :
    q.kineticDensity B z x ≤ actionDensity b q B z x ∧
    (1 - b.energyCutoff x) * ‖z.v x‖ ^ 4 ≤ actionDensity b q B z x ∧
    (1 - b.energyCutoff x) * ‖q.Fplus B z.A x‖ ^ 2 ≤ actionDensity b q B z x := by
  have hk := q.kineticDensity_nonneg B z x
  have hc : 0 ≤ 1 - b.energyCutoff x := sub_nonneg.mpr (b.energyCutoff_le_one x)
  rw [actionDensity, mul_add]
  exact ⟨le_add_of_nonneg_right (by positivity),
    le_add_of_nonneg_of_le hk (le_add_of_nonneg_right (by positivity)),
    le_add_of_nonneg_of_le hk (le_add_of_nonneg_left (by positivity))⟩

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] in
public theorem transitionIntegral_zero {ρ : ℝ} :
    transitionIntegral b q z 0 ρ = 0 := by
  simp [transitionIntegral, transitionDensity]

variable (s : BootstrapConstants A C)

/-! ### Contributions -/

omit [LocallyCompactSpace X] in
public theorem spliced (h : EstimateHypotheses b o q B z A C t)
    (hm : b.CutoffControl (HybridGeometry.torsionTolerance A) C d r) :
    (entry b o q B z d r s.ρ).IntegratedBounds s.P (Real.exp (-t)) := by
  have hb := s.apriori h
  obtain ⟨hsB, hsH⟩ := s.splice h hm hb.spin hb.sd
  refine ⟨integral_nonneg hm.d_nonneg, ?_, ?_, ?_, hsB, hsH⟩
  · change 0 ≤ actionIntegral b q B z
    exact integral_nonneg fun x => (q.kineticDensity_nonneg ..).trans (cost_le_action b q B z x).1
  · change 0 ≤ orbitDistanceIntegral b q z
    exact integral_nonneg fun x => mul_nonneg (b.energyCutoff_nonneg x) (sq_nonneg _)
  · change 0 ≤ regularOrbitIntegral b q z
    exact integral_nonneg fun x => mul_nonneg (b.energyCutoff_nonneg x) (sq_nonneg _)

public theorem orbits (h : EstimateHypotheses b o q B z A C t)
    (hs : Energy.Small s.η ε e t)
    (hm : b.CutoffEstimates (HybridGeometry.torsionTolerance A) C ε e d r) :
    (entry b o q B z d r s.ρ).OrbitEstimates s.Q ε e := by
  obtain ⟨h₁, h₂, h₃⟩ := s.orbit h hm (s.apriori h).spin hs.scale.1 hs.slack.1
  exact ⟨h₁, h₂, h₃⟩

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel
    X ⊤] [CompactSpace X] in
public theorem caps (hs : Energy.Small s.η ε e t)
    (hm : b.CutoffEstimates (HybridGeometry.torsionTolerance A) C ε e d r) :
    (entry b o q B z d r s.ρ).MassAndErrorBounds s.η ε := by
  have h := mul_le_mul_of_nonneg_right hs.slack.2 hs.scale.1.le
  exact ⟨hm.mass_hi.trans (add_le_add (le_refl _) h), hm.errorBound.trans h⟩

omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace
    X] [Unparameterized X] [RegularModel X ⊤] in
private theorem exact_chi (hex : b.FullyCalibrated (HybridGeometry.torsionTolerance A) C ε e)
    (x : X) :
    b.energyCutoff x = 1 := by
  exact HybridGeometry.energyCutoff_one (by rw [hex.σ]; norm_num)

omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace
    X] [Unparameterized X] [RegularModel X ⊤] in
public theorem caps_zero (hex : b.FullyCalibrated (HybridGeometry.torsionTolerance A) C ε e) :
    (entry b o q B z 0 r s.ρ).MassAndErrorBounds s.η 0 := by
  constructor
  · change (∫ x, b.energyCutoff x ∂b.g.volumeMeasure) ≤ _
    rw [show b.energyCutoff = fun _ => 1 from funext (exact_chi hex), hex.vol, mul_zero, add_zero]
  · change (∫ _x, (0 : ℝ) ∂b.g.volumeMeasure) ≤ _
    rw [integral_zero, mul_zero]

omit [LocallyCompactSpace X] in
public theorem clamp (h : EstimateHypotheses b o q B z A C t)
    (hs : Energy.Small s.η ε e t)
    (hm : b.CutoffEstimates (HybridGeometry.torsionTolerance A) C ε e d r) :
    regularOrbitIntegral b q z ≤ s.H := by
  apply s.clamp h (s.apriori h)
  exact hm.mass_hi.trans (add_le_add le_rfl ((mul_le_of_le_one_left hs.scale.1.le (hs.slack.2.trans s.le)).trans (hs.scale.2.trans s.le)))

/-! ### Conclusions -/

public theorem energyBounds {w : ℝ} (h : EstimateHypotheses b o q B z A C t)
    (ht : (entry b o q B z d r s.ρ).SmallIntegrals w) :
    EnergyBounds b q B z s.L w := by
  have hb := s.apriori h
  have R := h.regular
  have ha : ∀ {f : X → ℝ}, Continuous f → (∀ x, f x ≤ actionDensity b q B z x) →
      (∫ x, f x ∂q.metric.volumeMeasure) ≤ w := by
    intro f hf hfa
    exact (integral_mono (R.integrable hf) (R.integrable R.actionDensity) hfa).trans ht.action
  have hc : Continuous (fun x => 1 - b.energyCutoff x) := continuous_const.sub R.chi
  exact ⟨hb.spin, hb.sd, ha R.kineticDensity (fun x => (cost_le_action b q B z x).1),
    ha (hc.mul (R.spin.pow _)) (fun x => (cost_le_action b q B z x).2.1),
    ha (hc.mul (R.sd.pow _)) (fun x => (cost_le_action b q B z x).2.2),
    ht.asd, ht.clamp⟩

omit [LocallyCompactSpace X] in
public theorem free (h : EstimateHypotheses b o q B z A C t)
    (hs : Energy.Small s.η ε e t)
    (hstrong : b.GeometricEstimates (HybridGeometry.torsionTolerance A) C ε e)
    (hf : EnergyBounds b q B z s.L ε) : FreePoint z := by
  obtain ⟨_, _, hm⟩ := hstrong
  exact s.detect h hm.mass_lo
    (hf.clamp.trans ((half_le_self hs.scale.1.le).trans hs.scale.2))

public theorem rigid (h : EstimateHypotheses b o q B z A C t)
    (hex : b.FullyCalibrated (HybridGeometry.torsionTolerance A) C ε e)
    (hf : EnergyBounds b q B z s.L 0) :
    q.nabla B z.A z.v = 0 ∧ ∀ x, (b.kahlerData x).distRegularOrbit (q.solderForm x) (z.v x) = 0 := by
  have : Measure.IsOpenPosMeasure q.metric.volumeMeasure := by
    rw [h.associatedEquation.metric]
    exact h.base.g.isOpenPosMeasure
  have R := h.regular
  have zero : ∀ {f : X → ℝ}, Continuous f → (∀ x, 0 ≤ f x) →
      (∫ x, f x ∂q.metric.volumeMeasure) ≤ 0 → ∀ x, f x = 0 := by
    intro f hc hn hi x
    by_contra hne
    exact hi.not_gt (integral_pos_of_integrable_nonneg_nonzero hc (R.integrable hc) hn hne)
  constructor
  · funext x
    have hi := (h.associatedEquation.good.solder x (mem_univ _)).2
    have hi' := hi.self_of_nhdsWithin (mem_insert ..)
    exact (Equation.kineticDensity_eq_zero hi').mp (zero R.kineticDensity (q.kineticDensity_nonneg B z) hf.kineticDensity x)
  · intro x
    have hg : regularOrbitIntegral b q z ≤ 0 := hf.clamp.trans (by rw [zero_div])
    have := zero R.regularOrbitDensity (fun y =>
      mul_nonneg (b.energyCutoff_nonneg y) (sq_nonneg _)) hg x
    simpa [regularOrbitDensity, exact_chi hex] using this

end Yamabe.Localization.Energy.Bootstrap

end

end OAI
