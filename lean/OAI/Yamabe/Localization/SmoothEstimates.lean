module

public import OAI.Yamabe.Localization.PairedBounds
public import OAI.Yamabe.Localization.CylinderSurgery
public import OAI.Yamabe.Localization.TorusAnnulus
public import OAI.Yamabe.Localization.DetectionBounds
import OAI.Yamabe.Localization.PairedProperties
import OAI.Yamabe.Localization.TransmissionEnergy
import OAI.Yamabe.Localization.CutoffProperties
import OAI.Yamabe.Monopole.Background
import OAI.Yamabe.Gauge.SmoothGauges
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NormNum
import OAI.Yamabe.Localization.FrontierConfinement
import OAI.Yamabe.Localization.SampledHolonomy
import OAI.Yamabe.Localization.OrbitDistance
import OAI.Yamabe.Manifolds.Bundle.GaugeStabilizer
import OAI.Yamabe.Localization.BoundaryCompactness
import OAI.Yamabe.Localization.LocalizedEnergy
import OAI.Yamabe.Localization.DensityRegularity
import OAI.Yamabe.TorusCap.Slope.SlopeFacts
import OAI.Yamabe.Manifolds.Bundle.SobolevConfigs

namespace OAI

/-!
# Smooth estimates from the geometry

Energy bounds, a sampled short holonomy theorem and frontier clearance give
the strict guards and other conditions needed for readiness. We choose the
guard radius small, then allow any requested positive tolerance of approximation
on the cap, then choose how large the stretched geometry parameter must be.
The results are uniform over sectors and cap labels.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 8

namespace Yamabe.Localization.Seam.PairEstimates

open Manifolds Monopole TorusCap Gauge TorusCap.Boundary.Collar TorusCap.Boundary.TemporalGauge
open Filter Topology
open scoped Yamabe.NormedInstances

public theorem clampOK {s b A C E e t} (hs : Surgery s b A C E e t) :
    OrbitDistanceControl s := by
  constructor
  · intro ext fact sector
    have hq : s.exteriorEquation.RegularBackground ext.bundle.rotationBundle := by
      have : ext.bundle.rotationBundle = s.exteriorBundle.bundle := congrArg FramedBundle.bundle sector.rot
      rw [this]
      exact hs.compatible.exterior_equation
    rw [hs.clamp]
    refine Continuous.sub (continuous_iff_continuousAt.mpr fun x => ?_) continuous_const
    apply Energy.continuousAt_regularOrbitIntegral_fixed hs.good hq hs.compatible.orientation_exterior hs.associatedEquation.metric fact.out
    intro p
    exact ((xMix_cfg x p).configFamilyAt 0 le_top (by norm_num [gaugeOrder, baseOrder_eq])).v
  · intro ext _ _ g x
    rw [hs.clamp, config_configurationAction_act]
    exact congrArg (fun a => a - E) (Energy.regularOrbitIntegral_act _ _ _ (SobolevGaugeGroup.rot g) _)

public theorem exists_label : ∃ (p : Slope) (φ : TorusAngles), φ ∈ p.labels :=
  ⟨.old, Slope.labels_nonempty .old⟩

section
open MeasureTheory

venues X E
variable {b : HybridGeometry X} {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : Configuration X} {L ε : ℝ}

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
private theorem curvatureControlled_of_energyBounds (hr : Energy.RegularDensities b q B z)
    (hz : B.SmoothConfig ⊤ z) (sol : q.operator B z = 0)
    (hf : Energy.EnergyBounds b q B z L ε)
    (small : ε ≤ Patch.curvatureThreshold) :
    Patch.CurvatureControlled q B z L where
  smooth := hz
  solves := sol
  spin := hf.spin
  small _ _ :=
    (setIntegral_le_integral (hr.integrable (hr.asd.pow 2))
      (.of_forall fun _ => sq_nonneg _)).trans (hf.asd.trans small)

end

private theorem PairedProblem.act_free (P : PairedProblem) {x : P.ExteriorSpace}
    (hf : Energy.FreePoint (configuration x)) :
    ∀ g, P.actE g x = x → g = 1 := by
  intro g stab
  have hg : P.e.bundle.Gauge P.e.bundle 1 g.val :=
    ⟨SobolevGaugeGroup.hSm g (k := 1) (by norm_num [gaugeOrder, baseOrder_eq]), SobolevGaugeGroup.rot g⟩
  have xsg : P.e.bundle.SmoothConfig 1 (configuration x) :=
    (sobolevConfig_config x).xSm_of_le 1 (by norm_num [gaugeOrder, baseOrder_eq])
  have stab_raw := congrArg (configuration (B := P.e.bundle)) stab
  rw [PairedProblem.actE, config_configurationAction_act] at stab_raw
  exact SobolevGaugeGroup.val_injective (Bundle.gauge_eq_one_of_act_of_free P.fact.out xsg hg stab_raw hf)

private theorem relax_near {p φ ε ε' u v y} (hle : ε ≤ ε')
    (h : NearCap p φ ε u v y) : NearCap p φ ε' u v y := by
  obtain ⟨g, hg, hd⟩ := h.cap
  exact ⟨h.exteriorTrace.trans_le hle, h.capTrace.trans_le hle, g, hg, hd.trans_le hle⟩

private theorem small_exp {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, Real.exp (-R) ≤ δ :=
  Real.tendsto_exp_neg_atTop_nhds_zero.eventually (ge_mem_nhds hδ)

public theorem safety {A C L η : ℝ} (eff : Energy.EstimateConstants A C L η) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ ε > 0, ∀ᶠ R in atTop,
      ∀ (P : PairedProblem), P.ρ = ρ → ∀ b E e t, Energy.Small η E e t → E ≤ Real.exp (-R) →
        Surgery P.s b A C E e t → Holonomy.ExteriorHolonomy P.s.exteriorOrientation b R P.tubeE → P.HasUniformBounds L ε := by
  filter_upwards [self_mem_nhdsWithin, ChernWeil.bound_pair eff,
      eventually_clearFrontier _ Chambers.isCompact_alcove L] with ρ pos bounds front
  intro ε hε
  -- How tiny the energy and short holonomy must be to improve the frontier
  obtain ⟨δ, hδ, front'⟩ := front (min ε ρ) (lt_min hε pos)
  filter_upwards [Holonomy.ExteriorHolonomy.sampled L hδ, small_exp hδ, small_exp Patch.curvatureThreshold_pos]
    with R sample tiny tiny'
  rintro P rfl b E e t small exp surgery hol tx θ h x y live clear
  have raw := live.raw clear
  obtain ⟨cl, ready, faint, hf, aux, faint'⟩ :=
    bounds small surgery P.sector P.label raw
  have base := HybridGeometry.good_ordinary DiskBundle.orient (aux.good.metric (aux.bundle.push SpinGaugeGroup.rot))
  have reg := Energy.regular base aux.good aux.orient rfl aux.bundle aux.config
  constructor
  · -- Uniform bounds for fixed-geometry compactness
    exact ⟨curvatureControlled_of_energyBounds ready.regular ready.config ready.op faint (exp.trans tiny'),
      curvatureControlled_of_energyBounds reg aux.config aux.op faint' (exp.trans tiny')⟩
  · -- Strict guards, freeness and proximity. Need tiny full energy on
    -- exterior cuff and cap, plus sampled seam holonomies.
    have se := smallEnergyOn_of_energyBounds ready.base ready.bundle ready.associatedEquation.good ready.config faint
      surgery.clean
    have sc := smallEnergyOn_of_energyBounds base aux.bundle aux.good aux.config faint'
      (s := Set.univ) (fun _ _ => rfl)
    have sampled : Sampled δ ⇑(P.exteriorTrace x) := by
      rw [live.edges.exteriorTrace]
      exact sample ready faint exp hol P.exteriorEstimates
    obtain ⟨he, hc, near⟩ := front' P.s.exterior P.exteriorEstimates P.sideE P.compatible.width P.label live.memAlcove
      ready.config ready.op (se.mono le_rfl (exp.trans tiny) (Set.Subset.refl _))
      aux.config aux.op (sc.mono le_rfl (exp.trans tiny) (Set.Subset.refl _))
      live.edges sampled
    exact ⟨cl, he.trans_le (min_le_right _ _), hc.trans_le (min_le_right _ _),
      P.act_free hf, fun ht => relax_near (min_le_left _ _) (near ht)⟩

end Yamabe.Localization.Seam.PairEstimates

end OAI
