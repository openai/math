module

public import OAI.Yamabe.Polarization.SobolevSpaces
public import OAI.Yamabe.Gauge.Restriction
import OAI.Yamabe.Gauge.ConfigurationAction
import OAI.Yamabe.Gauge.EquationRestriction

/-!
Restriction of gauges, configurations and equation values intertwines compatible
polarizations on their Sobolev spaces.
-/

namespace OAI

public section
noncomputable section

set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances

namespace Yamabe.Gauge.Restriction.Regular
open Polarization
open Manifolds Sobolev Monopole Gauge Index.GaugeSign

sobModels X₁ E₁
sobModels X₂ E₂
variable [CompactSpace X₁] [CompactSpace X₂]
variable {B₁ : Bundle X₁ SpinGaugeGroup} {B₂ : Bundle X₂ SpinGaugeGroup}
  [Fact (B₁.Regular ⊤)] [Fact (B₂.Regular ⊤)]
variable {p₁ : X₁ → SymbolAction} {p₂ : X₂ → SymbolAction}
variable {r : Restriction B₁ B₂} (hr : r.Regular)
  (hp₁ : IsPolarization B₁ p₁) (hp₂ : IsPolarization B₂ p₂)
  (h : ∀ x, p₁ x = changeFrame (r.u x) (p₂ (r.f x)))
include hr h

variable (m : ℕ) [HighOrder m]

theorem dLie_pullGG_gaugeStructure (z : B₂.gaugeAlgebraBundle.SobolevSections m) :
    (r.pullbackGauge m).dLie (hp₂.gaugeStructure m z) = hp₁.gaugeStructure m ((r.pullbackGauge m).dLie z) := by
  apply HilbertSections.ext
  intro x
  rw [hp₁.gaugeStructure_apply, hr.dLie_pullbackGauge_val, hr.dLie_pullbackGauge_val]
  dsimp only
  rw [hp₂.gaugeStructure_apply, adGauge_of_changeFrame (h x)]

theorem contLinear_pullXC_fieldStructure (z : ConfigurationSpace B₂ m) :
    (r.pullbackConfig m).contLinear (hp₂.fieldStructure m z) = hp₁.fieldStructure m ((r.pullbackConfig m).contLinear z) := by
  apply HilbertSections.ext
  intro x
  rw [hp₁.fieldStructure_apply, hr.contLinear_pullbackConfig_val, hr.contLinear_pullbackConfig_val,
      funext (hp₂.fieldStructure_apply z)]
  exact Prod.ext
    (ContinuousLinearMap.ext fun v => adGauge_of_changeFrame (h x) ((z (r.f x)).1 (diff r.f x v)))
    (pos_of_changeFrame (h x) (z (r.f x)).2)

theorem pullYC_equationStructure (z : OutputSpace B₂ m) :
    r.pullbackOutput m (hp₂.equationStructure m z) = hp₁.equationStructure m (r.pullbackOutput m z) := by
  apply HilbertSections.ext
  intro x
  rw [hp₁.equationStructure_apply, hr.pullbackOutput_val, hr.pullbackOutput_val, funext (hp₂.equationStructure_apply z)]
  exact Prod.ext (sd_of_changeFrame (h x) (z (r.f x)).1)
    (neg_of_changeFrame (h x) ⟨hp₁.square x, hp₁.comm x⟩ (z (r.f x)).2)

end Yamabe.Gauge.Restriction.Regular

end

end

end OAI
