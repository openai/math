module

public import OAI.Yamabe.Gauge.AffineAction
public import OAI.Yamabe.Manifolds.Bundle.SobolevSpace
public import OAI.Yamabe.Sobolev.Domain
import OAI.Yamabe.Manifolds.Bundle.SobolevEmbedding
import OAI.Yamabe.Manifolds.BundleLinearEquiv
import OAI.Yamabe.Manifolds.SmoothWithin.PartialDerivative
public import OAI.Yamabe.Gauge.Configuration
public import OAI.Yamabe.Gauge.LieGroup
public import OAI.Yamabe.Manifolds.InfinitesimalAction
public import OAI.Yamabe.Monopole.Pullback
import OAI.Yamabe.Manifolds.Bundle.SobolevConfigs
import OAI.Yamabe.Manifolds.Bundle.MixedGaugeAction
import OAI.Yamabe.Gauge.GaugeEvaluation
import OAI.Yamabe.Gauge.RegularAction
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Manifolds.Bundle.GaugeDifferential
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity

namespace OAI

/-!
# Linear actions on section spaces

Suppose a group with smooth-space structure acts linearly on raw sections.
To get a smooth representation on Sobolev sections, i.e. a homomorphism
to the general linear group smooth in operator norm, it suffices to check
mixed regularity of one family of sections: namely the action as both group
and Sobolev section inputs vary.

This follows from the local/global mixed regularity criterion, and from
joint smoothness implying operator-norm smoothness for a family of linear
maps, by taking a partial derivative.
-/

set_option maxSynthPendingDepth 8

namespace Yamabe.Gauge
open Manifolds Sobolev
open Set Filter Topology
open scoped Yamabe.NormedInstances

/-! ## Linear actions on section spaces -/

section

variable
  {G : Type} [Group G] [TopologicalSpace G] [Space G]

private theorem gRep_of_joint {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [CompleteSpace U] (L : G → U → U)
    (hs : Smooth ⊤ (fun p : G × U => L p.1 p.2))
    (hadd : ∀ g z w, L g (z + w) = L g z + L g w)
    (hsmul : ∀ g (t : ℝ) z, L g (t • z) = t • L g z)
    (hone : ∀ z, L 1 z = z)
    (hmul : ∀ g h z, L (g * h) z = L g (L h z)) :
    ∃ r : SmoothRepresentation G U, ∀ g z, r.lin g z = L g z := by
  have hc (g : G) : Continuous (L g) :=
    hs.continuous.comp (continuous_const.prodMk continuous_id)
  let R (g : G) : U ≃L[ℝ] U := {
    toFun := L g
    invFun := L g⁻¹
    left_inv z := by rw [← hmul, inv_mul_cancel, hone]
    right_inv z := by rw [← hmul, mul_inv_cancel, hone]
    map_add' := hadd g
    map_smul' := hsmul g
    continuous_toFun := hc _
    continuous_invFun := hc _
  }
  have hR : Smooth ⊤ R := by
    apply smooth_cle_iff.mpr
    have hj : Smooth ⊤ (fun p : G × U => (R p.1).toContinuousLinearMap p.2) := hs
    have hd : Smooth ⊤ (fun p : G × U => fderiv ℝ (R p.1).toContinuousLinearMap p.2) :=
      fun p => (hj p).fderiv_right le_top
    simp only [ContinuousLinearMap.fderiv] at hd
    exact hd.comp (smooth_id.prodMk (smooth_const (y := (0:U))))
  let ρ : G →G (U ≃L[ℝ] U) := {
    toFun := R
    map_one' := ContinuousLinearEquiv.ext (funext hone)
    map_mul' g h := ContinuousLinearEquiv.ext (funext (hmul g h))
    smooth' := hR
  }
  exact ⟨⟨ρ⟩, fun _ _ => rfl⟩

sobDomain X

public theorem gRep_of_mixedSection [CompactSpace X]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : VectorBundle X F} (hV : V.Regular ⊤) (m : ℕ) [HighOrder m]
    (L : G → (X → F) → X → F)
    (hadd : ∀ g z w, L g (z + w) = L g z + L g w)
    (hsmul : ∀ g (t : ℝ) z, L g (t • z) = t • L g z)
    (hone : ∀ z, L 1 z = z)
    (hmul : ∀ g h z, L (g * h) z = L g (L h z))
    (hs : ∀ (p : G × V.SobolevSections m) (x : X),
      V.MixedSection ⊤ m (fun q => L q.1 q.2.val) p x) :
    ∃ r : SmoothRepresentation G (V.SobolevSections m), ∀ g z, (r.lin g z).val = L g z.val := by
  let R (g : G) (z : V.SobolevSections m) : V.SobolevSections m := V.toSobolev m (L g z.val)
  have hR : Smooth ⊤ (fun p : G × V.SobolevSections m => R p.1 p.2) :=
    fun p => ((Bundle.mixedSection_iff hV).mp (hs p)).2
  have hv (g : G) (z : V.SobolevSections m) : (R g z).val = L g z.val :=
    Bundle.val_toSobolev ((Bundle.mixedSection_iff hV).mp (hs (g, z))).1.self_of_nhds
  obtain ⟨r, hr⟩ := gRep_of_joint R hR
    (fun g z w => HilbertSections.val_injective (by rw [hv, HilbertSections.val_add, HilbertSections.val_add, hv, hv, hadd]))
    (fun g t z => HilbertSections.val_injective (by rw [hv, HilbertSections.val_smul, HilbertSections.val_smul, hv, hsmul]))
    (fun z => HilbertSections.val_injective (by rw [hv, hone]))
    (fun g h z => HilbertSections.val_injective (by rw [hv, hv, hv, hmul]))
  exact ⟨r, fun g z => by rw [hr, hv]⟩

end
end Yamabe.Gauge

end OAI

namespace OAI

/-!
# Construction of the Sobolev gauge actions

First package the induced linear representation (at the same Sobolev
level). It suffices to know the representation formulas on raw sections,
and that they are mixed as families when gauges and sections are mixed.

Both linear actions of interest then arise by pullback along smooth gauge
level change. The derivative of level change is compact, giving compact
infinitesimal orbit maps for those representations.

Build the full affine action using the shift furnished by gauge action
on the reference configuration. The orbit velocity formula descends
from its raw version since bounded evaluation commutes with differentiation.
-/

namespace Yamabe.Gauge
open Manifolds Sobolev Monopole
open Set Filter Topology
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

/-! ## Same-level representations -/

section
sobModels X E
variable [CompactSpace X]
  (B : Bundle X SpinGaugeGroup) [Fact (B.Regular ⊤)]
  (m : ℕ) [HighOrder m]

private theorem configRep :
    ∃ r : SmoothRepresentation (SobolevGaugeGroup B m) (ConfigurationSpace B m),
      ∀ g z, (r.lin g z).val = Configuration.linAct g.val z.val := by
  have hv : B.configDifferences.Regular ⊤ := Fact.out (p := B.Regular ⊤) |>.configDifferences
  refine gRep_of_mixedSection hv m (fun g : SobolevGaugeGroup B m => Configuration.linAct g.val)
    (fun g => Configuration.linAct_add _) (fun g t z => Configuration.linAct_smul _ z t)
    Configuration.linAct_one (fun g h => Configuration.linAct_mul _ _) ?_
  intro p x
  exact Bundle.MixedSectionWithin.linAct
    ((Bundle.smoothAt_iff_mixedSection hv).mp (smoothAt_snd (p := p)) x)
    (SobolevGaugeGroup.smoothAt_iff_mixedMap.mp (smoothAt_fst (p := p)) x)

/-! ## Shift -/

private theorem configShift :
    ∃ s : SobolevGaugeGroup B (m+1) → ConfigurationSpace B m, Smooth ⊤ s ∧
      ∀ g, configuration (s g) = B.act B g.val (referenceConfig B) := by
  let c (g : SobolevGaugeGroup B (m+1)) := B.act B g.val (referenceConfig B)
  have href : SobolevConfig B m (referenceConfig B) := by rw [← config_zero (m := m)]; exact sobolevConfig_config _
  have hB : B.Regular ⊤ := Fact.out
  have hc (g : SobolevGaugeGroup B (m+1)) (x : X) : B.MixedConfig ⊤ m c g x :=
    Bundle.MixedConfigWithin.act href.xMixW (hB x) (hB x) (SobolevGaugeGroup.smoothAt_iff_mixedMap.mp smoothAt_id x)
  exact ⟨fun g => toConfigurationSpace B m (c g), fun g => (xMix_iff.mp (hc g)).2,
    fun g => config_toConfigurationSpace (xMix_iff.mp (hc g)).1.self_of_nhds⟩

private theorem affordAct {r : SmoothRepresentation (SobolevGaugeGroup B (m+1)) (ConfigurationSpace B m)}
    (hr : ∀ g z, (r.lin g z).val = Configuration.linAct g.val z.val) :
    ∃ a : AffineAction (SobolevGaugeGroup B (m+1)) (ConfigurationSpace B m), a.toSmoothRepresentation = r ∧
      ∀ g z, configuration (a.act g z) = B.act B g.val (configuration z) := by
  obtain ⟨s, hs, he⟩ := configShift B m
  have ha (g) (z) : configuration (r.lin g z + s g) = B.act B g.val (configuration z) := by
    rw [add_comm, config_add, he, hr, config_eq z]
    exact (Bundle.act_add ..).symm
  have hm (g h) : s (g * h) = r.lin g (s h) + s g := by
    apply config_injective
    rw [he, ha, he]
    have hB : B.Regular ⊤ := Fact.out
    have h1 : B.Regular 1 := hB.of_le le_top
    have hk (u : SobolevGaugeGroup B (m+1)) : B.SmoothBundleMap B 1 u.val := by
      simpa using u.hSm (k := 1) (by have := high_order m; omega)
    exact Bundle.act_mul h1 h1 h1 (hk h) (hk g) _
  exact ⟨⟨r, s, hs, hm⟩, rfl, ha⟩

/-! ## Velocity formula -/

private theorem velocity_formula
    {a : AffineAction (SobolevGaugeGroup B (m+1)) (ConfigurationSpace B m)}
    (ha : ∀ g z, configuration (a.act g z) = B.act B g.val (configuration z))
    (z : ConfigurationSpace B m) (ξ : B.gaugeAlgebraBundle.SobolevSections (m+1)) :
    (a.velocity z ξ).val = B.actionDerivative ξ.val (configuration z) := by
  funext x
  let g (t : ℝ) := Lie.exp (SobolevGaugeGroup B (m+1)) (t • ξ)
  have hd : HasDerivAt (fun t => (a.act (g t) z).val x) ((a.velocity z ξ).val x) 0 :=
    (HilbertSections.eval x).hasFDerivAt.comp_hasDerivAt 0 (a.hasDerivAt_exp_smul z ξ)
  have hd' : HasDerivAt (fun t => B.act B (g t).val (configuration z) x) ((a.velocity z ξ).val x) 0 := by
    simp_rw [← ha (z := z), config_eq (a.act _ _)]
    exact hd.const_add (referenceConfig B x)
  apply hd'.unique
  have hB : B.Regular ⊤ := Fact.out
  have hξ : B.gaugeAlgebraBundle.SmoothSection 1 ξ.val := ξ.property.smoothSection hB.gaugeAlgebraBundle (by
    exact_mod_cast (show 1 + 4 ≤ m+1 by have := high_order m; omega))
  exact Bundle.hasDerivAt_act_exp (hξ x) (configuration z)

public theorem configurationAction_exists :
    ∃ a : AffineAction (SobolevGaugeGroup B (m+1)) (ConfigurationSpace B m),
      (∀ g z, configuration (a.act g z) = B.act B g.val (configuration z)) ∧
      (∀ g z, (a.lin g z).val = Configuration.linAct g.val z.val) ∧
      (∀ z (ξ : B.gaugeAlgebraBundle.SobolevSections (m+1)), (a.velocity z ξ).val = B.actionDerivative ξ.val (configuration z)) ∧
      a.toSmoothRepresentation.CompactDerivative ∧
      (∃ r : SmoothRepresentation (SobolevGaugeGroup B m) (ConfigurationSpace B m),
         ∀ (g : SobolevGaugeGroup B (m+1)) (h : SobolevGaugeGroup B m), g.val = h.val → a.lin g = r.lin h) := by
  obtain ⟨r, hr⟩ := configRep B m
  let ι := SobolevGaugeGroup.lower B (m+1) m (by omega)
  have hi (g) : (ι g).val = g.val := SobolevGaugeGroup.val_lower ..
  have hr' (g z) :
      ((r.pull ι).lin g z).val = Configuration.linAct g.val z.val :=
    (hr (ι g) z).trans (by rw [hi])
  obtain ⟨a, he, ha⟩ := affordAct B m hr'
  refine ⟨a, ha, ?_, velocity_formula B m ha, ?_, r, ?_⟩
  · rw [he]
    exact hr'
  · rw [he]
    exact r.compactDerivative_pull_of_compact ι (SobolevGaugeGroup.compact_dLie_lower B (by omega))
  · intro g h hv
    rw [he]
    exact congrArg r.lin (SobolevGaugeGroup.val_injective ((hi g).trans hv))

end

/-! ## Output representation -/

sobDomain X
variable [CompactSpace X]
  (B : Bundle X SpinGaugeGroup) [Fact (B.Regular ⊤)]
  (m : ℕ) [HighOrder m]

private theorem outputRep :
    ∃ r : SmoothRepresentation (SobolevGaugeGroup B m) (OutputSpace B m),
      ∀ g y, (r.lin g y).val = Output.act g.val y.val := by
  cases domain X
  have hv : B.equationTarget.Regular ⊤ := Fact.out (p := B.Regular ⊤) |>.equationTarget
  refine gRep_of_mixedSection hv m (fun g : SobolevGaugeGroup B m => Output.act g.val)
    (fun g => Output.act_add _) (fun g t z => Output.act_smul _ z t)
    Output.act_one (fun g h => Output.act_mul _ _) ?_
  intro p x
  exact Bundle.MixedSectionWithin.output_act
    ((Bundle.smoothAt_iff_mixedSection hv).mp (smoothAt_snd (p := p)) x)
    (SobolevGaugeGroup.smoothAt_iff_mixedMap.mp (smoothAt_fst (p := p)) x)

public theorem outputRepresentation_exists :
    ∃ r : SmoothRepresentation (SobolevGaugeGroup B (m+2)) (OutputSpace B m),
      (∀ g y, (r.lin g y).val = Output.act g.val y.val) ∧ r.CompactDerivative := by
  obtain ⟨r, hr⟩ := outputRep B m
  let ι := SobolevGaugeGroup.lower B (m+2) m (by omega)
  have hi (g) : (ι g).val = g.val := SobolevGaugeGroup.val_lower ..
  exact ⟨r.pull ι, fun g y => (hr (ι g) y).trans (by rw [hi]),
    r.compactDerivative_pull_of_compact ι (SobolevGaugeGroup.compact_dLie_lower B (by omega))⟩

end Yamabe.Gauge

end OAI

namespace OAI

public section
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8
namespace Yamabe.Gauge
open Manifolds Sobolev Monopole

section
sobModels X E
variable [CompactSpace X]

end
section
sobDomain X
variable [CompactSpace X]

end
end Yamabe.Gauge

end
end OAI

namespace OAI

/-!
# Gauge action on Sobolev configurations and outputs

Smooth affine action and smooth representation, respectively.
-/

public section
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8
noncomputable section

namespace Yamabe.Gauge
open Manifolds Sobolev Monopole

section
sobModels X E
variable [CompactSpace X]
  (B : Bundle X SpinGaugeGroup) [Fact (B.Regular ⊤)] (m : ℕ) [HighOrder m]

/-- Gauge action on configurations. -/
def configurationAction : AffineAction (SobolevGaugeGroup B (m+1)) (ConfigurationSpace B m) :=
  (configurationAction_exists B m).choose

theorem configurationAction_rep_good :
    (configurationAction B m).toSmoothRepresentation.CompactDerivative :=
  (configurationAction_exists B m).choose_spec.2.2.2.1

/-- Linear part extends to gauges of one less derivative. -/
theorem exists_configurationAction_rep :
    ∃ r : SmoothRepresentation (SobolevGaugeGroup B m) (ConfigurationSpace B m),
      ∀ (g : SobolevGaugeGroup B (m+1)) (h : SobolevGaugeGroup B m),
        g.val = h.val → (configurationAction B m).lin g = r.lin h :=
  (configurationAction_exists B m).choose_spec.2.2.2.2

variable {B} {m}

theorem config_configurationAction_act (g : SobolevGaugeGroup B (m+1)) (z : ConfigurationSpace B m) :
    configuration ((configurationAction B m).act g z) = B.act B g.val (configuration z) :=
  (configurationAction_exists B m).choose_spec.1 g z

theorem configurationAction_lin (g : SobolevGaugeGroup B (m+1)) (z : ConfigurationSpace B m) :
    ((configurationAction B m).lin g z).val = Configuration.linAct g.val z.val :=
  (configurationAction_exists B m).choose_spec.2.1 g z

theorem configurationAction_velocity (z : ConfigurationSpace B m)
    (ξ : B.gaugeAlgebraBundle.SobolevSections (m+1)) :
    ((configurationAction B m).velocity z ξ).val = B.actionDerivative ξ.val (configuration z) :=
  (configurationAction_exists B m).choose_spec.2.2.1 z ξ

end
section
sobDomain X
variable [CompactSpace X]
  (B : Bundle X SpinGaugeGroup) [Fact (B.Regular ⊤)] (m : ℕ) [HighOrder m]

/-- Gauge representation on the equation space. -/
def outputRepresentation : SmoothRepresentation (SobolevGaugeGroup B (m+2)) (OutputSpace B m) :=
  (outputRepresentation_exists B m).choose

theorem outputRepresentation_good : (outputRepresentation B m).CompactDerivative :=
  (outputRepresentation_exists B m).choose_spec.2

variable {B} {m}

theorem outputRepresentation_lin (g : SobolevGaugeGroup B (m+2)) (y : OutputSpace B m) :
    ((outputRepresentation B m).lin g y).val = Output.act g.val y.val :=
  (outputRepresentation_exists B m).choose_spec.1 g y

end

end Yamabe.Gauge

end

end

end OAI
