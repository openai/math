module

public import OAI.Yamabe.Monopole.SpinorBlocks
public import OAI.Yamabe.Monopole.Configurations
public import OAI.Yamabe.Manifolds.Bundle.SobolevSpace

namespace OAI

/-!
# Sobolev configurations

A configuration in `ConfigurationSpace B m` is stored as its deviation from a reference
`referenceConfig B`: a default smooth connection and zero spinor. Thus `ConfigurationSpace B m` is
simply the Hilbert space of Sobolev sections of the configuration bundle.
Use `configuration` to get the actual (raw affine) configuration.

Typically the equation has source `ConfigurationSpace B (m+1)` and target `OutputSpace B m`.
-/

@[expose] public section
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8
noncomputable section

namespace Yamabe.Gauge

open Yamabe Manifolds Monopole

variable {X E : Type}
  [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

abbrev ConfigurationSpace (B : Bundle X SpinGaugeGroup) (m : ℕ) :=
    B.configDifferences.SobolevSections m

abbrev OutputSpace (B : Bundle X SpinGaugeGroup) (m : ℕ) := B.equationTarget.SobolevSections m

/-- Reference configuration. -/
def referenceConfig (B : Bundle X SpinGaugeGroup) : Configuration X :=
  fun x => (B.adjointGaugeBundle.defaultConn x, 0)

/-- Actual field represented by this Sobolev configuration.

By contrast `z.val` (or function coercion) is the deviation from `referenceConfig B`. -/
def configuration {B : Bundle X SpinGaugeGroup} {m : ℕ} (z : ConfigurationSpace B m) :
    Configuration X :=
  fun x => (B.adjointGaugeBundle.defaultConn x + (z x).1, (z x).2)

/-- Deviation from reference. -/
def configDifference (B : Bundle X SpinGaugeGroup) (c : Configuration X) : Configuration X :=
  fun x => ((c x).1 - B.adjointGaugeBundle.defaultConn x, (c x).2)

def SobolevConfig (B : Bundle X SpinGaugeGroup) (m : ℕ) (c : Configuration X) : Prop :=
  B.configDifferences.SobolevSection m (configDifference B c)

/-- Pack a configuration; 0 if not Sobolev. -/
def toConfigurationSpace (B : Bundle X SpinGaugeGroup) (m : ℕ) (c : Configuration X) :
    ConfigurationSpace B m :=
  B.configDifferences.toSobolev m (configDifference B c)

/-- Configurations with trilinear spinor nonzero as a section. -/
def trilinearLocus (B : Bundle X SpinGaugeGroup) (m : ℕ) : Set (ConfigurationSpace B m) :=
  {z | ∃ x, Spinor.tri ((configuration z).v x) ≠ 0}

/-- Configurations with both trilinear spinor and charged spinor nonzero.

Freeness of the gauge action here will be proved under further assumptions. -/
def freeLocus (B : Bundle X SpinGaugeGroup) (m : ℕ) : Set (ConfigurationSpace B m) :=
  trilinearLocus B m ∩ {z | ∃ x, Spinor.charged ((configuration z).v x) ≠ 0}

variable {B : Bundle X SpinGaugeGroup} {m : ℕ} {c : Configuration X}

omit [FiniteDimensional ℝ E] in
theorem config_eq (z : ConfigurationSpace B m) : configuration z = referenceConfig B + z.val := by
  funext x
  exact Prod.ext rfl (zero_add (z x).2).symm

omit [FiniteDimensional ℝ E] in
theorem configDifference_eq (B : Bundle X SpinGaugeGroup) (c : Configuration X) :
    configDifference B c = c - referenceConfig B := by
  funext x
  exact Prod.ext rfl (sub_zero (c x).2).symm

omit [FiniteDimensional ℝ E] in
@[simp] theorem configDifference_config (z : ConfigurationSpace B m) :
    configDifference B (configuration z) = z.val := by
  rw [configDifference_eq, config_eq, add_sub_cancel_left]

omit [FiniteDimensional ℝ E] in
@[simp] theorem toConfigurationSpace_cfg (z : ConfigurationSpace B m) :
    toConfigurationSpace B m (configuration z) = z := by
  rw [toConfigurationSpace, configDifference_config, Bundle.toSobolev_val]

omit [FiniteDimensional ℝ E] in
theorem config_injective : Function.Injective
    (configuration : ConfigurationSpace B m → Configuration X) :=
  Function.LeftInverse.injective (g := toConfigurationSpace B m) (fun z => toConfigurationSpace_cfg z)

omit [FiniteDimensional ℝ E] in
theorem config_toConfigurationSpace (hc : SobolevConfig B m c) :
    configuration (toConfigurationSpace B m c) = c := by
  rw [config_eq, toConfigurationSpace, Bundle.val_toSobolev hc, configDifference_eq, add_sub_cancel]

omit [FiniteDimensional ℝ E] in
theorem sobolevConfig_config (z : ConfigurationSpace B m) :
    SobolevConfig B m (configuration z) := by
  rw [SobolevConfig, configDifference_config]
  exact z.property

omit [FiniteDimensional ℝ E] in
@[simp] theorem config_zero :
    configuration (0 : ConfigurationSpace B m) = referenceConfig B :=
  (config_eq _).trans (add_zero (referenceConfig B))

omit [FiniteDimensional ℝ E] in
theorem config_add (z w : ConfigurationSpace B m) : configuration
    (z + w) = configuration z + w.val := by
  rw [config_eq, config_eq, add_assoc]; rfl

omit [FiniteDimensional ℝ E] in
theorem config_sub_config (z w : ConfigurationSpace B m) : configuration z - configuration w =
    (z - w).val := by
  rw [config_eq, config_eq, add_sub_add_left_eq_sub]; rfl

end Yamabe.Gauge

end

end

end OAI
