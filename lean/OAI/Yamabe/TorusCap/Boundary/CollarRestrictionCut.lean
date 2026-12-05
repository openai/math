module

public import OAI.Yamabe.TorusCap.Boundary.CollarResidualLieRestriction
public import OAI.Yamabe.TorusCap.Boundary.CollarTrace
import OAI.Yamabe.TorusCap.Boundary.CollarLink
import OAI.Yamabe.TorusCap.Boundary.CollarJetCalculus
import OAI.Yamabe.TorusCap.Boundary.CollarCut
import OAI.Yamabe.Gauge.Restriction
import OAI.Yamabe.Gauge.ConfigurationAction
import OAI.Yamabe.Gauge.EquationRestriction

namespace OAI

/-!
# Restricting absolute configurations

Pullback followed by cutting is cutting globally followed by restriction
to a half-tube. This is functoriality of the pull-and-act operation. Then
jets are also compatible.
-/

set_option autoImplicit false

public section
noncomputable section

namespace Yamabe.TorusCap.Boundary.Collar
open RestrictionCalculus
open Manifolds Sobolev OAI.Yamabe.Boundary Monopole Gauge

open Set Filter

section
venues X EX
include EX

omit [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
private theorem variationLocal_diff (t : Tube X Tor3) (B : FramedBundle X Tor3 SpinGaugeGroup)
    {m : ℕ} (x y : ConfigurationSpace B.bundle m) (p : Cyl) :
    variationLocal t B (x-y).val p = configurationLocal t B (configuration x) p - configurationLocal t B (configuration y) p := by
  have e : configuration x = configuration y + (x-y).val := by rw [← config_sub_config, add_sub_cancel]
  rw [e, configurationLocal_add, Pi.add_apply, add_sub_cancel_left]

end

venues X EX
include EX
variable [CompactSpace X] [DimensionLEFour EX]
venues L EL
include EL
variable [CompactSpace L] [DimensionLEFour EL]
venues R ER
include ER
variable [CompactSpace R] [DimensionLEFour ER]

variable {g : Glue L R X Tor3} {b : BundleGluing L R X Tor3 SpinGaugeGroup} {q : Equation X} {m : ℕ} [HighOrder m]
variable [Fact (b.left.bundle.Regular ⊤)] [Fact (b.right.bundle.Regular ⊤)] [Fact (b.whole.bundle.Regular ⊤)]

section
variable (hg : g.Regular) (hb : b.Compatible g)
include hg hb

omit [Fact (b.right.bundle.Regular ⊤)] ER [MeasurableSpace X] [BorelSpace X] [MeasurableSpace L]
    [BorelSpace L] [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER] [Model R
    ER] [MeasurableSpace R] [T2Space R] [SecondCountableTopology R] [LocallyCompactSpace R]
    [BorelSpace R] [Unparameterized R] [RegularModel R ⊤] [CompactSpace R] [DimensionLEFour ER] in
theorem configurationLocal_pullXC_left (x : ConfigurationSpace b.whole.bundle m) :
    Set.EqOn (configurationLocal g.leftTube b.left (configuration ((leftRestriction g b).pullbackConfig m x)))
      (configurationLocal g.tube b.whole (configuration x)) g.leftTube.domain := by
  rw [(ok_leftRestriction hg hb).config_pullbackConfig]
  exact fun _ hp => congrArg pack (cutConfig_left hg hb (configuration x) hp)

omit [Fact (b.left.bundle.Regular ⊤)] EL [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup EL]
    [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [Model L EL] [MeasurableSpace L] [T2Space L]
    [SecondCountableTopology L] [LocallyCompactSpace L] [BorelSpace L] [Unparameterized L] [RegularModel L ⊤]
    [CompactSpace L] [DimensionLEFour EL] [MeasurableSpace R] [BorelSpace R] in
theorem configurationLocal_pullXC_right (x : ConfigurationSpace b.whole.bundle m) :
    Set.EqOn (configurationLocal g.rightTube b.right (configuration ((rightRestriction g b).pullbackConfig m x)))
      (configurationLocal g.tube b.whole (configuration x)) g.rightTube.domain := by
  rw [(ok_rightRestriction hg hb).config_pullbackConfig]
  exact fun _ hp => congrArg pack (cutConfig_right hg hb (configuration x) hp)

omit [Fact (b.right.bundle.Regular ⊤)] ER [MeasurableSpace X] [BorelSpace X] [MeasurableSpace L]
    [BorelSpace L] [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER] [Model R
    ER] [MeasurableSpace R] [T2Space R] [SecondCountableTopology R] [LocallyCompactSpace R]
    [BorelSpace R] [Unparameterized R] [RegularModel R ⊤] [CompactSpace R] [DimensionLEFour ER] in
theorem variationLocal_pullXC_left (x : ConfigurationSpace b.whole.bundle m) :
    Set.EqOn (variationLocal g.leftTube b.left (((leftRestriction g b).pullbackConfig m).contLinear x))
      (variationLocal g.tube b.whole x) g.leftTube.domain := by
  intro p hp
  have hd : ((leftRestriction g b).pullbackConfig m).contLinear x =
      (leftRestriction g b).pullbackConfig m x - (leftRestriction g b).pullbackConfig m 0 := by
    simpa only [vsub_eq_sub, sub_zero] using
      ((leftRestriction g b).pullbackConfig m).contLinear_map_vsub x 0
  rw [hd, variationLocal_diff, configurationLocal_pullXC_left hg hb x hp, configurationLocal_pullXC_left hg hb 0 hp,
    ← variationLocal_diff, sub_zero]

omit [Fact (b.left.bundle.Regular ⊤)] EL [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup EL]
    [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [Model L EL] [MeasurableSpace L] [T2Space L]
    [SecondCountableTopology L] [LocallyCompactSpace L] [BorelSpace L] [Unparameterized L] [RegularModel L ⊤]
    [CompactSpace L] [DimensionLEFour EL] [MeasurableSpace R] [BorelSpace R] in
theorem variationLocal_pullXC_right (x : ConfigurationSpace b.whole.bundle m) :
    Set.EqOn (variationLocal g.rightTube b.right (((rightRestriction g b).pullbackConfig m).contLinear x))
      (variationLocal g.tube b.whole x) g.rightTube.domain := by
  intro p hp
  have hd : ((rightRestriction g b).pullbackConfig m).contLinear x =
      (rightRestriction g b).pullbackConfig m x - (rightRestriction g b).pullbackConfig m 0 := by
    simpa only [vsub_eq_sub, sub_zero] using
      ((rightRestriction g b).pullbackConfig m).contLinear_map_vsub x 0
  rw [hd, variationLocal_diff, configurationLocal_pullXC_right hg hb x hp, configurationLocal_pullXC_right hg hb 0 hp,
    ← variationLocal_diff, sub_zero]

end

namespace GluingCompatible

variable (h : GluingCompatible g b q)
include h

omit EL ER [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [Model L EL]
    [MeasurableSpace L] [T2Space L] [SecondCountableTopology L] [LocallyCompactSpace L]
    [BorelSpace L] [Unparameterized L] [RegularModel L ⊤] [CompactSpace L] [DimensionLEFour EL] [NormedAddCommGroup ER]
    [NormedSpace ℝ ER] [FiniteDimensional ℝ ER] [Model R ER] [MeasurableSpace R] [T2Space R]
    [SecondCountableTopology R] [LocallyCompactSpace R] [BorelSpace R] [Unparameterized R] [RegularModel R ⊤]
    [CompactSpace R] [DimensionLEFour ER] [Fact (b.left.bundle.Regular ⊤)] [Fact (b.right.bundle.Regular ⊤)] [Fact
    (b.whole.bundle.Regular ⊤)] [MeasurableSpace X] [BorelSpace X] in
private theorem change_side {i : ℕ} (hi : i < m) (x : ConfigurationSpace b.whole.bundle m)
    (s : Side) :
    Jet.coeff s (configurationLocal g.tube b.whole (configuration x)) i =
      Jet.coeff g.tube.side (configurationLocal g.tube b.whole (configuration x)) i := by
  have hf := h.whole.regGerm_configurationLocal x
  rw [g.tube_side] at hf
  exact (hf.match_side s _ le_rfl).agrees i hi

omit [Fact (b.right.bundle.Regular ⊤)] ER [MeasurableSpace X] [BorelSpace X] [MeasurableSpace L]
    [BorelSpace L] [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER] [Model R
    ER] [MeasurableSpace R] [T2Space R] [SecondCountableTopology R] [LocallyCompactSpace R]
    [BorelSpace R] [Unparameterized R] [RegularModel R ⊤] [CompactSpace R] [DimensionLEFour ER] in
theorem configurationJets_left {i : ℕ} (hi : i < m) (x : ConfigurationSpace b.whole.bundle m) :
    configurationJets g.leftTube b.left m i ((leftRestriction g b).pullbackConfig m x) = configurationJets g.tube b.whole m i x := by
  apply Modes.coef_injective
  rw [h.left.configurationJets_coef hi, h.whole.configurationJets_coef hi]
  refine (Jet.coeff_congr ?_ i).trans (change_side h hi x _)
  filter_upwards [Jet.dom_mem_nb g.leftTube] with _ hp
  exact configurationLocal_pullXC_left h.glue h.bundle x hp

omit [Fact (b.right.bundle.Regular ⊤)] ER [MeasurableSpace X] [BorelSpace X] [MeasurableSpace L]
    [BorelSpace L] [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER] [Model R
    ER] [MeasurableSpace R] [T2Space R] [SecondCountableTopology R] [LocallyCompactSpace R]
    [BorelSpace R] [Unparameterized R] [RegularModel R ⊤] [CompactSpace R] [DimensionLEFour ER] in
theorem configurationTrace_pullXC_left (x : ConfigurationSpace b.whole.bundle m) :
    configurationTrace g.leftTube b.left m ((leftRestriction g b).pullbackConfig m x) = configurationTrace g.tube b.whole m x := by
  rw [configurationTrace_apply, configurationTrace_apply, configurationJets_left h level_pos]

omit [Fact (b.right.bundle.Regular ⊤)] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace L] [BorelSpace
    L] [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER] [Model R ER]
    [MeasurableSpace R] [T2Space R] [SecondCountableTopology R] [LocallyCompactSpace R]
    [BorelSpace R] [Unparameterized R] [RegularModel R ⊤] [CompactSpace R] [DimensionLEFour ER] ER in
theorem variationTrace_pullXC_left (x : ConfigurationSpace b.whole.bundle m) :
    variationTrace g.leftTube b.left m (((leftRestriction g b).pullbackConfig m).contLinear x) = variationTrace g.tube b.whole m x := by
  have e : (configurationTrace g.leftTube b.left m).comp ((leftRestriction g b).pullbackConfig m) =
      configurationTrace g.tube b.whole m := ContinuousAffineMap.ext (configurationTrace_pullXC_left h)
  exact congrArg (fun f => f.contLinear x) e

omit [Fact (b.left.bundle.Regular ⊤)] EL [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup EL]
    [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [Model L EL] [MeasurableSpace L] [T2Space L]
    [SecondCountableTopology L] [LocallyCompactSpace L] [BorelSpace L] [Unparameterized L] [RegularModel L ⊤]
    [CompactSpace L] [DimensionLEFour EL] [MeasurableSpace R] [BorelSpace R] in
theorem configurationJets_right {i : ℕ} (hi : i < m) (x : ConfigurationSpace b.whole.bundle m) :
    configurationJets g.rightTube b.right m i ((rightRestriction g b).pullbackConfig m x) = configurationJets g.tube b.whole m i x := by
  apply Modes.coef_injective
  rw [h.right.configurationJets_coef hi, h.whole.configurationJets_coef hi]
  refine (Jet.coeff_congr ?_ i).trans (change_side h hi x _)
  filter_upwards [Jet.dom_mem_nb g.rightTube] with _ hp
  exact configurationLocal_pullXC_right h.glue h.bundle x hp

omit [Fact (b.left.bundle.Regular ⊤)] EL [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup EL]
    [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [Model L EL] [MeasurableSpace L] [T2Space L]
    [SecondCountableTopology L] [LocallyCompactSpace L] [BorelSpace L] [Unparameterized L] [RegularModel L ⊤]
    [CompactSpace L] [DimensionLEFour EL] [MeasurableSpace R] [BorelSpace R] in
theorem configurationTrace_pullXC_right (x : ConfigurationSpace b.whole.bundle m) :
    configurationTrace g.rightTube b.right m ((rightRestriction g b).pullbackConfig m x) = configurationTrace g.tube b.whole m x := by
  rw [configurationTrace_apply, configurationTrace_apply, configurationJets_right h level_pos]

omit [Fact (b.left.bundle.Regular ⊤)] [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup EL]
    [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [Model L EL] [MeasurableSpace L] [T2Space L]
    [SecondCountableTopology L] [LocallyCompactSpace L] [BorelSpace L] [Unparameterized L] [RegularModel L ⊤]
    [CompactSpace L] [DimensionLEFour EL] [MeasurableSpace R] [BorelSpace R] EL in
theorem variationTrace_pullXC_right (x : ConfigurationSpace b.whole.bundle m) :
    variationTrace g.rightTube b.right m (((rightRestriction g b).pullbackConfig m).contLinear x) = variationTrace g.tube b.whole m x := by
  have e : (configurationTrace g.rightTube b.right m).comp ((rightRestriction g b).pullbackConfig m) =
      configurationTrace g.tube b.whole m := ContinuousAffineMap.ext (configurationTrace_pullXC_right h)
  exact congrArg (fun f => f.contLinear x) e

end GluingCompatible

end Yamabe.TorusCap.Boundary.Collar

end

end

end OAI
