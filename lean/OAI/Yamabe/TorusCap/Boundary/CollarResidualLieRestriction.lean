module

public import OAI.Yamabe.TorusCap.Boundary.CollarRestrictionDefinitions
public import OAI.Yamabe.TorusCap.Boundary.CollarGaugeTrace
public import OAI.Yamabe.TorusCap.Boundary.CollarStandardEquation
import OAI.Yamabe.Gauge.Restriction
import OAI.Yamabe.Gauge.ConfigurationAction
import OAI.Yamabe.Gauge.EquationRestriction
import OAI.Yamabe.Manifolds.Tube.Differential
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.TorusCap.Boundary.CollarGaugeOutputJets
import OAI.Yamabe.Manifolds.FramedBundle.SectionGluing

namespace OAI

/-!
# Restrictions in the glued setting

For a vector bundle associated to the structure group,
we already know the gluing criterion for Sobolev sections:
compare all normal jets in the collar frame. This applies
directly to the gauge Lie algebra as well as the target
bundle of the equations.
-/

set_option autoImplicit false

public section
noncomputable section

namespace Yamabe.TorusCap.Boundary.Collar
open RestrictionCalculus
open Manifolds Sobolev OAI.Yamabe.Boundary Monopole Gauge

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

omit ER [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [CompactSpace X] [DimensionLEFour EX]
    [FiniteDimensional ℝ EL] [MeasurableSpace L] [T2Space L] [SecondCountableTopology L]
    [LocallyCompactSpace L] [BorelSpace L] [Unparameterized L] [CompactSpace L] [DimensionLEFour EL]
    [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER] [Model R ER]
    [MeasurableSpace R] [T2Space R] [SecondCountableTopology R] [LocallyCompactSpace R]
    [BorelSpace R] [Unparameterized R] [RegularModel R ⊤] [CompactSpace R] [DimensionLEFour ER] in
theorem ok_leftRestriction (hg : g.Regular) (hb : b.Compatible g) : (leftRestriction g b).Regular :=
  ⟨hg.smooth_left, fun x => (hg.diffEquiv_left x).bijective, hb.regular_left_map⟩

omit ER [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [DimensionLEFour EX]
    [FiniteDimensional ℝ EL] [MeasurableSpace L] [T2Space L] [SecondCountableTopology L]
    [LocallyCompactSpace L] [BorelSpace L] [Unparameterized L] [RegularModel L ⊤] [CompactSpace L] [DimensionLEFour EL]
    [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER] [TopologicalSpace R]
    [Space R] [Model R ER] [MeasurableSpace R] [T2Space R] [SecondCountableTopology R]
    [LocallyCompactSpace R] [BorelSpace R] [Unparameterized R] [RegularModel R ⊤] [CompactSpace R] [DimensionLEFour ER] in
theorem fits_leftRestriction (g : Glue L R X Tor3) (b : BundleGluing L R X Tor3 SpinGaugeGroup)
    (q : Equation X) :
    (leftRestriction g b).Fits (leftEq g b.rotationBundle q) q := by
  rfl

omit EL [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [CompactSpace X] [DimensionLEFour EX]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [Model L EL]
    [MeasurableSpace L] [T2Space L] [SecondCountableTopology L] [LocallyCompactSpace L]
    [BorelSpace L] [Unparameterized L] [RegularModel L ⊤] [CompactSpace L] [DimensionLEFour EL] [FiniteDimensional ℝ ER]
    [MeasurableSpace R] [T2Space R] [SecondCountableTopology R] [LocallyCompactSpace R]
    [BorelSpace R] [Unparameterized R] [CompactSpace R] [DimensionLEFour ER] in
theorem ok_rightRestriction (hg : g.Regular) (hb : b.Compatible g) : (rightRestriction g b).Regular :=
  ⟨hg.smooth_right, fun x => (hg.diffEquiv_right x).bijective, hb.regular_right_map⟩

omit EL [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [DimensionLEFour EX]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [TopologicalSpace L]
    [Space L] [Model L EL] [MeasurableSpace L] [T2Space L] [SecondCountableTopology L]
    [LocallyCompactSpace L] [BorelSpace L] [Unparameterized L] [RegularModel L ⊤] [CompactSpace L] [DimensionLEFour EL]
    [FiniteDimensional ℝ ER] [MeasurableSpace R] [T2Space R] [SecondCountableTopology R]
    [LocallyCompactSpace R] [BorelSpace R] [Unparameterized R] [RegularModel R ⊤] [CompactSpace R] [DimensionLEFour ER] in
theorem fits_rightRestriction (g : Glue L R X Tor3) (b : BundleGluing L R X Tor3 SpinGaugeGroup)
    (q : Equation X) :
    (rightRestriction g b).Fits (rightEq g b.rotationBundle q) q := by
  rfl

variable [Fact (b.left.bundle.Regular ⊤)] [Fact (b.right.bundle.Regular ⊤)] [Fact (b.whole.bundle.Regular ⊤)]
variable (hg : g.Regular) (hb : b.Compatible g)
include hg hb

/-! ### Residual -/

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace L] [BorelSpace L] [MeasurableSpace R]
    [BorelSpace R] in
private theorem outputSplitting_as :
    outputSplitting g b m = (b.push SpinGaugeGroup.out).splitSobolev g m := by
  apply ContinuousLinearMap.ext
  intro x
  refine Prod.ext (HilbertSections.val_injective ?_) (HilbertSections.val_injective ?_)
  · refine Eq.trans ?_ (BundleGluing.splitSobolev_fst hg (hb.push SpinGaugeGroup.out) x).symm
    exact (ok_leftRestriction hg hb).pullbackOutput_val m x
  · refine Eq.trans ?_ (BundleGluing.splitSobolev_snd hg (hb.push SpinGaugeGroup.out) x).symm
    exact (ok_rightRestriction hg hb).pullbackOutput_val m x

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace L] [BorelSpace L] [MeasurableSpace R]
    [BorelSpace R] in
theorem outputSplitting_injective : Function.Injective (outputSplitting g b m) := by
  rw [outputSplitting_as hg hb]
  exact BundleGluing.splitSobolev_injective hg (hb.push SpinGaugeGroup.out)

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace L] [BorelSpace L] [MeasurableSpace R]
    [BorelSpace R] in
theorem mem_range_outputSplitting_iff
    (x : OutputSpace b.left.bundle m × OutputSpace b.right.bundle m) :
    x ∈ Set.range (outputSplitting g b m) ↔
      ∀ i < m, outputJets g.leftTube b.left m i x.1 = outputJets g.rightTube b.right m i x.2 := by
  rw [outputSplitting_as hg hb]
  refine (BundleGluing.mem_range_splitSobolev_iff hg (hb.push SpinGaugeGroup.out) x).trans ?_
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [outputJets_eq hg.regular_leftTube hb.left hi, outputJets_eq hg.regular_rightTube hb.right hi,
    (Modes.mapEquiv packOut).injective.eq_iff]
  rfl

omit [Fact (b.right.bundle.Regular ⊤)] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace L] [BorelSpace
    L] [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER] [Model R ER]
    [MeasurableSpace R] [T2Space R] [SecondCountableTopology R] [LocallyCompactSpace R]
    [BorelSpace R] [Unparameterized R] [RegularModel R ⊤] [CompactSpace R] [DimensionLEFour ER] ER in
theorem outputLocal_pullYC_left (x : OutputSpace b.whole.bundle m) :
    Set.EqOn (outputLocal g.leftTube b.left ((leftRestriction g b).pullbackOutput m x)) (outputLocal g.tube b.whole x) g.leftTube.domain := by
  rw [outputLocal_rep, outputLocal_rep, (ok_leftRestriction hg hb).pullbackOutput_val]
  intro p hp
  exact congrArg packOut ((hb.push SpinGaugeGroup.out).rep_leftSection x hp)

omit [Fact (b.left.bundle.Regular ⊤)] [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup EL]
    [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [Model L EL] [MeasurableSpace L] [T2Space L]
    [SecondCountableTopology L] [LocallyCompactSpace L] [BorelSpace L] [Unparameterized L] [RegularModel L ⊤]
    [CompactSpace L] [DimensionLEFour EL] [MeasurableSpace R] [BorelSpace R] EL in
theorem outputLocal_pullYC_right (x : OutputSpace b.whole.bundle m) :
    Set.EqOn (outputLocal g.rightTube b.right ((rightRestriction g b).pullbackOutput m x)) (outputLocal g.tube b.whole x) g.rightTube.domain := by
  rw [outputLocal_rep, outputLocal_rep, (ok_rightRestriction hg hb).pullbackOutput_val]
  intro p hp
  exact congrArg packOut ((hb.push SpinGaugeGroup.out).rep_rightSection x hp)

/-! ### Gauge Lie algebra -/

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace L] [BorelSpace L] [MeasurableSpace R]
    [BorelSpace R] hg hb in
private theorem lieSplitting_each :
    lieSplitting g b m =
      ((leftRestriction g b).pullbackGauge m).dLie.prod ((rightRestriction g b).pullbackGauge m).dLie :=
  SmoothGroupHom.dLie_prod _ _

section

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace L] [BorelSpace L] [MeasurableSpace R]
    [BorelSpace R]

private theorem lieSplitting_as :
    lieSplitting g b m = b.gaugeAlgebraBundle.splitSobolev g m := by
  have ha := glue_ok_ga hg hb
  rw [lieSplitting_each]
  apply ContinuousLinearMap.ext
  intro x
  refine Prod.ext (HilbertSections.val_injective ?_) (HilbertSections.val_injective ?_)
  · refine Eq.trans ?_ (BundleGluing.splitSobolev_fst hg ha x).symm
    exact (ok_leftRestriction hg hb).dLie_pullbackGauge_val m x
  · refine Eq.trans ?_ (BundleGluing.splitSobolev_snd hg ha x).symm
    exact (ok_rightRestriction hg hb).dLie_pullbackGauge_val m x

theorem lieSplitting_injective : Function.Injective (lieSplitting g b m) := by
  rw [lieSplitting_as hg hb]
  exact BundleGluing.splitSobolev_injective hg (glue_ok_ga hg hb)

theorem mem_range_lieSplitting_iff
    (x : b.left.bundle.gaugeAlgebraBundle.SobolevSections m × b.right.bundle.gaugeAlgebraBundle.SobolevSections m) :
    x ∈ Set.range (lieSplitting g b m) ↔
      ∀ i < m, lieJets g.leftTube b.left m i x.1 = lieJets g.rightTube b.right m i x.2 := by
  rw [lieSplitting_as hg hb]
  exact BundleGluing.mem_range_splitSobolev_iff hg (glue_ok_ga hg hb) x

theorem lieTrace_dLie_left (ξ : b.whole.bundle.gaugeAlgebraBundle.SobolevSections m) :
    lieTrace g.leftTube b.left m (((leftRestriction g b).pullbackGauge m).dLie ξ) = lieTrace g.tube b.whole m ξ := by
  have h := BundleGluing.left_jetL_splitSobolev hg (glue_ok_ga hg hb) level_pos ξ
  rw [← lieSplitting_as hg hb, lieSplitting_each] at h
  exact h

theorem lieTrace_dLie_right (ξ : b.whole.bundle.gaugeAlgebraBundle.SobolevSections m) :
    lieTrace g.rightTube b.right m (((rightRestriction g b).pullbackGauge m).dLie ξ) = lieTrace g.tube b.whole m ξ := by
  have h := BundleGluing.right_jetL_splitSobolev hg (glue_ok_ga hg hb) level_pos ξ
  rw [← lieSplitting_as hg hb, lieSplitting_each] at h
  exact h

theorem dLie_surjective_left : Function.Surjective ((leftRestriction g b).pullbackGauge m).dLie := by
  intro ξ
  have ha := glue_ok_ga hg hb
  obtain ⟨y, hy⟩ := FramedBundle.exists_jets hg.regular_rightTube ha.right
    (m := m) (fun i => b.gaugeAlgebraBundle.left.normalJet g.leftTube m i ξ)
  obtain ⟨x, hx⟩ := (BundleGluing.mem_range_splitSobolev_iff hg ha (ξ,y)).mpr
    (fun i hi => (hy i hi).symm)
  rw [← lieSplitting_as hg hb, lieSplitting_each] at hx
  exact ⟨x, congrArg Prod.fst hx⟩

theorem dLie_surjective_right : Function.Surjective
    ((rightRestriction g b).pullbackGauge m).dLie := by
  intro ξ
  have ha := glue_ok_ga hg hb
  obtain ⟨y, hy⟩ := FramedBundle.exists_jets hg.regular_leftTube ha.left
    (m := m) (fun i => b.gaugeAlgebraBundle.right.normalJet g.rightTube m i ξ)
  obtain ⟨x, hx⟩ := (BundleGluing.mem_range_splitSobolev_iff hg ha (y,ξ)).mpr hy
  rw [← lieSplitting_as hg hb, lieSplitting_each] at hx
  exact ⟨x, congrArg Prod.snd hx⟩

end

end Yamabe.TorusCap.Boundary.Collar

end

end

end OAI
