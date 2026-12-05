module

public import OAI.Yamabe.TorusCap.Marking.Restriction
public import OAI.Yamabe.Manifolds.MeasuredManifold
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Manifolds.Bundle.Basic

namespace OAI

public section

namespace Yamabe.TorusCap.Marking.RestrictionIdentities

open Yamabe.Manifolds Yamabe.Monopole Yamabe.Clutching.MarkedFillings
open scoped Yamabe.NormedInstances
set_option autoImplicit false
set_option maxSynthPendingDepth 8

venues X E
venues D F

variable {j : D → X} {r : D → SO4} {B B' : Bundle X SpinGaugeGroup}
    {v v' : D → SpinGaugeGroup} {n : ℕ∞} {g : X → SpinGaugeGroup}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Model X E] [MeasurableSpace
    X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X]
    [RegularModel X ⊤] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Model D F]
    [MeasurableSpace D] [T2Space D] [SecondCountableTopology D] [LocallyCompactSpace D]
    [BorelSpace D] [Unparameterized D] [RegularModel D ⊤] in
theorem gauge_capGauge (hj : Smooth ⊤ j) (_hB : B.Regular ⊤) (_hB' : B'.Regular ⊤)
    (hv : IsMark j r B v) (hv' : IsMark j r B' v')
    (hg : B.Gauge B' n g) :
    Bundle.Gauge 1 1 n (capGauge j v v' g) := by
  constructor
  · have p := hg.smoothBundleMap.pull (hj.of_le le_top)
    exact ((hv'.sm.of_le le_top).mul p).mul (hv.sm.of_le le_top).inv
  · intro d
    rw [capGauge, map_mul, map_mul, map_inv, hv.rot, hv'.rot, hg.rotationBundle,
      mul_one, mul_inv_cancel]

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ F] [MeasurableSpace D]
    [T2Space D] [SecondCountableTopology D] [LocallyCompactSpace D] [BorelSpace D] [Unparameterized D] in
theorem xSm_restriction (hj : Smooth ⊤ j) (hB : B.Regular ⊤) (hv : IsMark j r B v)
    {z : Configuration X} (hz : B.SmoothConfig n z) :
    Bundle.SmoothConfig 1 n (restriction j B v z) :=
  (hz.pull (hj.of_le le_top) (hB.of_le le_top)).act ((hB.pull hj).of_le le_top)
    Bundle.regular_one (hv.sm.of_le le_top)

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ F] [MeasurableSpace D]
    [T2Space D] [SecondCountableTopology D] [LocallyCompactSpace D] [BorelSpace D] [Unparameterized D] in
theorem restriction_act (hj : Smooth ⊤ j) (hB : B.Regular ⊤) (hB' : B'.Regular ⊤)
    (hv : IsMark j r B v) (hv' : IsMark j r B' v')
    (hg : B.Gauge B' 1 g) (z : Configuration X) :
    restriction j B' v' (B.act B' g z) =
      Bundle.act 1 1 (capGauge j v v' g) (restriction j B v z) := by
  have j₁ : Smooth 1 j := hj.of_le le_top
  have b₁ : (B.pull j).Regular 1 := (hB.pull hj).of_le le_top
  have b'₁ : (B'.pull j).Regular 1 := (hB'.pull hj).of_le le_top
  have k := gauge_capGauge hj hB hB' hv hv' hg
  have fact : capGauge j v v' g * v = v' * (g ∘ j) := by
    funext d
    exact inv_mul_cancel_right (v' d * g (j d)) (v d)
  unfold restriction
  rw [Bundle.pull_act j₁ hg.smoothBundleMap,
      ← Bundle.act_mul b₁ b'₁ Bundle.regular_one (hg.smoothBundleMap.pull j₁) (hv'.sm.of_le le_top),
      ← Bundle.act_mul b₁ Bundle.regular_one Bundle.regular_one (hv.sm.of_le le_top) k.smoothBundleMap, fact]

end Yamabe.TorusCap.Marking.RestrictionIdentities

end
end OAI

namespace OAI

public section

namespace Yamabe.TorusCap.Marking

open Yamabe.Manifolds Yamabe.Monopole Yamabe.Clutching.MarkedFillings
open scoped Yamabe.NormedInstances
set_option autoImplicit false
set_option maxSynthPendingDepth 8

venues X E
venues D F

variable {j : D → X} {r : D → SO4} {B B' : Bundle X SpinGaugeGroup}
    {v v' : D → SpinGaugeGroup} {n : ℕ∞} {g : X → SpinGaugeGroup}

include E F in
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Model X E] [MeasurableSpace
    X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X]
    [RegularModel X ⊤] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Model D F]
    [MeasurableSpace D] [T2Space D] [SecondCountableTopology D] [LocallyCompactSpace D]
    [BorelSpace D] [Unparameterized D] [RegularModel D ⊤] E F in
theorem gauge_capGauge (hj : Smooth ⊤ j) (hB : B.Regular ⊤) (hB' : B'.Regular ⊤)
    (hv : IsMark j r B v) (hv' : IsMark j r B' v')
    (hg : B.Gauge B' n g) :
    Bundle.Gauge 1 1 n (capGauge j v v' g) :=
  RestrictionIdentities.gauge_capGauge hj hB hB' hv hv' hg

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ F] [MeasurableSpace D]
    [T2Space D] [SecondCountableTopology D] [LocallyCompactSpace D] [BorelSpace D] [Unparameterized D] in
theorem xSm_restriction (hj : Smooth ⊤ j) (hB : B.Regular ⊤) (hv : IsMark j r B v)
    {z : Configuration X} (hz : B.SmoothConfig n z) :
    Bundle.SmoothConfig 1 n (restriction j B v z) :=
  RestrictionIdentities.xSm_restriction hj hB hv hz

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ F] [MeasurableSpace D]
    [T2Space D] [SecondCountableTopology D] [LocallyCompactSpace D] [BorelSpace D] [Unparameterized D] in
theorem restriction_act (hj : Smooth ⊤ j) (hB : B.Regular ⊤) (hB' : B'.Regular ⊤)
    (hv : IsMark j r B v) (hv' : IsMark j r B' v')
    (hg : B.Gauge B' 1 g) (z : Configuration X) :
    restriction j B' v' (B.act B' g z) =
      Bundle.act 1 1 (capGauge j v v' g) (restriction j B v z) :=
  RestrictionIdentities.restriction_act hj hB hB' hv hv' hg z

end Yamabe.TorusCap.Marking

end

end OAI
