module

public import OAI.Yamabe.TorusCap.Boundary.CollarCutDefinitions
public import OAI.Yamabe.Manifolds.MeasuredManifold
import OAI.Yamabe.TorusCap.Boundary.CollarCompatibility

namespace OAI

set_option autoImplicit false

public section

namespace Yamabe.TorusCap.Boundary.Collar
open RestrictionCalculus
open Manifolds Monopole Set

venues X EX
venues L EL
venues R ER
include EX EL ER

variable {g : Glue L R X Tor3} {b : BundleGluing L R X Tor3 SpinGaugeGroup}

omit [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER] [Model R ER] [RegularModel R ⊤] ER
    [MeasurableSpace R] [T2Space R] [SecondCountableTopology R] [LocallyCompactSpace R]
    [BorelSpace R] [Unparameterized R] [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X]
    [FiniteDimensional ℝ EL] [MeasurableSpace L] [T2Space L] [SecondCountableTopology L]
    [LocallyCompactSpace L] [BorelSpace L] [Unparameterized L] in
theorem cutConfig_left (hg : g.Regular) (hb : b.Compatible g) (z : Configuration X) :
    EqOn (cutConfig g.leftTube b.left
        ((b.whole.bundle.pull g.left).act b.left.bundle b.identifyLeft (Configuration.pull g.left z)))
      (cutConfig g.tube b.whole z) g.leftTube.domain :=
  (linkLeft hg hb).cut z

omit [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [Model L EL] [RegularModel L ⊤] EL
    [MeasurableSpace L] [T2Space L] [SecondCountableTopology L] [LocallyCompactSpace L]
    [BorelSpace L] [Unparameterized L] [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X]
    [FiniteDimensional ℝ ER] [MeasurableSpace R] [T2Space R] [SecondCountableTopology R]
    [LocallyCompactSpace R] [BorelSpace R] [Unparameterized R] in
theorem cutConfig_right (hg : g.Regular) (hb : b.Compatible g) (z : Configuration X) :
    EqOn (cutConfig g.rightTube b.right
        ((b.whole.bundle.pull g.right).act b.right.bundle b.identifyRight (Configuration.pull g.right z)))
      (cutConfig g.tube b.whole z) g.rightTube.domain :=
  (linkRight hg hb).cut z

end Yamabe.TorusCap.Boundary.Collar

end
end OAI
