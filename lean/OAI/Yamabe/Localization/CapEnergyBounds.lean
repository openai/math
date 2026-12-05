module
public import OAI.Yamabe.Localization.SmallEnergyBounds
public import OAI.Yamabe.TorusCap.Boundary.CollarEquations
public import OAI.Yamabe.Monopole.Pullback
import OAI.Yamabe.Localization.EnergyPullback
import OAI.Yamabe.Manifolds.Tube.Differential
import OAI.Yamabe.Manifolds.FiniteProducts

namespace OAI

/-!
Small energy bounds on the cap.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public noncomputable section
namespace Yamabe.Localization.Seam

open Frontier
open Filter Topology Set Manifolds Monopole TorusCap TorusCap.Boundary.Collar
open scoped Yamabe.NormedInstances

venues X EX
venues A EA
venues R ER
include EX EA ER

omit [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA] [Model A EA]
    [MeasurableSpace A] [T2Space A] [SecondCountableTopology A] [LocallyCompactSpace A]
    [BorelSpace A] [Unparameterized A] [RegularModel A ⊤] EA in
theorem SmallEnergyOn.right
    {g : Glue A R X Tor3} {b : BundleGluing A R X Tor3 SpinGaugeGroup}
    {q : Equation X} {z : Configuration X} {L ε : ℝ} {s : Set X}
    (h : SmallEnergyOn q b.whole.bundle z L ε s)
    (ready : GluingCompatible g b q)
    (smooth : b.whole.bundle.SmoothConfig ⊤ z) (sub : range g.right ⊆ s) :
    SmallEnergyOn (rightEq g b.rotationBundle q) b.right.bundle
      ((b.whole.bundle.pull g.right).act b.right.bundle b.identifyRight (Configuration.pull g.right z))
      L ε univ := by
  exact pull_smallEnergy ready.bundle.whole.regular_bundle ready.bundle.right.regular_bundle smooth
    ready.glue.smooth_right ready.glue.invertible_right g.right_inv.injective ready.bundle.regular_right_map h sub

omit [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA] [Model A EA]
    [MeasurableSpace A] [T2Space A] [SecondCountableTopology A] [LocallyCompactSpace A]
    [BorelSpace A] [Unparameterized A] [RegularModel A ⊤] EA [MeasurableSpace X] [T2Space X] [SecondCountableTopology
    X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [MeasurableSpace R] [T2Space R]
    [SecondCountableTopology R] [LocallyCompactSpace R] [BorelSpace R] [Unparameterized R]
    [FiniteDimensional ℝ EX] [FiniteDimensional ℝ ER] in
theorem curvSize_right
    {g : Glue A R X Tor3} {b : BundleGluing A R X Tor3 SpinGaugeGroup}
    {q : Equation X} {z : Configuration X}
    (ready : GluingCompatible g b q)
    (smooth : b.whole.bundle.SmoothConfig ⊤ z) (r : R) :
    let q' := rightEq g b.rotationBundle q
    let z' := (b.whole.bundle.pull g.right).act b.right.bundle b.identifyRight (Configuration.pull g.right z)
    ‖q'.Fplus b.right.bundle z'.A r‖ + ‖q'.Fminus b.right.bundle z'.A r‖ =
      ‖q.Fplus b.whole.bundle z.A (g.right r)‖ + ‖q.Fminus b.whole.bundle z.A (g.right r)‖ := by
  intro q' z'
  have m (a : DensityComponent) : a.mag q' b.right.bundle z' r = a.mag q b.whole.bundle z (g.right r) :=
    pull_mag ready.bundle.whole.regular_bundle ready.bundle.right.regular_bundle smooth ready.glue.smooth_right
      ready.glue.invertible_right ready.bundle.regular_right_map a r
  exact congrArg₂ (· + ·) (m .sd) (m .asd)

end Yamabe.Localization.Seam

end
end OAI
