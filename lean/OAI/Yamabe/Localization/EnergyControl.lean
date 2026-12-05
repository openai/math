module
public import OAI.Yamabe.Localization.SmallEnergyBounds
public import OAI.Yamabe.Localization.CollarGluingDef

namespace OAI

/-!
Upper bounds on the spinor and curvature supply the hypotheses of the compactness theorem.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public noncomputable section
namespace Yamabe.Localization.Seam.Frontier
open Filter Topology Set MeasureTheory Manifolds Monopole
open scoped Yamabe.NormedInstances

venues X E

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem curvatureControlled_of_smallEnergy {q : Equation X} {B : Bundle X SpinGaugeGroup}
    {z : Configuration X}
    {L ε : ℝ} (he : ε ≤ Patch.curvatureThreshold)
    (hz : B.SmoothConfig ⊤ z) (op : q.operator B z = 0)
    (hd : SmallEnergyOn q B z L ε univ) :
    Patch.CurvatureControlled q B z L where
  smooth := hz
  solves := op
  spin x := hd.spin x (mem_univ x)
  small K hK := (hd.asd_int K hK (subset_univ K)).trans he

end Yamabe.Localization.Seam.Frontier

end

end OAI
