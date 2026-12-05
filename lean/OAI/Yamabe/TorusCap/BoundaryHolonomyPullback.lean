module
public import OAI.Yamabe.TorusCap.Boundary.CollarCutDefinitions
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.NormedInstances.Basic
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Tube.Differential
import OAI.Yamabe.Monopole.ConfigurationPullback
public import OAI.Yamabe.Manifolds.FiniteProducts

namespace OAI

/-! # Absolute pullback of cut fields -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public noncomputable section
namespace Yamabe.TorusCap
open Manifolds Monopole Boundary.Collar Set
open scoped Yamabe.NormedInstances

namespace BoundaryHolonomy

venues X E
variable {A F : Type} [TopologicalSpace A] [Space A] [Model A F]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [RegularModel A ⊤]

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
theorem pull_cut {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup}
    (ht : t.Regular) (hB : B.Compatible t)
    {f : A → Cyl} (hf : Smooth 1 f) (hm : MapsTo f univ t.domain)
    (z : Configuration X) :
    Configuration.pull f (cutConfig t B z)
      = (B.bundle.pull (t.embedding ∘ f)).act 1 (B.frame⁻¹ ∘ f)
          (Configuration.pull (t.embedding ∘ f) z) := by
  have ud := t.uniqueDiffOnLeaves_domain
  have comp : Configuration.pull (t.embedding ∘ f) z =
      Configuration.pull f (Configuration.pullW t.embedding z t.domain) :=
    funext fun x => Configuration.pullW_comp (mem_univ x) uniqueDiffOnLeaves_univ ud
      ((ht.smoothOn _ (hm (mem_univ x))).of_le le_top) (hf _) hm z
  rw [comp]
  have hi : (B.bundle.pull t.embedding).SmoothBundleMapOn 1 1 B.frame⁻¹ t.domain :=
    (hB.smooth_frame.smoothBundleMapOn.of_le le_top).inv
  exact funext fun x => Bundle.pullWithin_actWithin (mem_univ x) uniqueDiffOnLeaves_univ ud
    (hf x) hm (hi _ (hm (mem_univ x))) _

end BoundaryHolonomy

end Yamabe.TorusCap

end

end OAI
