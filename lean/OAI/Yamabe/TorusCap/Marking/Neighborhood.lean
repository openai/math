module

public import OAI.Yamabe.TorusCap.Marking.NeighborhoodSeed
public import OAI.Yamabe.Localization.ClosedPathConditions

namespace OAI

@[expose] public section
noncomputable section

namespace Yamabe.TorusCap.Marking

open Yamabe.Manifolds Yamabe.Monopole Yamabe.Clutching.MarkedFillings
open scoped Yamabe.NormedInstances
set_option autoImplicit false
set_option maxSynthPendingDepth 8

open Yamabe.Clutching Yamabe.Fredholm Yamabe.Localization.Closed

venue X (Rn 4)

/-- Old slope's initial path.

Full gauge islands run from canonical seed to surgery (endpoint with
guard released). On that path, lifted cap holonomies stay in the window,
so we may restrict both gauge group and island using a cap mark. -/
structure Opening (o : Orientation X) (P : Bundle X SO4)
    (j : DiskBundle → X) (r : DiskBundle → SO4)
    (q : Equation X)
    extends PathConditions o P q where
  seed : OpeningSeed o P j r (path 0) (guard 0)
  window : ∀ B : Bundle X SpinGaugeGroup, B.Regular ⊤ → B.rotationBundle = P → charge o B.adjointGaugeBundle = target →
    ∀ v, IsMark j r B v → ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ z,
    SolutionSet (path a) B z → guard a B z →
      Label.holonomyPair (restriction j B v z) ∈ Label.window .old

end Yamabe.TorusCap.Marking

end

end

end OAI
