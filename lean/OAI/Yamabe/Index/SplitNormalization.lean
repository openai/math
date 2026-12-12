module

public import OAI.Yamabe.Clutching.ChernWeil
public import OAI.Yamabe.Manifolds.Bundle.Combined
public import OAI.Yamabe.Manifolds.MeasuredManifold

/-!
# Normalization of the index on the split bundle

The full index has a prescribed linear part in the charge. Its value on the split bundle
determines the constant term.
-/

namespace OAI

@[expose] public section
noncomputable section

namespace Yamabe.Index

open Manifolds Monopole Clutching

def fullSlope (k : Node → ℝ) : ℝ :=
  4 * k (some 2) - 12 * k (some 1) - 2 * k (some 0)

venue X E4
variable [CompactSpace X] [Boundaryless X]

/-- The condition that `fullSlope` evaluates to 10 (as at target)
on the charge of the split structure. `SplitIndexNormalized` lets us express
the all-charge full index in the same way as on the smooth sphere. -/
def SplitIndexNormalized (P : Bundle X SO4) (o : Orientation X) : Prop :=
  fullSlope (charge o (P.push SpinGaugeGroup.split).adjointGaugeBundle) = 10

end Yamabe.Index

end

end

end OAI
