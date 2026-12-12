module

public import OAI.Yamabe.CountTransfer.Compatibility
public import OAI.Yamabe.Localization.ClosedPathConditions
public import OAI.Yamabe.TorusCap.Marking.Neighborhood
public import OAI.Yamabe.CountTransfer.Holonomy
public import OAI.Yamabe.Localization.ExteriorConditions
public import OAI.Yamabe.Localization.SeamRestrictionConditions

/-!
Analytic hypotheses for transferring the monopole count across the torus surgery.
-/

@[expose] public section

noncomputable section

namespace OAI.Yamabe

open Manifolds TorusCap Monopole TorusCap.Marking Localization.Closed Localization.Seam Filter
open scoped Topology

/-- Calibration and continuation on the original filling give the initial count.
Isolation, holonomy and restriction estimates control solutions on the new
filling and on the common exterior. -/
structure CountTransfer.Hypotheses (s : CountTransfer) (ρ ε : ℝ) : Prop extends compatible :
    CountTransfer.Compatible s where
  opening : Nonempty (Opening (s.orientation .old) (s.rotationBundle .old).bundle
    (s.glue .old).right (s.capGauge .old) (s.equation .old))
  endpoint : EndpointConditions (s.orientation .new) (s.rotationBundle .new).bundle (s.equation .new)
  holonomy : s.HolonomyBound
  exterior : ExteriorConditions s ρ ε
  restriction : RestrictionEstimates s ρ

/-- Availability of calibrated two-filling stages for the count transfer
on a fixed new filling at family index k. Spaces and equations can vary with the
small parameters; cap models are fixed. This proposition connects the
geometric construction to the cap theorem. -/
def CountTransfer.AdmitsTransfer (k : ℕ) (X : MeasuredManifold.{0} (Rn 4)) : Prop :=
  ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ∃ s : CountTransfer, s.index = k ∧ s.Hypotheses ρ ε ∧ s.filling .new = X

end OAI.Yamabe

end

end
