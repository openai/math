module

public import OAI.Yamabe.CountTransfer.Compatibility
public import OAI.Yamabe.Localization.ClosedPathConditions
public import OAI.Yamabe.TorusCap.Marking.Neighborhood
public import OAI.Yamabe.CountTransfer.Holonomy
public import OAI.Yamabe.Localization.ExteriorConditions
public import OAI.Yamabe.Localization.SeamRestrictionConditions
public import OAI.Yamabe.RoundSphere.Spherical

/-! The localization and isolation hypotheses for transferring the count. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
namespace OAI.Yamabe

open Manifolds TorusCap Monopole TorusCap.Marking Localization.Closed Localization.Seam RoundSphere Filter
open scoped Topology

/-- Inputs to the cap count-transfer theorem, besides sphericality.
Opening supplies calibration and island continuation on the old
filling; EndpointConditions ensures isolation properties on the new one; HolonomyBound
controls cap marking of solutions; ExteriorConditions controls exterior boundary
problems; RestrictionEstimates gets closed solutions into the guard.
ρ is a small guard radius, ε a tolerance. -/
structure CountTransfer.Hypotheses (s : CountTransfer) (ρ ε : ℝ) : Prop extends compatible :
    CountTransfer.Compatible s where
  opening : Nonempty (Opening (s.orientation .old) (s.rotationBundle .old).bundle
    (s.glue .old).right (s.capGauge .old) (s.equation .old))
  endpoint : EndpointConditions (s.orientation .new) (s.rotationBundle .new).bundle (s.equation .new)
  holonomy : s.HolonomyBound
  exterior : ExteriorConditions s ρ ε
  restriction : RestrictionEstimates s ρ

/-- Availability of calibrated two-filling stages for the count transfer
on a fixed new filling. Spaces and equations can vary with the
small parameters; cap models are fixed. This proposition connects the
geometric construction to the
cap theorem. -/
def CountTransfer.AdmitsTransfer (X : MeasuredManifold.{0} (Rn 4)) : Prop :=
  ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ∃ s : CountTransfer, s.Hypotheses ρ ε ∧ s.filling .new = X

end OAI.Yamabe
