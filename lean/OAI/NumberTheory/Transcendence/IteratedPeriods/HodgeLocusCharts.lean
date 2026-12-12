module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.JointDifferentials
public import OAI.NumberTheory.Transcendence.IteratedPeriods.AnalyticHodgeFamilies
public import OAI.Analysis.AnalyticCoordinateSections

/-!
# Local comparison charts for Hodge loci

Local coordinate sections give analytic comparison data on the marked space.
At generic points the Mumford–Tate group with its Tate summand can only
decrease along the germ.
-/

public section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open OAI.Analysis OAI.Analysis.Nash Groups Filter Set Topology

variable {n : Type} [DecidableEq n] [Fintype n]

namespace JointPeriodData

/-- Local holomorphic comparison data, including after adjoining a Tate summand. -/
structure HasAnalyticHodgeLoci (L : JointPeriodData n) : Prop where
  continuous : Continuous L.coordinates
  eventually_mumfordTateGroup_le (t) (ht : L.IsGeneric t) :
    ∀ᶠ y in 𝓝 t, mumfordTateGroupOfAction (withTateAction (L.action y)) ≤ mumfordTateGroupOfAction (withTateAction (L.action t))
  local_comparison_family (t : L.T) : ∃ q, LocalCoordinateSection L.coordinates t q ∧
    ∃ X : ∀ y, RSys (aclQ ((L.coordinates ∘ q) y)) HT n,
    AnalyticHodgeFamily (L.coordinates ∘ q) (L.coordinates t) X ∧
    AnalyticHodgeFamily (L.coordinates ∘ q) (L.coordinates t) (fun y => (X y).sum (archTate _)) ∧
    ∀ y, (X y).T = L.action (q y)

end JointPeriodData

end OAI.NumberTheory.Transcendence.IteratedPeriods
