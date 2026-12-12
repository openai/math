module

public import OAI.Yamabe.LowerBound.CornerCollapse
public import OAI.Yamabe.LowerBound.ScalarCost
public import OAI.Yamabe.Surgery.ReferenceCoordinatesData
public import OAI.Yamabe.Surgery.Drilling.GlueCornerData
import OAI.Yamabe.LowerBound.Corner.Extension
import OAI.Yamabe.LowerBound.SurgeryExtension

/-!
Transfer a collapsing family across the final exceptional torus filling.
-/

namespace OAI

namespace Yamabe.LowerBound
open MetricCollapse Surgery Manifolds

venues X E
venues Y F
variable [CompactSpace X] [CompactSpace Y]

/-- Preserve existence of low-cost collapse through corner surgery,
assuming the pre-surgery collapse is active at the corner with the angular
verticals. -/
public theorem CollapsesAtCorner.fill {e : ExceptionalChart X} {s : FamilyField X}
    (he : CollapsesAtCorner e s) (hs : HasCostBound s)
    {j : ℕ} {f : X ≃ Y}
    (hd : (Surgery.Drilling.cornerSurgery j e.width (Surgery.Drilling.capped 1 e.raw)).IsSurgeryMarking f) :
    ∃ t : FamilyField Y, HasCostBound t := by
  obtain ⟨_, _, ⟨p⟩⟩ := Corner.exists_plug he hd
  obtain ⟨t, ht, -⟩ := p.exists_family_with_cost_bound hs
  exact ⟨t, ht⟩

end Yamabe.LowerBound

end OAI
