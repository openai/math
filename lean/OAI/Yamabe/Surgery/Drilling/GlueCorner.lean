module

public import OAI.Yamabe.Surgery.Drilling.GlueCornerData
import OAI.Yamabe.Surgery.Drilling.GlueCutData
import OAI.Yamabe.TorusCap.DiskBundleGeometry.TubeIdentities
public import OAI.Yamabe.Surgery.Drilling.GlueCoordinateChartIdentities

namespace OAI

set_option autoImplicit false

namespace Yamabe.Surgery.Drilling

open Yamabe.Surgery.Drilling.CornerGluing

open Manifolds TorusCap

public theorem CornerChart.cornerSurgery_good
    {X : Type} [TopologicalSpace X] [Space X]
    {r : ℝ} {c : AmbientCapPoint → X} (ht : CornerChart r c) :
    (cornerSurgery r c).SurgeryConditions :=
  corner_good (fun p _ hv => ⟨_, tube_identities.invLA_cyl p hv⟩) ht

end Yamabe.Surgery.Drilling

end OAI
