module

public import OAI.Yamabe.Surgery.Drilling.GlueCornerData
import OAI.Yamabe.Surgery.Drilling.GlueCutData
import OAI.Yamabe.TorusCap.DiskBundleGeometry.TubeIdentities
public import OAI.Yamabe.Surgery.Drilling.GlueCoordinateChartIdentities

/-!
The cylindrical chart gives the local diffeomorphisms required for corner surgery.
-/

namespace OAI

namespace Yamabe.Surgery.Drilling

open CornerGluing

open Manifolds TorusCap

public theorem CornerChart.cornerSurgery_good
    {X : Type} [TopologicalSpace X] [Space X]
    {r : ℝ} {c : AmbientCapPoint → X} (j : ℕ) (ht : CornerChart r c) :
    (cornerSurgery j r c).SurgeryConditions :=
  corner_good j (fun p _ hv => ⟨_, tube_identities.invLA_cyl p hv⟩) ht

end Yamabe.Surgery.Drilling

end OAI
