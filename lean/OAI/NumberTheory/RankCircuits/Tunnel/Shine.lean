module
-- OAI.NumberTheory.EllipticRank changes: visible kiln.
public import OAI.NumberTheory.RankCircuits.Tunnel.Glance
public import OAI.NumberTheory.RankCircuits.Tunnel.Hearthway

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open NSA Growth
set_option synthInstance.maxSize 4096

namespace Archive
open Igneous Square Leaf Tunnel Arena
variable (z : Archive) [PlaceAPI] [Rails] {s : Slot}

theorem visible_kiln (l : Low s) : Kiln (z.Visible l) := by
  have K : Kiln (fun y => ∃ u, (z.localTube l).Link u y) := by
    simp_rw [show (fun y => ∃ u, (z.localTube l).Link u y) = _ from
      (funext fun y => propext ((z.localTube l).symm.open_end y).symm)]
    exact (z.localTube l).symm.open_kiln
  exact (z.express l).transport_kiln K

end Archive
end OAI.NumberTheory.RankCircuits
