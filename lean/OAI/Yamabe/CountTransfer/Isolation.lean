module

public import OAI.Yamabe.CountTransfer.Hypotheses
public import OAI.Yamabe.TorusCap.SlopeLabels
import OAI.Yamabe.TorusCap.Marking.LocalDegree
import OAI.Yamabe.TorusCap.Slope.SlopeRoots

/-!
# Isolation for marked counts

Use the window property to shrink the full-gauge island on either filling.
-/

namespace OAI

namespace Yamabe.CountTransfer.SectorSum

open Yamabe.Manifolds Yamabe.Monopole Yamabe.TorusCap Yamabe.Clutching
open Yamabe.TorusCap.Marking

variable {s : CountTransfer} {ρ ε : ℝ}

public theorem _root_.OAI.Yamabe.CountTransfer.Hypotheses.isolated_marked_solutions
    (hs : s.Hypotheses ρ ε)
    {p : FillingSide} {t : TorusAngles} (ht : t ∈ (s.slope p).labels) {B v} (hm : s.Mark p B v) :
    Fredholm.IsolatedLocus (s.equation p) B (gaugeSubgroup (s.glue p).right v)
      (marked (s.slope p) t (s.glue p).right B v (fun _ => True)) := by
  have full : Fredholm.IsolatedLocus (s.equation p) B Set.univ (fun _ => True) := by
    cases p
    · exact hs.opening.some.isolatedLocus B hm.regular_bundle hm.rot hm.charge
    · exact hs.endpoint.isolatedLocus B hm.regular_bundle hm.rot hm.charge
  have hq : (s.equation p).RegularBackground B.rotationBundle := by
    rw [hm.rot]; exact hs.filling_equation p
  exact isolatedLocus_marked (hs.glue p).smooth_right hm.regular_bundle hm.isMark (Slope.root_labels ht) hq
    full (fun c hc _ => hs.holonomy p B v hm c hc.1 hc.2)

end Yamabe.CountTransfer.SectorSum

end OAI
