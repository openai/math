module

public import OAI.Yamabe.PairedFillings.Compatibility
import OAI.Yamabe.TorusCap.DiskBundleGeometry.CoframeIdentities

namespace OAI

set_option autoImplicit false
namespace Yamabe

open Manifolds TorusCap

/-- Repackage orientation hypotheses of a PairedFillings as positivity
of each gluing. -/
public theorem PairedFillings.Compatible.pos {a : PairedFillings} (h : a.Compatible) (p : Slope) :
    (a.glue p).Oriented a.exteriorOrientation DiskBundle.orient (a.orientation p) threeTorusOrientation where
  left := h.left p
  right := h.right p
  tube := h.positive_filling_collar p
  leftTube := by rw [h.left_collar]; exact h.positive_exterior_collar
  rightTube := by rw [h.right_collar]; exact coframe_identities.tube_pos p

end Yamabe

end OAI
