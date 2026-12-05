module
public import OAI.Yamabe.TorusCap.DiskBundle.Shift
public import OAI.Yamabe.Manifolds.FramedBundle.Collar

namespace OAI

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Yamabe.TorusCap.DiskBundle
open Yamabe.Manifolds Yamabe.Monopole

/-- SO frame data on the cigar. -/
abbrev framedTangentBundle (p : Slope) : FramedBundle DiskBundle Tor3 SO4 :=
  ⟨1, fun z => shift p (z.2 1)⟩

end Yamabe.TorusCap.DiskBundle

end

end

end OAI
