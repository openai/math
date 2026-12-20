module

public import OAI.NumberTheory.ShaFiniteness.Rebuild.Bin
public import OAI.NumberTheory.ShaFiniteness.Fee.Potential

/-!
# Bin credit
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Filter Topology
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} [TapeTheory]

namespace FS.Bin

variable {S : FS D} (b : S.Bin)

/-- Budget assigned to this bin: potential increment. -/
def credit (f : Fee D) := S.phi b.H f b.hi - S.phi b.H f b.lo

end FS.Bin
end OAI.NumberTheory.ShaFiniteness
