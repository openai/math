module

public import OAI.NumberTheory.Langlands.LatticeModifications.RaySteam.Public
import OAI.NumberTheory.Langlands.LatticeModifications.RaySteam.Roll
import OAI.NumberTheory.Langlands.LatticeModifications.RaySteam.Press
import OAI.NumberTheory.Langlands.LatticeModifications.RaySteam.Slit
import OAI.NumberTheory.Langlands.LatticeModifications.RaySteam.Seam
import OAI.NumberTheory.Langlands.LatticeModifications.RaySteam.Steam
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Closure

/-!
# The fee estimate Estimate joint prices by testing for
activation on chords from the probes themselves (`Seam`); we can even
use short individual tests, thanks to an initial splitting argument
and uniform-in-duration trials control.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.RaySteam

theorem fee : Fee := by
  exact @roll Compression.Closure.finiteAPI Compression.Closure.thermalAPI
    Compression.Closure.realAPI Compression.Closure.readAPI
    (@press Compression.Closure.finiteAPI (@seam @slit @steam))

end OAI.NumberTheory.Langlands.LatticeModifications.RaySteam
