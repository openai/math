module

public import OAI.NumberTheory.Langlands.LatticeModifications.Patchwork.Embroidery
import OAI.NumberTheory.Langlands.LatticeModifications.Patchwork.Assemble
import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.MatinsLaw.MatinsClosure
import OAI.NumberTheory.Langlands.LatticeModifications.SiestaLaw.BridgeClosure

/-! # Three-lane route -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Patchwork

theorem sewLaw : SewLaw := by
  have := SiestaLaw.proved
  have := MatinsLaw.proved
  have := Easel.PaintLaw.proved
  exact assembled

end OAI.NumberTheory.Langlands.LatticeModifications.Patchwork
