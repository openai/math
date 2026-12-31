module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Inspect
public import OAI.NumberTheory.Langlands.LatticeModifications.LooseSeed
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Exhibit
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.CloseGoldwork
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.NearClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.Float
import OAI.NumberTheory.Langlands.DG.DeepClose

/-!
# Closure: loose convention
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

attribute [local instance] viaFoil DG.roofLaw

theorem paintLawLL : PaintLawLL := by
  constructor
  intro _ _ _ _ _ P _ _ _ h
  have k := (hall P h).festival h.setup h.scenery.regionSeed h.scenery.rolesSeed.has
  exact ⟨k.booth.chords,fun _ a => (k.exhibit a).pairLL⟩

theorem paintLawL : PaintLawL := by
  have := paintLawLL
  exact ⟨fun P _ _ _ h _ a => ((PaintLawLL.launch P h).2 _ a).pair⟩

theorem inspectLaw : InspectLaw := by
  constructor
  · exact fun P _ _ _ h π => ((hall P h).lightTorch π).bright
  · exact fun _ _ _ _ h _ _ _ _ _ _ c l u i t => t.final h.setup.stamp c l u i

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
