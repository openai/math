module

public import OAI.NumberTheory.Langlands.LatticeModifications.GapWalk.ABI
import OAI.NumberTheory.Langlands.LatticeModifications.GapWalk.Walk
import OAI.NumberTheory.Langlands.LatticeModifications.EyeYear.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.SnapClose
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure

/-!
# Activation: gap walk law
 -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.GapWalk

attribute [local instance]
  Oriel.whAPI Oriel.bureauAPI EyeYear.atlas snapLaw
  Oriel.tileAPI DayLaw.proved Lab.BookLaw.proved sealLaw
  themeGrow Emission.bareDepotLaw

theorem law : Law := by
  exact ⟨proven⟩

end OAI.NumberTheory.Langlands.LatticeModifications.GapWalk
