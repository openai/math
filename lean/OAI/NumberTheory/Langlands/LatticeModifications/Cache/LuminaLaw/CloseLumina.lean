module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Lumina
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Stand.Glows
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.ScannerLaw.CloseScanner

/-! Closure of year pencil reading law. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache

attribute [local instance]
  DayLaw.proved haveCastLaw haveCanvasLaw ScannerLaw.proved

public theorem LuminaLaw.proved : LuminaLaw := by
  exact ⟨fun h => Stand.glows_of_valid h.choose_spec.prod.valid⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache

