module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vertical
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure

/-! # Vertical fare receipts -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open _root_.Filter

theorem vertical [DayKit] [Reamp.{0}] : ∀ᶠ t in Day.daytime, Vertical t.W t.c := by
  let := Lab.BookLaw.proved
  let := themeGrow
  let := cableKit
  let := Emission.bareDepotLaw
  filter_upwards [weather] with t both
  let := both.1
  exact Vertical.of _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
