module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Avalanche
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Peak
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.BiasClosure
import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.CoreLaw.CoreClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.TimeLaw.TimeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.WinchLaw.WinchClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CurtainClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch

/-! # Descending today -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

attribute [local instance]
  Price.InitialAPI.proved Lab.BookLaw.proved DayLaw.proved
  Pair.Illum.CoreLaw.proved Pair.Illum.TimeLaw.proved Pair.Illum.WinchLaw.proved
  Emission.bareDepotLaw themeGrow

theorem avalanche [DayKit] [Reamp.{0}] [DG.Db.Law] :
    ∀ᶠ t in Day.daytime, Avalanche t.W t.c := by
  filter_upwards [weather, bias] with t we b
  have := we.1
  exact avalanche_peak CurtainLaw.proved b

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
