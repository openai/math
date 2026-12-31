module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Lace
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Proxy
import OAI.NumberTheory.Langlands.ProxyProof
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Dart
import OAI.NumberTheory.Langlands.LatticeModifications.LaceProof
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.WispyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure

/-! # Both palettes -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open _root_.Filter

theorem lace [DayKit] [Reamp.{0}] : ∀ᶠ t in Day.daytime, Lace t.W t.c := by
  let := Lab.BookLaw.proved
  let := themeGrow
  let := cableKit
  let := Emission.bareDepotLaw
  filter_upwards [weather, payday, payor] with t both payroll pay
  let := both.1
  exact pay.lace

theorem bias [DayKit] [Reamp.{0}] : ∀ᶠ t in Day.daytime, Bias t.W t.c := by
  let := Price.InitialAPI.proved
  let := Lab.BookLaw.proved
  let := themeGrow
  let := cableKit
  let := Emission.bareDepotLaw
  filter_upwards [weather, lace] with t both l
  let := both.1
  exact l.bias

theorem proxy [DayKit] [Reamp.{0}] : ∀ᶠ t in Day.daytime, Proxy t.W t.c := by
  let := themeGrow
  let := cableKit
  let := Emission.bareDepotLaw
  filter_upwards [weather, bias] with t both b
  let := both.1
  exact b.proxy

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
