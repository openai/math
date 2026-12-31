module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.MesaSlim
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.SliceCut
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.BiasClosure
import OAI.NumberTheory.Langlands.LatticeModifications.XP.TailClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LeapClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.WispyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Closure

/-! # Earn y on Slim -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open _root_.Filter
open scoped AG.Concrete Concrete

theorem mesaSlim [DayKit] [Reamp.{0}] [Oriel.ReceptionAPI] :
    ∀ᶠ t in Day.daytime, ∀ [Payroll t.W], MesaSlim t.W t.d t.r t.c := by
  let := Price.InitialAPI.proved
  let := Lab.BookLaw.proved
  let := sealLaw
  let := themeGrow
  let := cableKit
  let := Emission.bareDepotLaw
  let := Dust.chartKit
  let := DayLaw.proved
  let := Oriel.whAPI
  let := Oriel.bureauAPI
  let := Oriel.tileAPI
  let := XP.tailLaw
  let := Concrete.leap
  filter_upwards [payor, weather, lace] with t pay kit l payroll
  let := kit.1
  let := kit.2
  exact pay.mesaSlim l

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
