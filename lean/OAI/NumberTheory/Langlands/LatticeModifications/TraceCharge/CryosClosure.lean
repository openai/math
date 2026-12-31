module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Cirrus
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Drift
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CurtainClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosurePlateau
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.IssueClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.BasisClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Denouement.LoftLaw.Belfry
import OAI.NumberTheory.Langlands.LatticeModifications.MileageClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Morning.MorningClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.FerryClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.WispyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.StampClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.BiasClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray ArithmeticIntersections Arith Supply Wall Filigree AG AG.Space Emission
set_option autoImplicit false
open DG _root_.Filter
open scoped AG.Concrete LatticeModifications.Concrete

attribute [local instance]
  Price.InitialAPI.proved Lab.BookLaw.proved DayLaw.proved haveCanvasLaw haveCastLaw
  sealLaw plateauAPI

theorem cirrus [DayKit] [Reamp.{0}] [Db.Law] :
    ∀ᶠ t in Day.daytime, ∀ [Payroll t.W], Cirrus t.W t.c := by
  filter_upwards [weather, payor, stamping, bias, proxy] with t we pay st bi pr P
  let := we.1
  let := Solo.ferry t.W
  let := Morning.proved t.W
  let := Morning.neutralLengths (W := t.W)
  constructor
  intro s _ _
  obtain ⟨_,_,_,_,_,_⟩ := Closure.wt_basis s.roster
  have j : Law.JoinPrinciple t.W.B.R.N.op := (Morning.dawn s.P).join
  let := CurtainLaw.proved j
  let := (haveMileage j).1
  let := Denouement.LoftLaw.proved j
  exact snow_rime s pay.toWidthPayor (st.denom s) bi pr

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge
