module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Resolution
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Warranty
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Broadcast
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Tape.Broadcast
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Dealer.HighGear

import OAI.NumberTheory.Langlands.LatticeModifications.Day.RiancyDay
import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Kitchen.TravelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ToolsClosure

/-! # Broadcast activation at daytime -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day
open _root_.Filter
open scoped AG.Concrete Concrete

public theorem broadcastHigh [DayKit] :
    ∀ᶠ t in Day.daytime, ∀ p, t.S.Strong p →
      ∀ e (l : t.S.Scope p)
        (h : (t.W.act p e).Warranty t.W.shop l (t.W.fleet p)),
        h.tape.Broadcast (t.W.fleet p) (Iris.broadcast t.S t.c).highGear := by
  let := PIT.shadeTools
  filter_upwards [riancy] with t r p sp e l h
  exact Persona.Kitchen.travel (r p sp e l h)

end OAI.NumberTheory.Langlands.LatticeModifications.Day
