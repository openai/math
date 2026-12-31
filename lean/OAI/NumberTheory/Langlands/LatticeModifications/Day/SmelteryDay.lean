module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Resolution
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Warranty
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Broadcast
public import OAI.NumberTheory.Langlands.LatticeModifications.Canteen

import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Tape.Riancy.Smelt
import OAI.NumberTheory.Langlands.LatticeModifications.Day.RiancyDay
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.WindingsClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ToolsClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.SummerLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.TicketClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.DrumLaw
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.HoistProof

/-! # Smeltery activation at daytime -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day
open _root_.Filter
open scoped AG.Concrete Concrete

public theorem smeltery [DayKit] [MintLaw] [Probe.PricingAPI] :
    ∀ᶠ t in Day.daytime, ∀ p, t.S.Strong p →
      ∀ e (l : t.S.Scope p)
        (h : (t.W.act p e).Warranty t.W.shop l (t.W.fleet p)),
        h.tape.Smeltery (t.W.fleet p) (Iris.broadcast t.S t.c) := by
  let := PIT.haulReady
  let := PIT.shadeTools
  let := Emission.Years.SummerLaw.proved
  let := Shuttle.ticketLaw
  let := Cache.Fanfare.DrumLaw.proved
  let := PIT.Forge.DialLaw.proved
  let := Stamen.hoist
  filter_upwards [riancy] with t r p sp e l h
  exact Lander.Tape.Riancy.smeltery (r p sp e l h)

end OAI.NumberTheory.Langlands.LatticeModifications.Day
