module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Resolution
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Warranty
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Broadcast
public import OAI.NumberTheory.Langlands.LatticeModifications.Responds
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.BroadcastClosure
import OAI.NumberTheory.Langlands.LatticeModifications.EagleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Persona.CareerClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MailDay
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.CloseTravel
import OAI.NumberTheory.Langlands.LatticeModifications.Day.SmelteryDay
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon.PolicyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Earn

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open ArithmeticShtukas
open _root_.Filter
open scoped AG.Concrete Concrete

public theorem terminalAuth [DayKit] [MintLaw] [DG.RoofLaw] [Probe.PricingAPI] :
    ∀ᶠ t in Day.daytime, ∀ p, t.S.Strong p →
      ∀ e (l : t.S.Scope p)
        (h : (t.W.act p e).Warranty t.W.shop l (t.W.fleet p)),
        h.tape.TerminalAuth (t.W.fleet p) (Iris.broadcast t.S t.c) := by
  let := Mountain.travelKit
  let := Beacon.policyLaw
  let := Persona.careerLaw
  obtain ⟨g, imperial⟩ := exists_sovereign
  filter_upwards [mail, smeltery, eventually_r Closure.broadcasts] with t inbox coal signal
  intro p strong e l war
  exact Persona.terminalAuth_of_mail (inbox p strong e l war g imperial)
    t.hd (signal _ t.r.flowsInto_citrus t.S) (coal p strong e l war)

end OAI.NumberTheory.Langlands.LatticeModifications.Day
