module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Emblem
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Resolution
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Warranty
public import OAI.NumberTheory.Langlands.LatticeModifications.Airline
import OAI.NumberTheory.Langlands.LatticeModifications.KitClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MailboxDay
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Gains
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Perennial
import OAI.NumberTheory.Langlands.LatticeModifications.Author.ClosePrint
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Beat
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Warranty.ClearSkies

/-!
# Arithmetic airline activation

Supplementary arithmetic interoperability statement. Its use for a
specific geometric measurement requires a supply of the geometry,
in particular an appropriate `Active` stage at the
`Census.emblem`. Here we include the basic crown-issue property.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.Filter
open scoped AG.Concrete Concrete

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

/-- All arithmetic pose activation at once for a basic census,
every prime donor (with Scope), every evaluation there. -/
structure Palace.FlightPlan [DayKit] (W : Palace S) [W.Excellent] (c : Census) : Prop where
  basic : c.Basic
  donor (p) : Nonempty (W.B.prime p).Eval
  permits (p) : S.Strong p → ∀ e (l : S.Scope p),
    ∃ h : (W.act p e).Warranty W.shop l (W.fleet p),
      h.tape.Airline (W.fleet p) (c.emblem l)

theorem Day.flights [DayKit] :
    ∀ᶠ t in Day.daytime, t.W.FlightPlan t.c := by
  have := Author.printLaw
  have := DayLaw.proved
  have := Lab.BookLaw.proved
  have := sealLaw
  have := Supply.standardLaw
  filter_upwards [Day.hatchEco, Day.mailbox, Day.census_basic] with t eco box basic
  refine ⟨basic, fun _ => inferInstance, ?_⟩
  intro p hp e l
  have h := eco.warranty p hp e l
  exact ⟨h, (box p hp e l h).airline h.clearSkies⟩

theorem actual_flights (S : FieldSetup F) (hd : 0 < S.clock.totalDim) :
    ∃ (_kit : DayKit) (W : Palace S) (_ex : W.Excellent) (c : Census),
      W.FlightPlan c := by
  obtain ⟨k⟩ := dayKit_exists
  obtain ⟨W, hex, r, d, h⟩ := Day.arrive_any Day.flights S hd
  exact ⟨k, W, hex, _, h⟩

end OAI.NumberTheory.Langlands.LatticeModifications
