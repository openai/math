module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Resolution
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Warranty
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Broadcast
public import OAI.NumberTheory.Langlands.LatticeModifications.Kitchen

import OAI.NumberTheory.Langlands.LatticeModifications.Day.MailDay
import OAI.NumberTheory.Langlands.LatticeModifications.EagleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Persona.CareerClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Podium.Shutter
import OAI.NumberTheory.Langlands.LatticeModifications.Day.DayCaloric
import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Opening.Sunlit

/-! # Kitchen activation at daytime -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day
open _root_.Filter
open scoped AG.Concrete Concrete

public theorem riancy [DayKit] :
    ∀ᶠ t in Day.daytime, ∀ p, t.S.Strong p →
      ∀ e (l : t.S.Scope p)
        (h : (t.W.act p e).Warranty t.W.shop l (t.W.fleet p)),
        h.tape.Riancy (t.W.fleet p) (Iris.broadcast t.S t.c) := by
  obtain ⟨g,i⟩ := exists_sovereign
  let := Persona.careerLaw
  filter_upwards [mail, caloric] with t m cal p sp e l h
  intro I U b y a f ci play
  have pf := play.performer (B := ⟨t.c,g⟩) (by rw [f]; exact m p sp e l h g i) ci
  exact pf.toOpening.kitchen
    (Place.Podium.civil _ _ h.rent)
    (cal p sp e h.polished l) pf.active

end OAI.NumberTheory.Langlands.LatticeModifications.Day
