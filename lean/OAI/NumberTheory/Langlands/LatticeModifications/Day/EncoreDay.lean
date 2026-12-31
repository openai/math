module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Crest.Rig
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Airplay
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Rig.Rig
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Footlight
import OAI.NumberTheory.Langlands.LatticeModifications.Day.AtriumDay
import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Ecology.Warranty
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MailboxDay
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MailDay
import OAI.NumberTheory.Langlands.LatticeModifications.EagleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Concert
import OAI.NumberTheory.Langlands.LatticeModifications.Day.EmpireDay
import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.CoastClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.BonanzaClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.StoryClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.FlowClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.AnnualClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Persona.CareerClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open ArithmeticShtukas.Choreo _root_.Filter
open scoped AG.Concrete Concrete

variable [DayKit]

theorem stagePass :
    ∀ᶠ t : Day in daytime, ∀ p, t.S.Strong p →
      ∀ e (l : t.S.Scope p)
        (h : (t.W.act p e).Warranty t.W.shop l (t.W.fleet p)),
      ∀ sx : h.tape.Slot (t.W.fleet p),
        StagePass t.d (Crest.rig h).hut sx := by
  let := themeGrow
  let := Cuisine.Tide.coast
  let := Cuisine.Tide.solver
  let := Cuisine.bonanza
  let := Cuisine.Quest.storyKit
  let := Cuisine.Quest.kitFlow
  let := Cuisine.Quest.annualAnchor
  let := Persona.careerLaw
  obtain ⟨g,k⟩ := exists_sovereign
  filter_upwards [mail, empire, orchestra] with t post court band p hp e l h sx
  exact footlight sx (Stereo.movie _) (post p hp e l h g k)
    (fun {_} d => (court p hp e l h d).toReign)
    (fun {_} d => (band p hp e l h d).2)

theorem stage_booking :
    ∀ᶠ t : Day in daytime, ∀ p, t.S.Strong p →
      ∀ e (l : t.S.Scope p),
      ∃ (h : (t.W.act p e).Warranty t.W.shop l (t.W.fleet p))
        (sx : h.tape.Slot (t.W.fleet p)),
        StagePass t.d (Crest.rig h).hut sx := by
  filter_upwards [ecology, mailbox, stagePass] with t eco box act p hp e l
  have h := eco.warranty p hp e l
  exact ⟨h,(box p hp e l h).toSlot,act p hp e l h _⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Day
