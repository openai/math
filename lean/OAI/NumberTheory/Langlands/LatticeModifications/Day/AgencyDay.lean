module
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Agency
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Permit
import OAI.NumberTheory.Langlands.LatticeModifications.Day.EmpireDay
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MailboxDay
import OAI.NumberTheory.Langlands.LatticeModifications.Day.AtriumDay
import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Ecology.Warranty
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.LatticeModifications.SprintClosure

/-! # Gig agency closure -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open ArithmeticShtukas.Gig _root_.Filter
open scoped AG.Concrete Concrete
variable [DayKit]

theorem agency :
    ∀ᶠ t in daytime, Agency t.W.toAtrium t.d := by
  filter_upwards [ecology, mailbox, empire] with t eco box king
  refine ⟨themeGrow, sprintKit, ?_⟩
  intro p hp e l a
  have h := eco.warranty p hp e l
  exact permit (R := Crest.rig h) (box p hp e l h).warm
    (fun g => (king p hp e l h g).toReign)

end OAI.NumberTheory.Langlands.LatticeModifications.Day
