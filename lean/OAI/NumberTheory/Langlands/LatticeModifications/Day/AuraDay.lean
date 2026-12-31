module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Aura.Glow
import OAI.NumberTheory.Langlands.LatticeModifications.Aura.Encore
import OAI.NumberTheory.Langlands.LatticeModifications.Day.AtriumDay
import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Ecology.Warranty
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MailboxDay
import OAI.NumberTheory.Langlands.LatticeModifications.Day.SunbeamClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Concert
import OAI.NumberTheory.Langlands.LatticeModifications.AlmanacClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.CoastClosure

/-!
# Eventual aura on the stationary appointment

See `Aura.Encore` for the proof from upstream ingredients.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open _root_.Filter

theorem aura [DayKit] :
    ∀ᶠ t : Day in Day.daytime, Aura.Glow t.W t.d := by
  let := PIT.openWater
  let := PIT.harborCore
  let := Cuisine.Tide.coast
  let := themeGrow
  filter_upwards [sunbeam, orchestra_beaming, ecology, mailbox] with t beam troupe eco mail
  obtain ⟨D,le,b,u⟩ := beam
  refine Aura.glow le u (fun p hp e l => (t.almanac p hp e l).1) ?_ (troupe D b)
  intro p hp e l
  let h := eco.warranty p hp e l
  refine ⟨h,?_⟩
  rw [h.fuel]
  exact (mail p hp e l h).warm

end OAI.NumberTheory.Langlands.LatticeModifications.Day
