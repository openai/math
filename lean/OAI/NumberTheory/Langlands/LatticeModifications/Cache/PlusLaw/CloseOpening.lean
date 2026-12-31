module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.PlusLaw.Opening
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Perch.Listed.Gate
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.PaneLaw.Close
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.CloseRental

/-!
Plus activation through pane and rental.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache

open ArithmeticShtukas

theorem PlusLaw.proved : PlusLaw := by
  have := PaneLaw.proved
  have := Bear.haveRentalLaw
  exact {
    opens k lm Ω := k.opened lm Ω (Bear.RentalLaw.rented k lm Ω)
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
