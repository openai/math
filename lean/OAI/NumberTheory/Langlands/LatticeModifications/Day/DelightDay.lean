module
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Delight
import OAI.NumberTheory.Langlands.LatticeModifications.Day.GalaDay
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Greeting
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather

/-! # Gig station closure -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open ArithmeticShtukas.Gig _root_.Filter
open scoped AG.Concrete Concrete
variable [DayKit] [Reamp.{0}]

theorem delight :
    ∀ᶠ t in daytime, Delight t.W t.d := by
  filter_upwards [gala, Solo.weather, Solo.sun] with t g w p
  have := w.1
  exact ⟨g, greeting _⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Day
