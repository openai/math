module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glee.Boa
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Galaxy.Assembly
import OAI.NumberTheory.Langlands.LatticeModifications.Day.AntherClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.CarouselClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Ambassador
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Congress
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MorayClosure
import OAI.ArithmeticGeometry.Langlands.ReampClosure

/-!
# Sparse finite descent: closure
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticGeometry.Langlands

open _root_.Filter

theorem Day.glee [DayKit] : ∀ᶠ t in Day.daytime, Glee t.W t.d t.r := by
  have := reamp.{0}
  filter_upwards [Day.carousel, Day.wind, Day.port, Day.diplomatic, Day.congress]
    with t carousel wind port _ _
  exact Galaxy.glee carousel wind port

end OAI.NumberTheory.Langlands.LatticeModifications
