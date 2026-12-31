module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.WVertex.Paid
import OAI.NumberTheory.Langlands.LatticeModifications.Day.InspectorClosure
import OAI.NumberTheory.Langlands.LatticeModifications.EyeYear.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.PrintedClosure

/-!
# Unary activation

Together with KReady this lets us apply WVertex.deploy.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open ArithmeticIntersections Arith Supply Solo _root_.Filter
open scoped AG.Concrete Concrete

set_option autoImplicit false

theorem paidPulses [DayKit] [Reamp.{0}] :
    ∀ᶠ z in daytime,
      ∀ {I : Type} {U : UFrame I} {H : Plaza.Station z.W U} {b q},
        H.Site z.d z.r → H.Clear z.d z.r b q → WVertex.Paid H b q := by
  filter_upwards [sage, weather] with z s w
  intro I U H b q h cl
  let := w.1
  let := w.2
  let := Lander.printedKit
  let := EyeYear.atlas
  exact WVertex.paid H b q s.port (s.vernal _ _) h cl

end OAI.NumberTheory.Langlands.LatticeModifications.Day
