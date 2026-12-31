module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fare
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.FifeTune.CarouselProof
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.FifeClosure

/-!
# Day carousel at viable seats
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.Filter
open scoped AG.Concrete Concrete

theorem Day.carousel [DayKit] [Reamp.{0}] :
    ∀ᶠ t in Day.daytime, Carousel t.W t.d := by
  have kit : Dust.ChartKit := Dust.chartKit
  have := PIT.openWater
  have := themeGrow
  have tune : ∀ᶠ t in Day.daytime, FifeTune t.W t.d := Day.tune
  filter_upwards [Solo.weather, tune] with t h u
  have := h.1
  unfold Carousel
  intro P f j a M cat c
  exact u.carousel (P := P) (f := f) (j := j) (a := a) cat (c := c)

end OAI.NumberTheory.Langlands.LatticeModifications
