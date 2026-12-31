module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Commission
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Fairs
import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.BoxOffice
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MorayClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.CoastClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.FerryClosure
import OAI.NumberTheory.Langlands.RankQuotClosure

/-! # Commission deployment -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day
open Solo _root_.Filter
open scoped AG.Concrete Concrete

theorem crop_commission [DayKit] [Reamp.{0}] :
    ∀ᶠ t in daytime, Stay.Commission t.W t.r t.d := by
  let := Cuisine.Tide.coast
  filter_upwards [weather, port, Primetime.brokers] with t w p broker
  let := w.1
  let := w.2
  have law : Cuisine.Terminus.Whistle := Cuisine.Terminus.whistleClosure
  apply (Stay.fairStaff p).commission law (Cuisine.Ridge.ferry law)
  intro x I U d m r
  exact broker x.P x.g x.t x.θ x.p x.v x.o x.scene x.harm x.jets x.paid

end OAI.NumberTheory.Langlands.LatticeModifications.Day
