module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Press
import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Mint
import OAI.NumberTheory.Langlands.LatticeModifications.Day.DelightDay
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.FerryClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure

/-! Lease press. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open _root_.Filter
open scoped AG.Concrete Concrete

theorem press [DayKit] [Reamp.{0}] :
    ∀ᶠ t in daytime, Lease.Press t.W t.d := by
  have := Dust.chartKit
  filter_upwards [delight, Solo.weather] with t g w
  have := w.1
  have := w.2
  have := g.coast
  have law : Cuisine.Terminus.Whistle := Cuisine.Terminus.whistleClosure
  exact Lease.mint law (Cuisine.Ridge.ferry law) g

end OAI.NumberTheory.Langlands.LatticeModifications.Day
