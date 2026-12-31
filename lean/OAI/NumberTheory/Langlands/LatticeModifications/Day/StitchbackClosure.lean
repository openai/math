module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Stitchback
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Twist
import OAI.NumberTheory.Langlands.LatticeModifications.Day.PurchaseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Day.DelightDay
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.PrintedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.SprintClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.SqueezeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure

/-! # Stitchback deployment -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day
open Solo _root_.Filter
open scoped AG.Concrete Concrete

theorem stitchback [DayKit] [Reamp.{0}] :
    ∀ᶠ t in daytime, Stay.Stitchback t.W t.d := by
  filter_upwards [procurement, delight] with t p f
  have := f.coast
  have := Cuisine.Tide.squeezeKS
  have := sprintKit
  have := Lander.printedKit
  have := Dust.chartKit
  exact Stay.stitch p f

end OAI.NumberTheory.Langlands.LatticeModifications.Day
