module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.ShelfAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.ShelfSpindle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReadKit.ReadKitClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.SlotLossAPI.SlotLossClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Pricing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.ArchPrice

/-!
# Closure for ShelfAPI
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections

theorem ShelfAPI.proved : ShelfAPI := by
  have := Arith.HaveCanSpec.proved
  have := Arith.haveGroupingKit
  have := Price.pricingTheory
  have := Price.archPriceTheory
  have := Price.SlotLossAPI.proved
  have := Arith.ReadKit.proved
  exact shelfAPI

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
