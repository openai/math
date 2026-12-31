module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Coupon
import OAI.NumberTheory.Langlands.GaloisReciprocity.Ribbon.Redeem
import OAI.NumberTheory.Langlands.BlochKato.Phi.KitClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess
import OAI.NumberTheory.Langlands.ContactSumClosure
import OAI.NumberTheory.Langlands.PNT.Disc

/-!
# Coupon closure
Via compensation formula.
Closure depends on upstream theorems.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open BlochKato

theorem coupon : Coupon := by
  have := Phi.kit
  have := localContactSum
  have := PNT.pDiffLaws
  exact Ribbon.redeem (fun _ => inferInstance)

end OAI.NumberTheory.Langlands.GaloisReciprocity
