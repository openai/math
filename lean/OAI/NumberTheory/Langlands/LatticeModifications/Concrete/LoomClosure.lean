module

public import OAI.NumberTheory.Langlands.LatticeModifications.BP.CouponLaw.Loom
import OAI.NumberTheory.Langlands.LatticeModifications.BP.CouponProof
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose

/-!
# Closure: pulling back credits
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

theorem couponLaw : BP.CouponLaw := by
  have := Lab.BookLaw.proved
  have := Price.InitialAPI.proved
  have := sealLaw
  exact BP.coupon_from_payment

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
