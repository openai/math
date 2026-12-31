module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Coupon
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Calendar.Heat
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Ember

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

theorem couponKit : CouponKit := by
  constructor
  intros I M p h σ s O H inst S T J q z
  exact {
    valid := fun r => r.valid
    full := fun D => D.coupon_box z
    raise := fun D => D.raise z
    get := fun D => D.get_coupon z
    flame := fun x y ha g => g.flame z ha x y
    toll := fun D E R par m => Calendar.Market.toll ⟨z,D,E,R,par,m⟩
    earns := fun r => r.earns
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
