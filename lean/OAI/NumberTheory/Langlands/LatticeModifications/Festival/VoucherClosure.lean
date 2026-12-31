module

public import OAI.NumberTheory.Langlands.LatticeModifications.Festival.VoucherAPI.Voucher
import OAI.NumberTheory.Langlands.LatticeModifications.Festival.Billing
import OAI.NumberTheory.Langlands.Study.LineFacts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.CarryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.PaintClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.SnapshotClosure
import OAI.NumberTheory.Langlands.Jensen.GraphedClosure
import OAI.NumberTheory.Langlands.FBLMSConv
import OAI.NumberTheory.Langlands.BF.SingularClosure

/-!
# Closure for AJ jointness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Festival


open ArithmeticIntersections Reel Jensen

theorem voucherAPI : VoucherAPI := by
  have := GraphedAPI.proved
  have := paintAPI
  have := loomAPI
  have := CarryingAPI.proved
  constructor
  intro B T K R _ _ f p _ _ _ C _ _ _ _ _ _ _ _ s _ h a m ar hm sound joint hj
  exact f.voucher s (Study.lineFacts _) (FB.convolution C) h ar hm sound joint hj

end OAI.NumberTheory.Langlands.LatticeModifications.Festival
