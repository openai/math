module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Calorimeter
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Bloom
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.BoxOpen
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.CouponPay
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Born
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Pad

/-!
# Assembly through stopping given horizontal energy theory
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]

variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]

theorem warm_bloom [StopAPI] {b : Calorimeter S} (hb : b.Valid) : Bloom S where
  born _ ha load := by
    have op := store_open ha hb
    have stock := coupons_stock Booth.laws hb ha op load
    exact born Booth.laws ha hb (StopAPI.result op (StopAPI.start op stock) _ M.a_pos)
  pad := by intro _ _ _ _ _ _ h _ V; exact pad_cloud h V

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
