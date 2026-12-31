module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Furnace
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Bloom
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.BloomWarm
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.SpliceHeat
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.SectorFuel

/-!
# Assembly through stopping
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

theorem Furnace.bloom [StopAPI] {H : S.Horizons} (f : Furnace H) : Bloom S :=
  warm_bloom (b := heater H) {
    lower h := h.lower f.pin
    upper h := h.upper f.pin f.cmp
    splice h := ⟨h.trunk f.mix f.pin,h.heated f.mix f.pin⟩
    span h _ a hy := h.span f.pin hy a
    sectors h := SectorFuel.sectors f.pin h
  }

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
