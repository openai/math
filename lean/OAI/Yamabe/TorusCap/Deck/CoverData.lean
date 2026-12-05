module
public import OAI.Yamabe.Monopole.SpinGauge
public import OAI.Yamabe.Manifolds.Bundle.LocalFrames

namespace OAI

/-!
# Criterion data for the deck-sign calculation
-/

set_option autoImplicit false
@[expose] public section

namespace Yamabe.TorusCap.Deck

open Monopole Manifolds

variable {X : Type}

/-- Canonical form of the combined bundle and the deck gauge. -/
structure Witness (P : Bundle X SO4) (B : Bundle X SpinGaugeGroup) (h : X → SpinGaugeGroup) :
    Prop where
  push : B = P.push SpinGaugeGroup.split
  conj : ∀ x, ∃ r, h x = SpinGaugeGroup.split r *
    SpinGaugeGroup.gauge (GaugeGroup.proj (CoveringGaugeGroup.mk ![-1, Sp1.i, Sp1.i] 1)) * (SpinGaugeGroup.split r)⁻¹

end Yamabe.TorusCap.Deck

end

end OAI
