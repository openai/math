module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Trade
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Team

/-!
# Multi-sale version for dome samplers
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dome
open Sampling Scene Duo AG

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  {D : Setting R} {f : Fan S}
  (P : Dome D f)

def TradesFull (waves : (S.Panel → ℝ) → P.Pic) (e : Season f F)
    (C : Farm.Crop P.M) (wt : PlaqueRoot D.plaques → ℝ) : Prop :=
  ∀ G ∈ P.M.special.gd.positive, ∀ Φ, ∀ δ > 0, ∀ ε > 0,
    (P.booth waves e G Φ δ).OpenForSale (VG F.K) wt C.dim (P.index C G Φ + ε)

variable {P}

lemma TradesFull.trades {waves} {e : Season f F} {C wt}
    (h : P.TradesFull waves e C wt) :
    P.Trades waves e C wt :=
  fun G hG Φ _ hd _ he => (h G hG Φ _ hd _ he).sellable

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dome
