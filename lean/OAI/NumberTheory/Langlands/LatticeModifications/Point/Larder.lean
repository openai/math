module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Pantry
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Reel

/-! Stocks at polynomial scale. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open Wall

def Buffet.year (b : Buffet) (β : ℕ) (x : ℝ) := b.scale (x^β)

def cuspy (x : ℝ) := Rates.pot x 0.03

variable {R : Roster} {S : Shape R} {A : Ordnance S}

/-- Typical labels for the calibration. -/
structure Pantry.Pools (p : Pantry A) (U : p.r.Labels) (x r : ℝ) : Prop where
  good : p.r.WellRead U
  paid (i) : p.album.μ (U i)ᶜ ≤ cuspy x ^ (-r)

end OAI.NumberTheory.Langlands.LatticeModifications.Point
