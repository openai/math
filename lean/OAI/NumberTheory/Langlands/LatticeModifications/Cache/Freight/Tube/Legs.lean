module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Crown
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.LowSale

/-! Tick formulas for pulse naturality. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory Cuisine Germs

variable {I : Type} {M : Machine I} {I' : Type} {N : Machine I'}
variable {T : Type} {l : Filter T} {H : Heart} {Z : Type}
variable [Serre.Available.{0}]

namespace Tube

variable (a : Tube l H M) (d : Bool)
variable {p q : Batch M.N} {v w : Grain M.N}

theorem track_across (f : Tape M p q) (v : Grain M.N) :
    Track (a.across d f v) fun t =>
      a.via.map (mealMap a.U a.lamps (static d f (a.fare v t))) := rfl

theorem track_along (p : Batch M.N) (f : Shoot M v w) :
    Track (a.along d p f) fun t =>
      a.via.map (mealMap a.U a.lamps (dyn d p (a.tap f t))) := rfl

theorem track_leg (f : Shoot M w (load p v)) (pad : a.Pad d p v) :
    Track (a.legArrow d f) fun t =>
      a.via.map (mealMap a.U a.lamps (leg d p a.stamp v (a.tick t) f)) := by
  rw [legArrow, feed, ← send_tap, ← a.send_seq _ _ pad.fare]
  rfl

