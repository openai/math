module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Shelf
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Holds
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.Base.Regular
public import OAI.NumberTheory.Langlands.Base.Prime

/-!
# Shelves of a spindle (statement)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections Price Mixed

class ShelfAPI : Prop where
  spindle_shelf {B : Base} [B.Regular] [B.R.Full] [B.R.Ambient] [B.R.Excess]
    {s : Spindle B.R} (hs : s.Valid B.pal Set.univ 1)
    (p : Nat.Primes) {w : ℝ} (hw : 0 < w) :
    Shelf p (B.prime p).canSpec (s.X w) w (s.slot w)

export ShelfAPI (spindle_shelf)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
