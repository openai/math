module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Gild
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Squeeze

/-!
# Sparks at broad widths

Yearwise contract on cut prices at both sides of a diagonal tape:
sending and filling, up to defect costs tending to zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller

open PIT FullTest Supply Filter

variable {I : Type} {M : Machine I} {p : Lamps M}

structure Spark (s : Station I) (x : Qty) (y : Col → ℝ) (m : I → Marker)
    (a : Batch M.N) : Prop extends Twinkle s y m a where
  white : s.F.White x
  le : ∀ᶠ i in s.U.f, ∀ j, x ≤ (word ((a i).term j)).width
  upper (c) : y c ≤ ↑(x c + s.pad)
  gate : ∀ᶠ i in s.U.f, s.Gate (m i)
  spare : RoleSpare s.U a.use

def Contracts (s : Station I) (x : Qty) (y : Col → ℝ) (P : Plate p) : Prop :=
  ∀ {m} {a b} (f : Tape M a b), Spark s x y m a → Spark s x y m b →
    (∀ᶠ i in s.U.f, GildUp M i (f.val i)) → f.Sends s P P ∧ f.Fills s P P

class LeaseClass : Prop where
  contracts {I : Type} {M : Machine I} {s : Station I} {p : Lamps M} {x y} {P : Plate p} :
    Aboard s p → Squeeze s x x P P → Contracts s x y P

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller
