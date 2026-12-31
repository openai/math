module
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Syntax

/-! Full actor transitivity through the shade of a badge. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

open AG Space Shape Scene MulOpposite

variable {R : Roster} {S : Shape R} {D : Setting R}

open Filter

def Abundant (S : Shape R) (m : ℕ) : Prop :=
  ∀ (b : Badge S R.home) (y : S.atlas ⊤ R.home),
    spot ((S.forget le_top).app y) ∈ b.shade m →
    ∃ (c : S.Actor ⊤ R.home) (hc : c.Fits 0), hc.act b.data = y

class ShadeLaw (S : Shape R) : Prop where
  often : ∀ᶠ m in atTop, Abundant S m

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle
