module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.System
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.Base.Prime

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Slot
open ArithmeticIntersections

class SystemAPI : Prop where
  exists_system (B : Base) [B.Valid] (t : Terrain) (L : ℝ) (h : 2 * t.L ≤ L)
      (seed : ∃ A : ETape B.P L, A.Valid) :
    ∃ s : System t B.P B.P L, s.Laws

end OAI.NumberTheory.Langlands.GaloisReciprocity.Slot
