module
public import OAI.NumberTheory.ShaFiniteness.FS.Menu

/-!
# Tiling by slots
-/

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Square.Stamp

/-- Disjoint (up to boundary). -/
def Apart (s t : Stamp) : Prop := s.b ≤ t.a ∨ t.b ≤ s.a

/-- Slots partition [a,b] with common thickness t. -/
def Tiles (t a b : ℝ) : List Stamp → Prop
  | [] => a = b
  | s :: l => s.t = t ∧ s.a = a ∧ Tiles t s.b b l

end OAI.NumberTheory.RankCircuits.Square.Stamp
