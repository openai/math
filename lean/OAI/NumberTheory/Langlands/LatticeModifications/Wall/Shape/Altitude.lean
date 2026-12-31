module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.OrbitLaw

/-! # High level requirements for tiled cutting -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG Space _root_.CategoryTheory

variable {R : Roster} (S : Shape R)

structure Altitude (l : ℕ) : Prop where
  pos : 0 < l
  clear : ∃ a, S.Clear l a
  thin : ∀ b : Badge S (baseAlg R.k),
    ∃ (X : Space R.k) (f : X ⟶ S.atlas l), Charted X ∧ DimLE X (S.overhead l) ∧
    ClosedImm f ∧ (S.gd l).Stable (Set.range (ptMap f)) ∧
    (∃ x, f.app x = b.low l)

theorem altitude [S.OrbitLaw] : ∃ l, ∀ m ≥ l, S.Altitude m := by
  obtain ⟨a,l,h⟩ := OrbitLaw.clear (S := S)
  obtain ⟨l',h'⟩ := OrbitLaw.eventual_all (S := S)
  refine ⟨max l l' + 1, fun m hm => ⟨by omega, ⟨a, h _ ?_⟩, h' _ (by omega)⟩⟩
  exact_mod_cast (show l ≤ m by omega)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
