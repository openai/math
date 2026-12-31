module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BG

/-!
# Edge from background to satellite
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open CategoryTheory AG Shape

namespace BG

open AlgebraicGeometry.Langlands

variable {R : Roster} {S : Shape R} {O : Layer S} {X : Special O}
  {D : CFF.FunctionField R.k} {T : Finset D.Places} (b : BG X D T)

def arrow (w : D.Places) : X.gd.arr D.Gen :=
  ⟨b.gen.pt, Actor.lower le_top (b.seam w),
    by rw [X.input_zero]; exact (b.fits w).lower _⟩

lemma edge (w : D.Places) :
    X.gd.Edge (b.arrow w) b.gen.pt (X.space.map (D.locGen w) (b.sat w).pt) :=
  ⟨rfl, congrArg RootPt.pt (b.compat w)⟩

lemma arrow_off (w : D.Places) (hw : w ∉ T) :
    b.arrow w = X.gd.id.app b.gen.pt := by
  refine Reframe.Arrow.ext rfl ?_
  change Actor.lower (show (O.level : ℕ∞) ≤ ⊤ from le_top) (b.seam w) = 1
  rw [b.seam_off w hw, map_one]

end BG
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
