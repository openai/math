module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Harbor

/-!
# Bounds on tunes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Shape

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F} {Q : Osc F}

namespace Shape.Matrices

variable {B : Type} [NormedCommRing B]

structure Pole (m : S.Matrices B) (r : ℝ) : Prop where
  before (i j) : ((m i).before j).Pole r
  last (i) : (m i).last.Pole r

structure Agrees (m n : S.Matrices B) (δ : ℝ) : Prop where
  before (i j) : ((m i).before j).Agrees ((n i).before j) δ
  last (i) : (m i).last.Agrees (n i).last δ

end Shape.Matrices

namespace Scene.MerTune

/-- Size bound including all data, not just tails. -/
structure Size (u : C.MerTune Q) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  data : u.data.Pole r
  close (i) : (u.close i).Pole r
  tail (i) : (u.tail i).Pole r

end Scene.MerTune
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
