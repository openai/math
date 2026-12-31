module

public import OAI.AlgebraicGeometry.Langlands.CFF.Song.SongR
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BG.BGArrow

/-! # Each background determines a song -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.BG

open AlgebraicGeometry.Langlands

open AG Space

variable {R : Roster} {S : Shape R} {O : Layer S} {X : Special O}
  {D : CFF.FunctionField R.k} {T : Finset D.Places} (b : BG X D T)

def song : CFF.Song D X.gd where
  gen := b.gen.pt
  loc w := (b.sat w).pt
  arrow := b.arrow
  edge := b.edge
  spread := ⟨_, T.finite_toSet, b.main.pt, rfl, fun w h =>
    ⟨congrArg RootPt.pt (b.off w h), b.arrow_off w h⟩⟩

def degree : EPicR X.gd →ₗ[ℝ] ℝ :=
  b.song.degreeR

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.BG
