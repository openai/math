module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Access
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BG.BGSong
public import OAI.AlgebraicGeometry.Langlands.CFF.Song.SongPixel

/-! # Degree on backgrounds with a label -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands
open AG Space Wall

variable {R : Roster} {S : Shape R} {O : Layer S} {X : Special O} {s : X.gd.Pixel}
         {D : Setting R}

/-- Degree of a line class on a selection, tested on backgrounds
there. Arbitrarily set to zero on other backgrounds. -/
def price (L : EPicR s.gd) {K : CFF.FunctionField R.k} {T : Finset K.Places} :
    BG X K T → ℝ := by
  classical
  exact fun b => if h : point b.gen.pt ⊥ ∈ s.set then
    (b.song.pixel s h).degreeR L else 0

theorem price_eq {K : CFF.FunctionField R.k} {T : Finset K.Places}
    (L : EPicR s.gd) (b : BG X K T) (h : point b.gen.pt ⊥ ∈ s.set) :
    price L b = (b.song.pixel s h).degreeR L := by
  simp only [price,dite_eq_left h]

/-- Curve positivity tested on moving, labeled backgrounds in the selection. -/
def Rings (r : Reading D O) (L : EPicR s.gd) : Prop :=
  ∀ {K : CFF.FunctionField R.k} {T : Finset K.Places}
    (b : BG X K T), point b.gen.pt ⊥ ∈ s.set → (b.event r).Nonempty → Moving b →
      0 < price L b

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
