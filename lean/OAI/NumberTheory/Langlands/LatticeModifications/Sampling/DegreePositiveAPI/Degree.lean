module

public import OAI.NumberTheory.Langlands.AG.GD.Tile
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Access
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Altitude
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BG.BGSong
public import OAI.AlgebraicGeometry.Langlands.CFF.Song.SongPixel

/-!
# Positivity test on moving BGs
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands
open AG Space Wall _root_.CategoryTheory

class DegreePositiveAPI (R : Roster) : Prop where
  pos {S : Shape R} {O : Layer S} [NeZero O.level] {Y : Special O}
    (v : O.Valid) (hy : Charted Y.space) (high : S.Altitude O.level)
    {K : CFF.FunctionField R.k} {T : Finset K.Places} (b : BG Y K T) (hm : Moving b)
    (s : Y.gd.Pixel) (hb : point b.gen.pt ⊥ ∈ s.set) (ht : s.gd.Tiled)
    {a : EPicR s.gd} (ha : a ∈ s.gd.positive) : 0 < (b.song.pixel s hb).degreeR a

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
