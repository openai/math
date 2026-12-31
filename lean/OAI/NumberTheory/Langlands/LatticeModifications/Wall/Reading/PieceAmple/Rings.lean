module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Amplitude
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Audible
public import OAI.NumberTheory.Langlands.AG.ChartedDefs
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PieceEcho

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}
    {Y : Special O} {A B C : R.Alg}


lemma Reading.PieceAmple.rings {r : Reading D O} {s : Y.gd.Pixel} {L : EPicR s.gd}
    (amp : r.PieceAmple s L) (chart : Charted Y.space)
    {c : ℝ} (pos : 0 < c) :
    Sampling.Rings r (c • L) := by
  intro _ _ b m event moves
  have := chart.fpqcSheaf
  rw [Sampling.price_eq _ _ m,map_smul]
  exact mul_pos pos (amp.echo_pos moves event m)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
