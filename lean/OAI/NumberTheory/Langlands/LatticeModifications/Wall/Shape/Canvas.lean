module

public import OAI.NumberTheory.Langlands.HingeCollect
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stand

/-! Raw orchard formula; bundle degree and canopy laws. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG Space _root_.CategoryTheory MeasureTheory

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]

class Canvas (S : Shape R) : Prop extends WeightLaw S, WhirAPI S where
  pqp (l : ℕ) [NeZero l] : PerfectQP (S.atlas l)
  mass {l : ℕ} [NeZero l]
    {X : Space R.k} {f : X ⟶ S.atlas l} (hx : Cup.Thin (S.gd l) (S.overhead l) f)
    {ι : Type} [Fintype ι] {b : ι → Badge S (baseAlg R.k)}
    (h : Orchard.Cover b f) (z) :
    (S.rawDegree l).mass f z =
      ∑ i, (S.gather f f z ((b i).low l) : ℝ) / R.Haar.real (b i).stabilizer

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
