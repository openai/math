module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bed
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.OrbitLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Weight

/-! Transfer raw dimension bound. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG Space Cup

variable {R : Roster}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  [ChartDimAPI R.k]

theorem bedAPI (S : Shape R) [S.WeightLaw] [S.OrbitLaw] : S.BedAPI where
  raw l _ := by
    have v := (S.weight l).valid
    refine ⟨v.charted,v.fresh,?_⟩
    intro s hc hs ne slim
    have d := slim.dim_red v.charted hc
    refine OrbitLaw.lower (v.charted.red hc.isLocallyClosed) (d.mono (by omega))
      ?_ (v.charted.red_closed hc) (by rwa [range_red]) d
    rw [← range_red s] at ne
    obtain ⟨_,x,-⟩ := ne
    exact ⟨x⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
