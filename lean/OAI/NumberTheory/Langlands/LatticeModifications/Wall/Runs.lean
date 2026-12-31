module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Bare
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LintelCurrent

/-!
# Matching the bare current to the strain used in local costing
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

/-- Generic formula without the point fibre. -/
class RunsAPI (R : Roster) [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [ChartChow R.k] [Good (pt R.k)] : Prop where
  runs {S : Shape R} {O : Layer S} [NeZero O.level] {M : Farm O}
    {W : M.Skiff (Payload.bare R.k)} (h : W.Valid) :
    O.Flows W.base W.current

alias Farm.Skiff.Valid.runs := RunsAPI.runs

lemma Farm.Skiff.Valid.flows
    {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [ChartChow R.k] [Good (pt R.k)] [RunsAPI R]
    {S : Shape R} {O : Layer S} [NeZero O.level] {T : Trait S} {M : Model O T}
    (h : M.skiff.Valid) :
    M.Flows M.skiff.current :=
  h.runs

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
