module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Almanac.Sound
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Seal

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT
open AG AG.Space

variable {R : Roster}
  [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [ReelBase R] [ReelLegend R]
  [MarkProper R.p R.k R.n R.E] [Good (pt R.k)]
  [R.Valid] [ChowPointAPI R.k] [ProperCancel (Space R.k)]

lemma issue (c : (charged R).Sound) :
    letI := (charged R).program
    WTIssueAPI R := by
  let := (charged R).program
  constructor
  intro S A a σ _ d hd i j e b x q h le z r
  exact (c a).honors d hd i j e x ⟨⟨q,h,le⟩,z,r,rfl⟩

end WT
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
