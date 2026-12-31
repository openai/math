module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Launch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.CompactProof

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall.WT
open AG Space Filter Ordnance

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [ReelBase R] [ReelLegend R] [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
    [ChowPointAPI R.k] [ProperCancel (Space R.k)]
    [PlateauAPI R] [ArmAPI R] [BodyAPI R]

lemma launch (h : (charged R).Sound) : Launch R where
  roomy S := by
    rw [← Shape.eventually_ordHigh]
    filter_upwards [BodyAPI.body S, ArmAPI.armed S] with _ b a
    exact ⟨b,a⟩
  compact r p _ _ _ hd _ _ _ := WT.compact (h (r.ready p)) hd (scaffold r.body r.armed hd)
  sound := h
  plateau := inferInstance

end Wall.WT
end OAI.NumberTheory.Langlands.LatticeModifications
