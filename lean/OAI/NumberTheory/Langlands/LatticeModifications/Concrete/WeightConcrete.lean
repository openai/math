module

public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.ReelConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Almanac.Program
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Seal

/-!
# Choice of WT program given geometry data instances

Parametric in ReelLegend etc.; at concrete data this gives the WT
program used for all subsequent closures.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open Wall AG AG.Space

variable (R : Roster)
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [Orientation R.k] [MarkerOrientation R.p R.k R.n R.E]
    [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]

@[instance_reducible] def dormant : WTProgram R where
  run _ _ _ _ _ _ := 0

open Classical in
@[instance_reducible] def chosenProgram : WTProgram R :=
  if h : MarkProper R.p R.k R.n R.E ∧ Good (pt R.k) ∧ ReelBase R then
    haveI := h.1
    haveI := h.2.1
    haveI := h.2.2
    (WT.charged R).program
  else dormant R

attribute [scoped instance] chosenProgram

lemma chosenProgram_eq [MarkProper R.p R.k R.n R.E] [Good (pt R.k)] [ReelBase R] :
    chosenProgram R = (WT.charged R).program :=
  dite_eq_left ⟨inferInstance,inferInstance,inferInstance⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
