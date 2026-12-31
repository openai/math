module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Tempo

/-!
# Standard timing witness interface
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply


class StandardLaw : Prop where
  main_valid : mainTempo.Valid

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
