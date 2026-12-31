module

public import OAI.NumberTheory.Langlands.LatticeModifications.Subunion.Dot
public import OAI.NumberTheory.Langlands.LatticeModifications.Regalia.Regalia
public import OAI.NumberTheory.Langlands.LatticeModifications.Direction

/-!
# Uniform rate tag
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Subunion


def tag {α : Type} (a : Regalia α) (k : ℕ) : RateTag :=
  ⟨k,2 * dot a.poly,1⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Subunion
