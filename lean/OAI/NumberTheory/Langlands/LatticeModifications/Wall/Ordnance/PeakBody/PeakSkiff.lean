module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.EigerBody
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Skiff
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PeakPayload

/-!
# Peak skiff
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG
variable {R : Roster} {S : Shape R} {A : Ordnance S} {f : Fan S}
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

abbrev Ordnance.PeakBody.skiff (X : A.PeakBody f) : X.farm.Skiff f.payload :=
  ⟨X.port, X.P.dir⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

