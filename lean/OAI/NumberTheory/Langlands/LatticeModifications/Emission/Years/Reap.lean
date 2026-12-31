module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.SendOff
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.RowSet
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Harvest
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare

/-!
# Bare scene harvest
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years

open Supply

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I L : Type} {S : Theme I} {U : UFrame I} {W : UFrame L}
    {H : L → Type} {Z : ∀ i, UFrame (H i)}

def Reaped (x : Years K S) (c : Seal.Mode) (π : (W.bind Z).Reindex U)
    (F : Face) (m : S.Records) :=
  (x.scene U F m).Harvest c W (x.scenes π F m) c
    ((bareDepot K c).scan x π F m) (x.sheaves π F m)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years
