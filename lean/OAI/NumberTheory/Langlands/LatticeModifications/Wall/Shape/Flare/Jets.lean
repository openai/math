module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Flare
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brocade.Burst
public import OAI.NumberTheory.Langlands.LatticeModifications.EagleLift
public import OAI.NumberTheory.Langlands.LatticeModifications.Pennant
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.VaultAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.HingeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Discharge

/-!
# Charging on a fort
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Flare

variable {R : Roster} {S : Shape R}
open AG AG.Space
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChartChow R.k] [Good (pt R.k)]

def Jets (f : S.Flare) : Prop :=
  ∀ A : Ordnance S, A.Usable → A.Epoch → A.Forge →
  ∀ {ν}, A.D.Balanced ν → (∀ i, 0 < S.panelDim i) →
  ∀ {g} (F : A.Fort g), F.Vetted → (∀ i, (F.X i).Pennant) → (∀ i, (F.X i).Lift) →
  ∀ c n i, f.Burst A c n ν g (F.X i) ((F.vault ν).crop i) (f.discharge g)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Flare
