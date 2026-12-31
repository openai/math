module

public import OAI.NumberTheory.Langlands.LatticeModifications.NimbusLift
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.HingeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallArm
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Body

/-!
# Testing upstairs

Readiness for applying the section criterion upstairs on the same ledger rows.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
open AG Space

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChartChow R.k] [Good (pt R.k)] {S : Shape R}

structure CloudReady (A : Ordnance S) (L : A.bunker.Ledger) : Prop where
  windy : ∃ w : A.D.Cloud, w.plaques.Windy
  armed (w : A.D.Cloud) : (A.upstairs w).Armed
  forge (w : A.D.Cloud) : (A.upstairs w).Forge
  crops (w : A.D.Cloud) :
    ∃ ν, w.setting.Average ν ∧
      ∀ X : A.Rig, ((A.upstairs w).belt ν).crop (X.upstairs w) = L.crop X
  body (w : A.D.Cloud) : (A.upstairs w).Body

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
