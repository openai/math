module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Reward
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Crop

/-! # Dense flat reward -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

open CategoryTheory DG Lab
open Venue (mix)

variable {σ I : Type} {L : Lab σ} {d : Direction L}

/-- Flat reward after cutting down the source to a dense seed quiver. -/
def Rebate (A : Scene L) (m : Seal.Mode) (U : UFrame I) (B : I → Scene L)
    (n : Seal.Mode) (P : ∀ i, (B i).Passbook d)
    (F : (A.sec m).C ⟶ (mix U (fun i => (B i).sec n)).C) : Prop :=
  ∃ (G : Graph) (f : G.Map A.seed), A.Dense m f ∧
    (A.pre f).Reward m U B n P (A.crop m f ≫ F)

end OAI.NumberTheory.Langlands.LatticeModifications.Scene
