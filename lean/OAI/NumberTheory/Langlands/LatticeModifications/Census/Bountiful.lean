module

public import OAI.NumberTheory.Langlands.LatticeModifications.Winter
public import OAI.NumberTheory.Langlands.LatticeModifications.Emblem
public import OAI.NumberTheory.Langlands.LatticeModifications.Perennial
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw

/-!
# A census supplies uniform winter law
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open FieldSetup.Scope

def Census.Bountiful [GenericKit.{0}] [VelocityKit.{0}] (c : Census) : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (S : FieldSetup F), 0 < S.clock.totalDim →
  ∃ ω : FrostCode S.clock.totalDim, ∀ {p} {l : S.Scope p} {K} {R : RateAtlas K}
    (H : Fleet R p), S.Strong p → H.Rigorous → H.SweepLaw.{0} →
    H.Winter Quake.InSeason (c.emblem l) ω

end OAI.NumberTheory.Langlands.LatticeModifications
