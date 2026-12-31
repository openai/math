module

public import OAI.NumberTheory.Langlands.LatticeModifications.Winter
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlist
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SailWide
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.EstateAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Maker

/-!
# Winter availability contract

Uniform economic and steam outputs available after the fiscal
inputs have been enrolled at all fleets for the desired geometry.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

class WinterKit : Prop where
  issue [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
      (T : Crystal.Tuning) {F : Type} [Field F] [NumberField F]
      (S : FieldSetup F) (hd : 0 < S.clock.totalDim) :
    ∃ ω : FrostCode S.clock.totalDim,
      ∀ {p} {l : S.Scope p} {K} {R : RateAtlas K}
        [Wall.Bunker.EstateAPI l.ground]
        (H : Fleet R p) (fit : l.Quake → Prop) (P : Legend.Patch l),
        H.Rigorous → Fleet.BoxLaw.{0} H T → H.ShelfLaw l fit →
        H.Rider fit P → H.SailWide l fit → H.Winter fit P ω

end OAI.NumberTheory.Langlands.LatticeModifications
