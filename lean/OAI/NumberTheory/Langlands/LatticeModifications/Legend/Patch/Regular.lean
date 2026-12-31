module

public import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.Furnace
public import OAI.NumberTheory.Langlands.LatticeModifications.Legend.Patch
public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainVolume

/-! Patch and palette estimates needed for ignition -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Vacuum Boiler

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

def Legend.Patch.Regular (P : Patch l) (f : Face) (D : Set (Terrain l y)) (M : Manometer) :
    Prop :=
  ∀ t ∈ D, Terrain.Legal f t →
    ∀ (B : Shelf), B.inventory.face ⊆ f →
      ∀ Z, Z ⊆ B.inventory.slots → Z.Nonempty →
        ∃ (σ : Type) (L : Legend l y Z σ), P.OpenAt L t.venue ∧
          (L.O.native.Mixable → ∀ deep : Prop, (∀ j ∈ f.slots, (y j).Ordinary) ∨ deep →
            Fits L.O (L.width t) M S.clock.totalDim B (t.volume f) Z deep)

end OAI.NumberTheory.Langlands.LatticeModifications
