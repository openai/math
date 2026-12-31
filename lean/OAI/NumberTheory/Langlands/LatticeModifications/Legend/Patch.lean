module

public import OAI.NumberTheory.Langlands.LatticeModifications.Legend

/-!
# Which legends are used where

The relation will depend only on venue. In particular it doesn't depend on
speed tests or role details.
-/
@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Legend
open Supply Filter

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  {S : FieldSetup F}

structure Patch (l : S.Scope p) where
  ok {y Z σ} : Legend l y Z σ → Venue l y → Prop

variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
namespace Patch

structure OpenAt (R : Patch l) {Z σ} (L : Legend l y Z σ) (v : Venue l y)
    : Prop where
  fin : Finite σ
  honest : L.Honest
  ok : R.ok L v

def Covers (R : Patch l) (f : Face) (D : Set (Terrain l y)) : Prop :=
  ∀ Z, Z ⊆ f.slots → Z.Nonempty →
    ∃ (ι : Type) (_ : Finite ι) (σ : ι → Type) (L : ∀ i, Legend l y Z (σ i)),
      ∀ t ∈ D, ∃ i, R.OpenAt (L i) t.venue ∧ (L i).Calm

end Patch
end OAI.NumberTheory.Langlands.LatticeModifications.Legend
