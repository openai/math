module

public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Climate

/-!
# A belt up to venue
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Terrain
open Supply

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p} {y : ℕ → S.QuakeShape}

def Weft (f : Face) (D : Set (Terrain l y)) : Prop :=
  ∃ D' : Set (Terrain l y), Belt f D' ∧
    ∀ t ∈ D, ∃ s ∈ D', s.colors = t.colors ∧ s.side = t.side

variable {f g : Face} {D E : Set (Terrain l y)}

lemma Belt.weft (b : Belt f D) : Weft f D :=
  ⟨_, b, fun t ht => ⟨t,ht,rfl,rfl⟩⟩

lemma Weft.mono (b : Weft f D) (e : g ⊆ f) : Weft g D := by
  obtain ⟨_,d,w⟩ := b
  exact ⟨_, d.mono e, w⟩

lemma Weft.subset (b : Weft f D) (h : E ⊆ D) : Weft f E := by
  obtain ⟨_,d,w⟩ := b
  exact ⟨_, d, fun _ i => w _ (h i)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Terrain
