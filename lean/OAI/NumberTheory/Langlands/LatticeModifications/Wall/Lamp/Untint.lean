module

public import OAI.NumberTheory.Langlands.AG.ColoringTint

/-!
# Testing picks after field extension.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open CategoryTheory AG Space

namespace Lamp

variable {k : Type} [CommRing k] {A B : CommAlgCat.{0} k}
  {X Z : Space k} {f : Z ⟶ X} {α : Type}

lemma picked_map_iff (hA : IsField A) (hB : IsField B)
    {p : palette f α A} {z : Z A}
    (e : (palette.proj f α).app p = f.app z)
    (φ : A ⟶ B) (c) :
    palette.Picked ((palette f α).map φ p) (Z.map φ z) c ↔
      palette.Picked p z c := by
  have e' : (palette.proj f α).app ((palette f α).map φ p) = f.app (Z.map φ z) := by
    rw [(palette.proj ..).naturality, f.naturality, e]
  have := hB.isDomain
  rw [palette.picked_tint hB ⊥ e', palette.picked_tint hA _ e,
    palette.tint_map φ p z e e' ⊥]

end Lamp

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
