module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Loose
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Polarized

/-! # The strict product of two presentable models -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S}

namespace Model

structure Fused (M N Z : Model O T) : Prop where
  left : ∃ a, Z.act.Equivariant M.act a ∧ a ≫ M.map = Z.map
  right : ∃ a, Z.act.Equivariant N.act a ∧ a ≫ N.map = Z.map
  universal {X : Space R.k} (h : X ⟶ O.space) : Charted X →
    Dense (ptMap h ⁻¹' O.generic) →
    (∃ a, a ≫ M.map = h) → (∃ a, a ≫ N.map = h) → ∃ a, a ≫ Z.map = h

def Fuse (O : Layer S) (T : Trait S) (n : Precision S) : Prop :=
  ∀ ⦃M N : Model O T⦄, M.Polarized → N.Polarized → M.Loose n → N.Loose n →
    ∃ Z : Model O T, Z.Polarized ∧ Z.Loose n ∧ Fused M N Z

end Model
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
