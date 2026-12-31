module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid

/-!
# Lifting to a valid layer from a choice on parameter zero
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory

class LiningAPI (R : Roster) : Prop where
  ext {S : Shape R} {O : Layer S} (v : O.Valid) {A} {x y : O.space A}
      (h : O.forget.app x = O.forget.app y) :
    (∀ {K} (f : A ⟶ K), IsField K →
      R.line.map f (O.t.app x) = (0 : R.Coord K) →
      O.space.map f x = O.space.map f y) →
    x = y
  ext_local {S : Shape R} {O : Layer S} (v : O.Valid) {A B : R.Alg} [IsLocalRing B] {x y : O.space A}
      (h : O.forget.app x = O.forget.app y) (f : A ⟶ B) :
    IsLocalHom f.hom → O.space.map f x = O.space.map f y → x = y
  lift {S : Shape R} {O : Layer S} (v : O.Valid) {U V : Space R.k}
      (base : U ⟶ R.line ×ₛ S.atlas O.level)
      (i : V ⟶ U) (g : V ⟶ O.space)
      (sq : g ≫ O.forget = i ≫ base)
      (hi : ∀ {A}, Function.Injective (i.app (A := A)))
      (all : ∀ {A} (u : U A), (base.app u).1 = (0 : R.Coord A) → ∃ x, i.app x = u) :
    ∃ G : U ⟶ O.space, G ≫ O.forget = base ∧ i ≫ G = g

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
