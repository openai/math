module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.Down
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.DeckVia

/-! Restrict descent data along a homomorphism. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.Down
open CategoryTheory

universe w
variable {k : Type} [CommRing k] {D : Display k} {G H : Type} [Group G] [Group H]
  {S : Deck D G} {R : Type*} [CommRing R]
  {P Q : D.Testᵒᵖ ⥤ ModuleCat.{w} R} (A : S.Down P) (u : H →* G)

/-- Restrict the action to a subgroup (or along any homomorphism). -/
def via : (S.pre u).Down P where
  res f := A.res f.arr
  res_comp f g := A.res_comp f.arr g.arr
  res_unit := A.res_unit

lemma via_move (g X) : (A.via u).move g X = A.move (u g) X := rfl

lemma via_pull (g) : (A.via u).pull g = A.pull (u g) := rfl

lemma Maps.via {A : S.Down P} {B : S.Down Q} {η : P ⟶ Q} (h : A.Maps B η) :
    (A.via u).Maps (B.via u) η := fun _ _ f => h f.arr

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.Down
