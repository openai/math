module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Dock
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Relay

/-! Joint square over a horizontal reading. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Rees

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U F G m} {M : Type} [GeneralizedBooleanAlgebra M]
    {t : Trolley h M}
    {D : Stand.Gleaner x U m} {q : Tint t} {n : XNick h M}

namespace Junction

variable (d : Junction t D) (s : StampX q n) {a b : Gilt t} {r r'}

/-- Agreement of the two readings at a hot point. -/
def span (i : LY a r) :
    r.map (seeY h D q.1) ≅ (portico t D n).obj a :=
  d.meet i (s.letX a.s) ≪≫ (fare t D n a).symm

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj tw
  Rees.Aisle.glance panel seedPanel
  both fare portico

lemma pier {i : LY a r} {j : LY b r'} {g : Shift a b} {u} (m : MovedY i j g u) :
    (seeY h D q.1).map u ≫ (d.span s j).hom.src =
      (d.span s i).hom.src ≫ ((portico t D n).map g.hom).src := by
  have e := inverse_square (Row.srcIso _) (Row.srcIso _) (fare_square t D n g)
  unfold span
  rw [Iso.trans_hom, Row.comp_src, ← Category.assoc, d.comm m (s.move g.e), Category.assoc,
    Iso.trans_hom, Row.comp_src, Category.assoc]
  exact congrArg (_ ≫ ·) e

section
omit [Serre.Available]
variable {M C : Type} [SmallCategory C] {r s x y : Row M C}
    (i : r ≅ x) (j : s ≅ y)

private lemma take (g : x ⟶ y) (u : r.src ⟶ s.src)
    (e : u ≫ j.hom.src = i.hom.src ≫ g.src) :
    (i.hom ≫ g ≫ j.inv).src = u := by
  rw [← cancel_mono j.hom.src, e, ← Row.comp_src]
  simp

private lemma full (f : r ⟶ s) (g : x ⟶ y)
    (h : ∀ a b : r ⟶ s, a.src = b.src → a = b)
    (e : f.src ≫ j.hom.src = i.hom.src ≫ g.src) :
    f ≫ j.hom = i.hom ≫ g := by
  rw [← h _ f (take i j g f.src e)]
  simp
end

include d s in
lemma seen_pass {i : LY a r} {j : LY b r'} {g : Shift a b} {u} (m : MovedY i j g u) :
    (r.map (seeY h D q.1)).Pass (r'.map (seeY h D q.1)) ((seeY h D q.1).map u) :=
  ⟨_, take _ _ _ _ (d.pier s m)⟩

lemma spans (rly : Relay t D) {i : LY a r} {j : LY b r'} {g : Shift a b} (f : r ⟶ r')
    (m : MovedY i j g f.src) :
    Row.mapHom f (seeY h D q.1) ≫ (d.span s j).hom =
      (d.span s i).hom ≫ (portico t D n).map g.hom :=
  full _ _ _ _ (rly.cash i j q) (d.pier s m)

end Junction

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
