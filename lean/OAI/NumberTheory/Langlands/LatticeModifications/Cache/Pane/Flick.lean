module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Relay
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Spool
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Album
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Moving

/-! Spool earnings: intersection compatibility. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Rees Stand

private lemma splice {C M : Type} [SmallCategory C] {x y z x' y' z' : Row M C}
    (i : x ≅ z) (j : y ≅ z) (i' : x' ≅ z') (j' : y' ≅ z')
    {f g h}
    (a : f ≫ i'.hom.src = i.hom.src ≫ h)
    (b : g ≫ j'.hom.src = j.hom.src ≫ h) :
    f ≫ (i' ≪≫ j'.symm).hom.src = (i ≪≫ j.symm).hom.src ≫ g := by
  have t {v w : Row M C} (e : v ≅ w) : e.inv.src ≫ e.hom.src = 𝟙 _ :=
    (Row.srcIso e).inv_hom_id
  simp only [Iso.trans_hom, Iso.symm_hom, Row.comp_src]
  rw [← cancel_mono j'.hom.src]
  simp only [Category.assoc,b,t,Category.comp_id,a]
  rw [← Category.assoc j.inv.src, t, Category.id_comp]

private lemma graft {C D M : Type} [SmallCategory C] [SmallCategory D]
    {v w : Row M C} (F : C ⥤ D)
    {x y} (i : x ≅ v.map F) (j : y ≅ w.map F)
    {g} (p : v.Pass w g) {f} (e : f ≫ j.hom.src = i.hom.src ≫ F.map g) : x.Pass y f := by
  obtain ⟨g,rfl⟩ := p
  exact ⟨i.hom ≫ Row.mapHom g F ≫ j.inv, by
    rw [Row.comp_src,Row.comp_src,Row.mapHom_src,← Category.assoc,← e]
    have t : j.hom.src ≫ j.inv.src = 𝟙 _ := (Row.srcIso j).hom_inv_id
    rw [Category.assoc, t, Category.comp_id]⟩

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U F G m} {M : Type} [GeneralizedBooleanAlgebra M]
    {t : Trolley h M}
    {D : Gleaner x U m}
    {a b : Gilt t} {q : Tint t}

attribute [local irreducible] DMap.h Mint.up DGCat.instCategoryObj Album.left Album.right

namespace Spool

lemma junction (s : Spool t) (A : Album t D) : Nonempty (Junction t D) :=
  ⟨⟨fun {a q _ _} i j => A.right i q ≪≫ (A.left j a.ok).symm,
    fun {a b q _ _ _ _ i j i' j' g _ _} hy hx =>
      splice (A.right i q) (A.left j a.ok) (A.right i' q) (A.left j' b.ok)
        (A.move_right hy q) (A.move_left s.cast g hx (s.mid g)
          (s.funded ⟨b.s,a.x,s.mid g⟩ q))⟩⟩

lemma seen (s : Spool t) (A : Album t D)
    {v w r z} {i : LX q v r} {j : LX q w z} {e : h.Edge v w} {u}
    (mve : MovedX i j e u) {p} (hp : t.HotX v p) (kp : t.HotX w p) :
    (r.map (seeX h D p)).Pass (z.map (seeX h D p)) ((seeX h D p).map u) :=
  graft D.up (A.left i hp) (A.left j kp) (s.slip e hp kp q)
    (A.slide_left mve hp kp)

lemma move (s : Spool t) {r z} (i : LY a r) (j : LY b z) (g : Shift a b) :
    ∃ u, MovedY i j g u :=
  let ⟨_, h⟩ := s.toll g i.here j.here
  ⟨_, _, h, (Iso.eq_comp_inv _).mp rfl⟩

end Spool
end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
