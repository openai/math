module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Panel

/-! Panel arrows for a curtain on the bar of its tester. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory DG Rees

variable {A B M : Type} [SmallCategory A] [Preadditive A] [Linear ℚ A]
    [SmallCategory B] [Preadditive B] [Linear ℚ B]
    {X D C : DGCat.{0}} (g : B ⥤ X.Obj) [g.Additive] (p : A → B → Prop)

/-- In applications, the tester aisle on the pad of Hot points.
The curtain is definally 'Test.curtain'. -/
abbrev window : Aisle A where
  X := B
  K := X.bar
  curtain := ⟨X, .id _, g, inferInstance⟩
  d := p

attribute [local irreducible] DGCat.instCategoryObj

omit [SmallCategory A] [Preadditive A] [Linear ℚ A] in
private lemma view_eq (f : Enh X D) :
    ((window g p).curtain.view D).obj f = g ⋙ f.h := by
  change g ⋙ ((Shape.Hom.id X.bar).pull D |>.obj f).h = _
  rw [Shape.Hom.id_pull]
  rfl

/-- Raw passage of an arrow through both evaluations. -/
def pass (F : Enh (cpx A) (X ⇉ D)) {x y : Pad p} (u : x ⟶ y) :=
  atV (F.h.map ((cpx.ι A).map u.s)) (g.obj x.x) ≫
    (F.ob ((cpx.ι A).obj y.s)).h.map (g.map u.x)

lemma glance_pass (F : Enh (cpx A) (X ⇉ D)) {x y : Pad p} (u : x ⟶ y) :
    Aligned ((((window g p).glance D).obj F).map u) (pass g p F u) :=
  (Aligned.of_eq ((window g p).glance_step F u)).trans
    (Aligned.comp .refl (Aligned.map_eq (view_eq g p (F.ob ((cpx.ι A).obj y.s))) u.x))

omit [Preadditive B] [Linear ℚ B] [g.Additive] in
private lemma pass_post (F : Enh (cpx A) C) (i : Enh C (X ⇉ D)) {x y : Pad p} (u : x ⟶ y) :
    Aligned (pass g p (i.comp F) u)
      ((i.h ⋙ (vert _ (g.obj x.x)).h).map (F.h.map ((cpx.ι A).map u.s)) ≫
        (i.ob (F.ob ((cpx.ι A).obj y.s))).h.map (g.map u.x)) :=
  Aligned.comp ((Aligned.of_eq (DGCat.Obj.comp_h_map i F ((cpx.ι A).map u.s))).vertex
    (g.obj x.x)) .refl

section

variable {Z : DGCat.{0}}

private lemma vert_step (F : Enh Z (X ⇉ D)) (b : X.Obj) {x y : Z.Obj} (u : x ⟶ y) :
    Aligned (atV (F.h.map u) b)
      (((vert D b).enh.comp F).h.map u) :=
  let V : Strict (X ⇉ D) D := vert D b
  Aligned.of_eq ((DGCat.Obj.comp_h_map V.enh F u).trans (V.enh_h_map _)).symm

end

section

attribute [local irreducible] Rees.Aisle.glance pass DGCat.Obj.comp

lemma via (a : Nick M (cpx A) (X ⇉ D)) {x y : Pad p} (u : x ⟶ y) :
    Aligned ((panel (window g p) a).map u).src (pass g p a.src u) :=
  glance_pass g p a.src u

lemma via_post (b : Nick M (cpx A) C) (i : Enh C (X ⇉ D)) {x y : Pad p} (u : x ⟶ y) :
    Aligned ((panel (window g p) (b.post i)).map u).src
      ((i.h ⋙ (vert _ (g.obj x.x)).h).map (b.src.h.map ((cpx.ι A).map u.s)) ≫
        (i.ob (b.src.ob ((cpx.ι A).obj y.s))).h.map (g.map u.x)) :=
  (via g p (b.post i) u).trans (pass_post g p b.src i u)

lemma step_post {Z : DGCat.{0}} (a : Nick M Z (X ⇉ D)) (b : X.Obj)
    {x y : Z.Obj} (u : x ⟶ y) :
    Aligned (atV (a.src.h.map u) b) ((a.post (vert D b).enh).src.h.map u) :=
  vert_step a.src b u

end

lemma via_vert (a : Nick M (cpx A) (X ⇉ D)) {x y : Pad p} (u : x ⟶ y) :
    Aligned ((panel (window g p) a).map u).src
      ((a.post (vert D (g.obj x.x)).enh).src.h.map ((cpx.ι A).map u.s) ≫
        (a.src.ob ((cpx.ι A).obj y.s)).h.map (g.map u.x)) :=
  (via g p a u).trans ((step_post a (g.obj x.x) ((cpx.ι A).map u.s)).comp .refl)

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
