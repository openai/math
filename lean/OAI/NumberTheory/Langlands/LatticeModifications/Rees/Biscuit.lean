module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Mount
public import OAI.NumberTheory.Langlands.DG.SwapDiag

/-!
Transpose a positive pack.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees

open _root_.CategoryTheory DG

section

variable {X Y C Z : Type} [SmallCategory X] [SmallCategory Y]
    [SmallCategory C] [SmallCategory Z]

lemma mirror {F G : C ⥤ X ⥤ Y} (p : ∀ c, F.obj c = G.obj c)
    (u : ∀ x, F ⋙ (evaluation X Y).obj x = G ⋙ (evaluation X Y).obj x) :
    F = G := by
  refine CategoryTheory.Functor.ext p fun {c d} f => NatTrans.ext (funext fun x => ?_)
  simp only [NatTrans.comp_app, eqToHom_app]
  exact CategoryTheory.Functor.congr_hom (u x) f

lemma mirror_left {A : Type} [SmallCategory A] (F : C ⥤ X ⥤ Y) (G : Z ⥤ A ⥤ Y)
    (k : Z ⥤ C) (t : X ⥤ A)
    (p : ∀ c, F.obj (k.obj c) = t ⋙ G.obj c)
    (u : ∀ x, k ⋙ F ⋙ (evaluation _ _).obj x = G ⋙ (evaluation _ _).obj (t.obj x)) :
    k ⋙ F = G ⋙ (Functor.whiskeringLeft _ _ _).obj t :=
  mirror p u

namespace Panel

@[instance_reducible]
def twist : Rect X Y ⥤ Rect Y X where
  obj a := ⟨a.x,a.s,trivial⟩
  map f := ⟨f.x,f.s⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma row_twist (x) (F : Rect Y X ⥤ Z) :
    Row x ⋙ twist ⋙ F = Col x ⋙ F := rfl
lemma col_twist (y) (F : Rect Y X ⥤ Z) :
    Col y ⋙ twist ⋙ F = Row y ⋙ F := rfl

lemma rect_ext {F G : Rect X Y ⥤ Z}
    (r : ∀ x, Row x ⋙ F = Row x ⋙ G)
    (c : ∀ y, Col y ⋙ F = Col y ⋙ G) :
    F = G := by
  let k (a : Rect X Y) : F.obj a = G.obj a :=
    CategoryTheory.Functor.congr_obj (r a.s) ⟨a.x,trivial⟩
  refine CategoryTheory.Functor.ext k fun {a b} f => ?_
  let d : Rect X Y := ⟨a.s,b.x,trivial⟩
  let v : a ⟶ d := ⟨𝟙 _,f.x⟩
  let w : d ⟶ b := ⟨f.s,𝟙 _⟩
  have f' : f = v ≫ w :=
    (Pad.Arrow.ext (Category.id_comp _) (Category.comp_id _)).symm
  have j : F.map v = eqToHom (k _) ≫ G.map v ≫ eqToHom (k _).symm :=
    CategoryTheory.Functor.congr_hom (r a.s)
      (X := ⟨_,trivial⟩) (Y := ⟨_,trivial⟩) f.x
  have l : F.map w = eqToHom (k _) ≫ G.map w ≫ eqToHom (k _).symm :=
    CategoryTheory.Functor.congr_hom (c b.x)
      (X := ⟨_,trivial⟩) (Y := ⟨_,trivial⟩) f.s
  rw [f',Functor.map_comp,Functor.map_comp,j,l]
  simp

end Panel
end

namespace Panel

variable {X Y : Type} [SmallCategory X] [SmallCategory Y] [Preadditive X] [Preadditive Y]
  {K L : Shape} (r : Curtain X K) (s : Curtain Y L) (D : DGCat.{0})

lemma eval (a) :
    view r s D ⋙ (evaluation _ _).obj a =
    (vert _ (r.vertex a.s)).h ⋙ (vert _ (s.vertex a.x)).h := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun {_ _} f => ?_
  erw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  exact view_app r s f a

variable {D}

lemma column (F : Diag K (L ⤇ D)) (y : Y) :
    Col y ⋙ (view r s D).obj F =
      (r.on _ D).obj (((vert D (s.vertex y)).post K).obj F) := by
  rw [view_obj, Col, Curtain.survey_col]
  rw [← Strict.enh_comp, Curtain.on_post, Strict.enh_h]
  rfl

lemma twist_view_obj (F : Diag L (K ⤇ D)) :
    (view r s D).obj ((swapDiag _ _ _).obj F) =
    twist ⋙ (view s r D).obj F := by
  apply rect_ext
  · intro x
    rw [row]
    have k : ((swapDiag _ _ _).obj F).ob (r.vertex x) =
        ((vert D (r.vertex x)).post L).obj F :=
      congrArg (fun g => Strict.obj g F) (vert_swap ..)
    rw [k, row_twist, column]
  · intro y
    rw [col_twist, column, ← Strict.comp_obj, post_vert_swap]
    exact (row s r F y).symm

lemma twist_view :
    (swapDiag _ _ _).h ⋙ view r s D =
    view s r D ⋙ (Functor.whiskeringLeft _ _ _).obj twist := by
  refine mirror_left _ _ _ _ (twist_view_obj r s) fun a => ?_
  rw [eval, eval, ← Functor.assoc, ← Strict.comp_h, vert_swap, ← Strict.comp_h,
    Strict.vert_post, Strict.comp_h]
  dsimp only [twist]

end Panel

namespace Rack

variable {S : Type} [SmallCategory S] [Preadditive S] [Linear ℚ S]
  (r : Rack S) {D : DGCat.{0}}

abbrev twirl (F : r.swap.Pack D) : r.Pack D :=
  (swapDiag _ _ _).enh.comp F

omit [Preadditive S] [Linear ℚ S] in
private lemma bend {C : Type} [SmallCategory C] (F : S ⥤ Rect r.y.X r.x.X ⥤ C) :
    Trip.read.obj (F ⋙ (Functor.whiskeringLeft _ _ _).obj Panel.twist) =
    Trip.swap r.x.d r.y.d ⋙ Trip.read.obj F := rfl

lemma glance_twirl (F : r.swap.Pack D) :
    (r.glance _).obj (r.twirl F) = Trip.swap _ _ ⋙ (r.swap.glance _).obj F := by
  erw [glance_rect, glance_rect, twirl, atGens_post, Strict.enh_h, Functor.assoc,
    both, Panel.twist_view, ← Functor.assoc]
  exact r.bend ((atGens _).obj F ⋙ r.swap.both D)

end Rack

section Pull
variable {S : Type} [SmallCategory S] [Preadditive S] [Linear ℚ S]
    (x y z : Aisle S) {D : DGCat.{0}}
    (P : Strict (z.K ⤇ D) (y.K ⤇ D))
    (g : y.X ⥤ z.X)
    (k : ∀ a b, y.d a b → z.d a (g.obj b))

@[instance_reducible]
def inner : Trip x.d y.d ⥤ Trip x.d z.d :=
  Trip.map _ _ _ _ (𝟭 _) (𝟭 _) g (fun _ _ => id) k

omit [Preadditive S] [Linear ℚ S] in
private lemma inner_render {A B C : Type} [SmallCategory A] [SmallCategory B] [SmallCategory C]
    (F : Pad x.d ⥤ A) (E : A ⥤ z.X ⥤ B) (H : C ⥤ y.X ⥤ B) (Q : A ⥤ C)
    (h : Q ⋙ H = E ⋙ (Functor.whiskeringLeft _ _ _).obj g) :
    (Pad.render (fun a => y.d a.s) H).obj (F ⋙ Q) =
    inner x y z g k ⋙ (Pad.render _ E).obj F := by
  change (Pad.render _ (Q ⋙ H)).obj F = _
  rw [h]
  rfl

lemma glance_inner
    (h : P.h ⋙ y.curtain.view D =
      z.curtain.view D ⋙ (Functor.whiskeringLeft _ _ _).obj g)
    (F : (Rack.mk x z).Pack D) :
    ((Rack.mk x y).glance D).obj ((P.post x.K).enh.comp F) =
    inner x y z g k ⋙ ((Rack.mk x z).glance D).obj F := by
  rw [← Strict.enh_post, Rack.glance_obj, Rack.glance_obj]
  rw [Aisle.glance_post, Strict.enh_h]
  exact inner_render x y z g k ((x.glance _).obj F) (z.curtain.view D)
    (y.curtain.view D) P.h h

end Pull

lemma Curtain.view_pre {X : Type} [SmallCategory X] [Preadditive X]
    {K : Shape} (r : Curtain X K)
    {C : DGCat.{0}} (F : Diag K C) (D : DGCat.{0}) :
    (F.pre D).h ⋙ r.view D =
    underlying C D ⋙ (Functor.whiskeringLeft _ _ _).obj ((r.view C).obj F) := by
  refine mirror_left _ _ _ _ (fun _ => r.view_comp ..) (fun x => ?_)
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun {_ _} f => ?_
  erw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  exact (r.view_app _ x).trans (atV_pre F f _)

end OAI.NumberTheory.Langlands.LatticeModifications.Rees
