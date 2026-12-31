module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Panel
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Rack.Realize

/-!
# Mounting a panel onto a seed operation

Given an enhanced operation from seeds to representations (of M), we
plug a bi-whisker panel to get a rack Pack. This gives two descriptions:

* its glance, on positive triplets;
* its static corridors, i.e., evaluating at x but not yet y; here the
  comparison is natural on **all** raw inputs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees

open _root_.CategoryTheory Limits DG


section
variable {S X Y A B D : Type} [SmallCategory S] [SmallCategory X] [SmallCategory Y]
  [SmallCategory A] [SmallCategory B] [SmallCategory D]
  {d : S → X → Prop} {e : S → Y → Prop}

namespace Trip

@[instance_reducible]
def toRect : Trip d e ⥤ Rect S (Rect X Y) where
  obj a := ⟨a.s.s, ⟨a.s.x,a.x,trivial⟩, trivial⟩
  map f := ⟨f.s.s, ⟨f.s.x,f.x⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Evaluate a family on the positive triplets. -/
@[instance_reducible]
def read : (S ⥤ Rect X Y ⥤ D) ⥤ Trip d e ⥤ D :=
  Pad.render (fun _ _ => True) (𝟭 _) ⋙ (Functor.whiskeringLeft _ _ _).obj toRect

lemma read_map (P : S ⥤ Rect X Y ⥤ D) {a b : Trip d e} (u : a ⟶ b) :
    (read.obj P).map u = (P.map u.s.s).app ⟨a.s.x,a.x,trivial⟩ ≫
      (P.obj b.s.s).map (Y := ⟨b.s.x,b.x,trivial⟩) ⟨u.s.x,u.x⟩ :=
  rfl

lemma read_assoc (P : S ⥤ A) (u : A ⥤ X ⥤ B) (v : B ⥤ Y ⥤ D) :
    (Pad.render (fun a => e a.s) v).obj ((Pad.render d u).obj P) =
      read.obj (P ⋙ u ⋙ Pad.render (fun _ _ => True) v) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro a b f
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  let j := (u.map (P.map f.s.s)).app a.s.x
  let k := (u.obj (P.obj b.s.s)).map f.s.x
  change (v.map (j ≫ k)).app a.x ≫ _ =
    (v.map j).app a.x ≫ (v.map k).app a.x ≫ _
  rw [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rfl

end Trip
end

namespace Rack

variable {S : Type} [SmallCategory S] [Preadditive S] [Linear ℚ S]


variable {D M : DGCat.{0}} (r : Rack S)

abbrev both (D : DGCat.{0}) :=
  Panel.view r.x.curtain r.y.curtain D

lemma glance_rect (F : r.Pack D) :
    (r.glance _).obj F = Trip.read.obj ((atGens _).obj F ⋙ r.both D) := by
  rw [glance_obj, Aisle.glance_obj]
  exact Trip.read_assoc ((atGens _).obj F) _ _


variable (G : Enh (cpx S) (M ⇉ D))

/-- Explicit triplet formula, using a bi-panel on the whole rectangle,
but output at all positive triples. -/
@[instance_reducible]
def board (G : Enh (cpx S) (M ⇉ D)) (f : Rect r.x.X r.y.X ⥤ M.Obj) :
    r.trip ⥤ D.Obj :=
  Trip.read.obj ((atGens _).obj G ⋙ along D f)

lemma board_step (f : Rect r.x.X r.y.X ⥤ M.Obj) {a b} (u : a ⟶ b) :
    (r.board G f).map u =
      atV (G.h.map ((cpx.ι S).map u.s.s)) (f.obj ⟨a.s.x,a.x,trivial⟩) ≫
        (G.ob ((cpx.ι S).obj b.s.s)).h.map
          (f.map (Y := ⟨b.s.x,b.x,trivial⟩) ⟨u.s.x,u.x⟩) :=
  Trip.read_map ..

/-- Panel-mounted action. -/
def mount (G : Enh (cpx S) (M ⇉ D)) (F : Diag r.x.K (r.y.K ⤇ M)) : r.Pack D :=
  (Panel.plug F D).enh.comp G

lemma glance_mount (F) {f} (i : (r.both M).obj F ≅ f) :
    Nonempty ((r.glance D).obj (r.mount G F) ≅ r.board G f) := by
  rw [glance_rect, mount, atGens_post, Strict.enh_h]
  refine ⟨Trip.read.mapIso (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ ?_)⟩
  exact eqToIso (Panel.view_plug _ _ _ _) ≪≫ alongIso _ i

/-- Static corridor at x: raw positive seed operations at that static point,
before passing to prices. -/
@[instance_reducible]
def corridor (H : r.Pack D) (x : r.x.K.Obj) :
    (cpx S).Obj ⥤ Diag r.y.K D :=
  H.h ⋙ (vert _ x).h

lemma corridor_mount (F) (x) :
    r.corridor (r.mount G F) x = G.h ⋙ ((F.ob x).pre D).h := by
  unfold corridor mount
  rw [DGCat.Obj.comp_h, Strict.enh_h, CategoryTheory.Functor.assoc,
    ← Strict.comp_h, Panel.plug_vert]

variable {r}

omit [Linear ℚ S] in
lemma Aisle_resolves {r : Aisle S} (v : r.Valid) :
    r.curtain.Resolves (fun _ => True) := by
  obtain ⟨_,h,_⟩ := v.2
  exact h _ (Filter.Eventually.of_forall fun _ => trivial)

/-- Pack with the computed glance and any prescribed static row readings. -/
lemma mounted [MoritaLaw] [Stable M] (v : r.Valid)
    {f : Rect r.x.X r.y.X ⥤ M.Obj} (q : Quiet f f)
    (row : ∀ x, r.y.curtain.Possible _ (Panel.Row x ⋙ f))
    (col : ∀ y, r.x.curtain.Possible _ (Panel.Col y ⋙ f)) :
    ∃ H, Nonempty ((r.glance D).obj H ≅ r.board G f) ∧
      ∀ x U, Nonempty ((r.y.curtain.on _ M).obj U ≅ Panel.Row x ⋙ f) →
      Nonempty (r.corridor H (r.x.curtain.vertex x) ≅ G.h ⋙ (U.pre D).h) := by
  have w := Aisle_resolves v.2
  obtain ⟨F,⟨i⟩⟩ := Panel.realize (Aisle_resolves v.1) w q row col
  refine ⟨r.mount G F, glance_mount _ G _ i, fun x _ j => ?_⟩
  obtain ⟨k⟩ := Panel.row_iso w q i x j.some
  rw [corridor_mount]
  exact ⟨Functor.isoWhiskerLeft _ (preIso _ k)⟩

end Rack
end OAI.NumberTheory.Langlands.LatticeModifications.Rees
