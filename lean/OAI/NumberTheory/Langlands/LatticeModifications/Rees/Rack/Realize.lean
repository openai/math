module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Aisle

/-!
# Joint realization by rows

A quiet trilinear diagram on positive triplets is realized by a joint
Pack if and only if its rows in each of the two observing shapes are
realized. To fold to a Pack:

* Realize along the y rows, folding to an ordinary diagram on positive
  pairs in x (static pairs), valued in enhanced diagrams in y.
* This fold inherits quietness by unary y-resolution, and bi-additivity
  by positive testing.
* To check realization along an x row, postcompose by each available y
  vertex and use the x row hypothesis. The y vertices jointly detect.
* Now fold to a Pack.

Again full faithfulness holds under quietness.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees

open DG _root_.CategoryTheory Limits

namespace Rack

variable {S : Type} [SmallCategory S] [Preadditive S] [Linear ℚ S]
    {D C : DGCat.{0}} (r : Rack S)

abbrev ends (a : Pad r.x.d) := r.y.d a.s

omit [Linear ℚ S] in
lemma Valid.room {r : Rack S} (v : r.Valid) :
    r.y.curtain.Room r.ends := by
  obtain ⟨l,h,k⟩ := v.2.2
  exact ⟨l,h,fun _ => k _⟩

abbrev survey (D : DGCat.{0}) :=
  r.y.curtain.survey r.ends D

omit [Preadditive S] [Linear ℚ S] in
lemma reify_eq_survey (D : DGCat.{0}) :
    r.reify D = r.survey D := rfl

lemma glance_obj (F : r.Pack D) :
    (r.glance D).obj F = (r.survey _).obj ((r.x.glance _).obj F) := by
  unfold glance
  rw [reify_eq_survey, Functor.comp_obj]

omit [Preadditive S] [Linear ℚ S] in
lemma surveyY (f : Pad r.x.d ⥤ Diag r.y.K D) (a) :
    Trip.rowY _ _ a ⋙ (r.survey D).obj f =
      (r.y.curtain.on _ D).obj (f.obj a) :=
  Curtain.survey_row ..

omit [Preadditive S] [Linear ℚ S] in
lemma surveyX (f : Pad r.x.d ⥤ Diag r.y.K D) (b) :
    Trip.rowX _ _ b ⋙ (r.survey D).obj f =
      Pad.row _ b.s ⋙ f ⋙ (vert _ (r.y.curtain.vertex b.x)).h := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y g
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

  let m := Pad.row r.x.d b.s
  exact Curtain.survey_col_map _ r.ends f b.x
    (a := ⟨m.obj x,b.ok⟩) (b := ⟨m.obj y,b.ok⟩) (m.map g)

variable {r}

section

variable {A B : Type} [SmallCategory A] [SmallCategory B] [Preadditive A] [Preadditive B]

omit [Linear ℚ S] in
private theorem of_sum {f : Pad r.x.d ⥤ A} {G : Pad r.ends ⥤ B} (m : Trip.Multi G)
    (sum : ∀ {a b} (u v w : a ⟶ b),
      (∀ (y : r.y.X) (ha : r.ends a y) (hb : r.ends b y),
        let m := fun i => (Pad.col r.ends y ⋙ G).map (X := ⟨a,ha⟩) (Y := ⟨b,hb⟩) i
        m u = m v + m w) → f.map u = f.map v + f.map w) :
    Pad.Bi f where
  row s := by
    constructor
    intro a b g h
    let w := Pad.row r.x.d s
    apply sum (w.map (g+h)) (w.map g) (w.map h)
    intro y hy _
    let B : Pad r.y.d := ⟨s,y,hy⟩
    have := m.addX B
    exact (Trip.rowX _ _ B ⋙ G).map_add (f := g) (g := h)
  col x := by
    constructor
    intro a b g h
    let w := Pad.col r.x.d x
    apply sum (w.map (g+h)) (w.map g) (w.map h)
    intro y hy hy'
    have := m.addS x y
    exact (Trip.rowS _ _ x y ⋙ G).map_add
      (X := ⟨a.val,a.ok,hy⟩) (Y := ⟨b.val,b.ok,hy'⟩) (f := g) (g := h)

end

omit [Linear ℚ S] in
lemma survey_bi [Stable D] (v : r.Valid)
    {f : Pad r.x.d ⥤ Diag r.y.K D}
    (q : Quiet ((r.survey D).obj f) ((r.survey D).obj f))
    (m : Trip.Multi ((r.survey D).obj f)) :
    Pad.Bi f :=
  of_sum (G := (r.y.curtain.survey r.ends D).obj f) m (v.room.map_sum q)

lemma Valid.of_survey [MoritaLaw] [Stable D] (v : r.Valid)
    (f : Pad r.x.d ⥤ Diag r.y.K D)
    (q : Quiet ((r.survey D).obj f) ((r.survey D).obj f))
    (m : Trip.Multi ((r.survey D).obj f))
    (px : ∀ b,
      r.x.curtain.Possible _ (Trip.rowX r.x.d r.y.d b ⋙ (r.survey D).obj f)) :
    r.x.Possible f := by
  have bi := survey_bi v q m
  have n := v.room.quiet q
  refine v.1.possible bi n fun s => ?_
  let c := r.y.curtain
  let e (y : FullDom (r.y.d s)) := (vert D (c.vertex y.val)).enh
  refine (v.1.room.resolves s).of_detect (bi.row s)
    (fun x y => n _ _) e ?_ ?_ ?_
  · intro _ h
    exact (v.2.room.resolves s).zero fun y hy => h ⟨y,hy⟩

  · intro y
    unfold e
    rw [Strict.enh_h]
    intro x x'
    exact q ⟨⟨s,x.val,x.ok⟩,y.val,y.ok⟩ ⟨⟨s,x'.val,x'.ok⟩,y.val,y.ok⟩
  · intro y
    specialize px ⟨s,y.val,y.ok⟩
    rw [surveyX] at px
    unfold e
    rw [Strict.enh_h]
    exact px

lemma Valid.of_rows [MoritaLaw] [Stable D] (v : r.Valid)
    {g : r.trip ⥤ D.Obj} (q : Quiet g g) (m : Trip.Multi g)
    (px : ∀ b, r.x.curtain.Possible _ (Trip.rowX _ _ b ⋙ g))
    (py : ∀ a, r.y.curtain.Possible _ (Trip.rowY _ _ a ⋙ g)) :
    r.Possible g := by
  have c : Pad.Clean g := by
    intro _ _ u h
    refine m.zero_of_s u ?_
    by_contra hn
    exact h (v.2.1 _ hn)
  obtain ⟨f,⟨i⟩⟩ := v.room.fold q c py
  obtain ⟨F,⟨j⟩⟩ := v.of_survey f (q.of_iso i.symm i.symm)
    (m.of_iso i.symm)
    (fun b => (px b).of_iso (Functor.isoWhiskerLeft _ i.symm))
  refine ⟨F,?_⟩
  rw [glance_obj]
  exact ⟨(r.survey D).mapIso j ≪≫ i⟩

namespace Possible
variable {g : r.trip ⥤ D.Obj}

lemma of_iso {g' : r.trip ⥤ D.Obj} (p : r.Possible g)
    (i : g ≅ g') : r.Possible g' := by
  obtain ⟨F,⟨j⟩⟩ := p
  exact ⟨F,⟨j ≪≫ i⟩⟩

lemma rowY (p : r.Possible g) (a) :
    r.y.curtain.Possible _ (Trip.rowY _ _ a ⋙ g) := by
  obtain ⟨F,⟨i⟩⟩ := p
  refine Curtain.Possible.of_iso ?_ (Functor.isoWhiskerLeft _ i)
  rw [glance_obj, surveyY]
  exact ⟨_,⟨Iso.refl _⟩⟩

lemma rowX (p : r.Possible g) (b) :
    r.x.curtain.Possible _ (Trip.rowX _ _ b ⋙ g) := by
  obtain ⟨F,⟨i⟩⟩ := p
  refine Curtain.Possible.of_iso ?_ (Functor.isoWhiskerLeft _ i)
  rw [glance_obj, surveyX]
  rw [← Strict.enh_h, ← Aisle.glance_post, Aisle.glance_row]
  exact ⟨_,⟨Iso.refl _⟩⟩

end Possible

lemma Valid.quietFF [MoritaLaw] [Stable D] (v : r.Valid) :
    QuietFF (r.glance D) := by
  unfold glance
  rw [reify_eq_survey]
  exact v.room.quietFF.comp (r.x.glance (r.y.K ⤇ D)) fun x y q =>
    v.1.quietFF (x := x) (y := y) (v.room.quiet q)

/-- Postcompose with a coefficient change. -/
abbrev transform (r : Rack S) (F : r.Pack D) (e : Enh D C) : r.Pack C :=
  ((e.post r.y.K).post r.x.K).comp F

lemma glance_post (r : Rack S) (F : r.Pack D) (e : Enh D C) :
    (r.glance C).obj (r.transform F e) = (r.glance D).obj F ⋙ e.h := by
  rw [glance_obj, glance_obj]
  unfold transform survey
  rw [Aisle.glance_post, Curtain.survey_post]

lemma Possible.post {g : r.trip ⥤ D.Obj} (p : r.Possible g) (e : Enh D C) :
    r.Possible (g ⋙ e.h) := by
  obtain ⟨F,⟨i⟩⟩ := p
  refine ⟨r.transform F e,?_⟩
  rw [glance_post]
  exact ⟨Functor.isoWhiskerRight i _⟩

lemma Valid.of_detect [MoritaLaw] [Stable D] [Stable C] (v : r.Valid)
    {g : r.trip ⥤ D.Obj} (q : Quiet g g) (m : Trip.Multi g)
    {I : Type} (e : I → Enh D C)
    (detect : ∀ U, (∀ i, IsZero ((e i).ob U)) → IsZero U)
    (qui : ∀ i, Quiet (g ⋙ (e i).h) (g ⋙ (e i).h))
    (ps : ∀ i, r.Possible (g ⋙ (e i).h)) : r.Possible g := by
  refine v.of_rows q m ?_ ?_
  · intro b
    exact (v.1.room.resolves _).of_detect (m.addX b) (fun _ _ => q _ _) e detect
      (fun i _ _ => qui i _ _) (fun i => (ps i).rowX _)
  · intro a
    exact (v.2.room.resolves _).of_detect (m.addY a) (fun _ _ => q _ _) e detect
      (fun i _ _ => qui i _ _) (fun i => (ps i).rowY _)

end Rack
end OAI.NumberTheory.Langlands.LatticeModifications.Rees
