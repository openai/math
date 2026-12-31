module
public import OAI.NumberTheory.Langlands.DG.PostH
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Aisle

/-!
# Panels: gluing separately realizable bi-whiskers

Suppose we vary in a static shape X and an active shape Y, with values
in some test category M. We already have all pairs (no positivity
restriction needed on these packet operations themselves). If this
pairing realizes in each variable, it realizes jointly, under the usual
orthogonality and curtain hypotheses. Moreover the joint panel recovers
the row actions in y for each static x.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees

open _root_.CategoryTheory Limits DG


variable {X Y : Type} [SmallCategory X] [Preadditive X]
  [SmallCategory Y] [Preadditive Y] {K L : Shape} {D : DGCat.{0}}

/-- Index for the full rectangle. -/
abbrev Rect (X Y : Type) := Pad (fun (_ : X) (_ : Y) => True)

namespace Panel

abbrev Row (x : X) : FullDom (fun _ : Y => True) ⥤ Rect X Y :=
  Pad.row (fun (_ : X) (_ : Y) => True) x
abbrev Col (y : Y) : FullDom (fun _ : X => True) ⥤ Rect X Y :=
  Pad.col (fun (_ : X) (_ : Y) => True) y

variable (r : Curtain X K) (s : Curtain Y L)

@[instance_reducible]
def view (D : DGCat.{0}) : Diag K (L ⤇ D) ⥤ Rect X Y ⥤ D.Obj :=
  r.view _ ⋙ s.survey _ _

lemma view_obj (F : Diag K (L ⤇ D)) :
    (view r s D).obj F = (s.survey _ _).obj ((r.view _).obj F) := by
  unfold view
  rw [Functor.comp_obj]

lemma row (F : Diag K (L ⤇ D)) (x : X) :
    Row x ⋙ (view r s D).obj F =
      (s.on _ D).obj (F.ob (r.vertex x)) := by
  rw [view_obj]
  exact Curtain.survey_row ..

variable {r s} [Linear ℚ Y] [Stable D]

/-- Any realization of the static row recovers the same action. -/
lemma row_iso (v : s.Resolves (fun _ => True))
    {f : Rect X Y ⥤ D.Obj} (q : Quiet f f) {F}
    (i : (view r s D).obj F ≅ f) (x : X) {G}
    (j : (s.on _ D).obj G ≅ Row x ⋙ f) :
    Nonempty (F.ob (r.vertex x) ≅ G) := by
  let k := (eqToIso (row r s F x)).symm ≪≫ Functor.isoWhiskerLeft _ i
  have p : Quiet (Row x ⋙ f) (Row x ⋙ f) := fun _ _ => q _ _
  exact ⟨(v.quietFF.iso (p.of_iso k.symm j.symm) (k ≪≫ j.symm)).choose⟩

omit [SmallCategory X] [Preadditive X] in
private lemma room (v : s.Resolves (fun _ => True)) :
    s.Room (fun (_ : X) _ => True) := by
  refine ⟨⊤, fun p hp => ?_, fun _ => Filter.Eventually.of_forall fun _ => trivial⟩
  have h : p = (fun _ => True) :=
    funext fun y => propext (iff_true_intro (Filter.eventually_top.mp hp y))
  rwa [h]

variable [Linear ℚ X] [MoritaLaw]

lemma realize (v : r.Resolves (fun _ => True)) (w : s.Resolves (fun _ => True))
    {f : Rect X Y ⥤ D.Obj} (q : Quiet f f)
    (row : ∀ x, s.Possible _ (Row x ⋙ f)) (col : ∀ y, r.Possible _ (Col y ⋙ f)) :
    ∃ F, Nonempty ((view r s D).obj F ≅ f) := by
  obtain ⟨G,⟨j⟩⟩ := (room w).fold q
    (fun _ _ _ h => (h fun _ _ => trivial).elim) row
  have n := q.of_iso j.symm j.symm
  have nG := (room w).quiet n
  have cp y := (col y).of_iso (Functor.isoWhiskerLeft _ j.symm)
  have := (room w).additive n (fun y => (cp y).additive)

  let pos (_ : X) := True
  have p : r.Possible pos (FullDom.inc pos ⋙ G) := by
    refine v.of_detect inferInstance (fun _ _ => nG _ _)
      (fun y => (vert D (s.vertex y)).enh) ?_ ?_ ?_
    · exact fun _ h => w.zero fun y _ => h y
    · intro y
      rw [Strict.enh_h]
      exact fun a b => n ⟨a.val,y,trivial⟩ ⟨b.val,y,trivial⟩
    · intro y
      specialize cp y
      unfold Col at cp
      rw [Curtain.survey_col] at cp
      rw [Strict.enh_h]
      exact cp
  obtain ⟨F,⟨i⟩⟩ := p
  let a : X ⥤ FullDom pos := FullDom.lift (𝟭 X) (fun _ => trivial)
  let k : (r.view _).obj F ≅ G := Functor.isoWhiskerLeft a i
  exact ⟨F,⟨eqToIso (view_obj r s F) ≪≫ (s.survey _ _).mapIso k ≪≫ j⟩⟩

end Panel

/-- In a diagram equality with definitionally identical internal vertices,
one can transport an arrow by simply checking its components. -/
private lemma heq_nat {A B : Type} [SmallCategory A] [SmallCategory B]
    {f g f' g' : A ⥤ B} (p : f = f') (q : g = g') {v : f ⟶ g} {w : f' ⟶ g'}
    (a : ∀ x, v.app x ≍ w.app x) : v ≍ w := by
  subst p q
  exact heq_of_eq (NatTrans.ext (funext fun x => eq_of_heq (a x)))

variable {M : DGCat.{0}}

/-- Evaluate along an ordinary diagram. -/
@[instance_reducible]
def along {A : Type} [SmallCategory A] (D : DGCat.{0}) (f : A ⥤ M.Obj) :
    Enh M D ⥤ A ⥤ D.Obj :=
  underlying M D ⋙ (Functor.whiskeringLeft _ _ _).obj f

lemma along_app {A : Type} [SmallCategory A] (f : A ⥤ M.Obj)
    {E E' : Enh M D} (u : E ⟶ E') (a) :
    ((along _ f).map u).app a = atV u (f.obj a) := rfl

def alongIso {A : Type} [SmallCategory A] (D : DGCat.{0})
    {f g : A ⥤ M.Obj} (i : f ≅ g) :
    along D f ≅ along D g :=
  Functor.isoWhiskerLeft _ ((Functor.whiskeringLeft _ _ _).mapIso i)

namespace Panel

variable (r : Curtain X K) (s : Curtain Y L)
    (F : Diag K (L ⤇ M))

/-- Plug the panel into a varying enhanced operation on M. -/
@[instance_reducible]
def plug (F : Diag K (L ⤇ M)) (D : DGCat.{0}) :
    Strict (M ⇉ D) (K ⤇ L ⤇ D) :=
  (F.pre _).comp (postFunctor L M D)

lemma plug_vert (D : DGCat.{0}) (x) :
    (vert (L ⤇ D) x).comp (plug F D) = (F.ob x).pre D := by
  unfold plug
  rw [pre_postFunctor, Family.vert_comp]


private lemma pre_obj (F : Diag K M) (E : Enh M D) :
    (F.pre D).obj E = E.comp F := rfl

lemma plug_obj (E : Enh M D) :
    (plug F D).h.obj E = (E.post L).comp F := by
  change (plug F D).obj E = _
  rw [plug, Strict.comp_obj, postFunctor_obj, pre_obj]

lemma view_plug_obj (E : Enh M D) :
    (view r s D).obj ((plug F D).h.obj E) = (view r s M).obj F ⋙ E.h := by
  rw [view_obj, view_obj, plug_obj, Curtain.view_comp, Curtain.survey_post]

lemma view_app {G G' : Diag K (L ⤇ D)} (u : G ⟶ G') (a) :
    ((view r s D).map u).app a =
      atV (atV u (r.vertex a.s)) (s.vertex a.x) := by
  unfold view
  rw [Functor.comp_map, Curtain.survey_app, Curtain.view_app]


private lemma atV_congr {G G' H H' : Diag L D} {u : G ⟶ G'} {v : H ⟶ H'}
    (p : G = H) (q : G' = H') (e : u ≍ v) (y) :
    atV u y ≍ atV v y := by
  subst p q
  cases eq_of_heq e
  rfl

lemma plug_map {E E' : Enh M D} (u : E ⟶ E') (x y) :
    atV (atV ((plug F D).h.map u) x) y ≍ atV u ((F.ob x).ob y) := by
  refine HEq.trans ?_ (heq_of_eq (atV_pre (F.ob x) u y))
  have p (E : Enh M D) :
      ((plug F D).h.obj E).ob x = ((F.ob x).pre D).h.obj E :=
    congrArg (fun F => Strict.obj F E) (plug_vert F D x)
  exact atV_congr (p _) (p _) (atV_heq x (plug_vert F D x) u) y

lemma view_plug (D : DGCat.{0}) :
    (plug F D).h ⋙ view r s D = along D ((view r s M).obj F) := by
  have p E : (view r s D).obj ((plug F D).h.obj E) =
      (along D ((view r s M).obj F)).obj E :=
    view_plug_obj r s F E
  refine CategoryTheory.Functor.hext p ?_
  intro E E' u
  rw [Functor.comp_map]
  refine heq_nat (p _) (p _) fun a => ?_
  rw [view_app, along_app]
  exact plug_map F u _ _

end Panel

/-- Isomorphic presentations of a row induce naturally isomorphic readings. -/
def preIso {G G' : Diag K M} (D : DGCat.{0}) (i : G ≅ G') :
    (G.pre D).h ≅ (G'.pre D).h :=
  NatIso.ofComponents
    (fun F => (F.post K).h.mapIso i)
    (fun u => (interchange u i.hom).symm)

end OAI.NumberTheory.Langlands.LatticeModifications.Rees
