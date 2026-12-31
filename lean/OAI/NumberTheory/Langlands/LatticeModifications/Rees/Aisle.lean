module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Positive

/-!
# Binary positive realization

An Aisle codes a second diagram shape K with a family of positive observation
domains, indexed by the first variable (a seed). Its Packs are enhanced
operations on seed complexes producing enhanced diagrams over K.
Its glance is a "positive diagram", defined on the partial product of seeds
and observation domains.

Here we characterize glance and recover a Pack from its glance under
observable negative orthogonality. Recovery first folds at each seed, then
uses free stable extension.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees

open DG _root_.CategoryTheory Limits

variable {S X : Type} [SmallCategory S] [Preadditive S]
    [SmallCategory X] [Preadditive X]
    {D C : DGCat.{0}}

lemma QuietFF.comp {A B P : Type} [SmallCategory A] [SmallCategory B] [SmallCategory P]
    {L : B ⥤ P ⥤ D.Obj} (h : QuietFF L) (F : A ⥤ B)
    (k : ∀ ⦃x y⦄, Quiet (L.obj (F.obj x)) (L.obj (F.obj y)) →
      Function.Bijective (F.map (X := x) (Y := y))) : QuietFF (F ⋙ L) :=
  fun _ _ n =>
    (h (show Quiet (L.obj _) (L.obj _) from n)).comp (k n)

namespace Pad

section

variable {A : Type} [SmallCategory A] [Preadditive A] {d : S → X → Prop}

/-- Additivity in each variable for positive data. -/
structure Bi (f : Pad d ⥤ A) : Prop where
  row (s) : (Pad.row d s ⋙ f).Additive
  col (x) : (Pad.col d x ⋙ f).Additive

lemma Bi.of_iso {f g : Pad d ⥤ A} (m : Bi f) (i : f ≅ g) : Bi g := by
  have := m.row
  have := m.col
  exact ⟨fun _ => Functor.additive_of_iso (Functor.isoWhiskerLeft _ i),
    fun _ => Functor.additive_of_iso (Functor.isoWhiskerLeft _ i)⟩

lemma Bi.zero_of_s {f : Pad d ⥤ A} (m : Bi f) {a b : Pad d} (u : a ⟶ b)
    (h : u.s = 0) : f.map u = 0 := by
  let v : a ⟶ a := ⟨0, 𝟙 _⟩
  have : f.map v = 0 := by
    let := m.col a.x
    let t : FullDom (fun s => d s a.x) := ⟨a.s,a.ok⟩
    exact (Pad.col d a.x ⋙ f).map_zero (X := t) (Y := t)
  have hv : v ≫ u = u :=
    hom_ext ((zero_comp).trans h.symm) (Category.id_comp _)
  rw [← hv, Functor.map_comp, this, zero_comp]

lemma Bi.clean {f : Pad d ⥤ A} (m : Bi f) (w : Wide d) : Clean f := by
  intro _ _ u h
  apply m.zero_of_s u
  by_contra hn
  exact h (w _ hn)

end
end Pad

variable [Linear ℚ S]

lemma atGens_app {F G : Enh (cpx S) D} (g : F ⟶ G) (s) :
    ((atGens D).map g).app s = atV g ((cpx.ι S).obj s) :=
  rfl

omit [Preadditive S] [Linear ℚ S] in
lemma Curtain.survey_app {K : Shape} (c : Curtain X K) {d : S → X → Prop}
    {F G : S ⥤ Diag K D} (g : F ⟶ G) (a : Pad d) :
    ((c.survey d D).map g).app a =
      atV (g.app a.s) (c.vertex a.x) :=
  c.view_app _ _

namespace Aisle

variable (r : Aisle S)

/-- Positive pair data are realizable through an Aisle Pack. -/
def Possible (f : Pad r.d ⥤ D.Obj) : Prop :=
  ∃ F, Nonempty ((r.glance D).obj F ≅ f)

lemma glance_obj (F : r.Pack D) :
    (r.glance D).obj F = (r.curtain.survey _ _).obj ((atGens _).obj F) := by
  unfold glance
  rw [Functor.comp_obj]

lemma glance_row (F : r.Pack D) (s : S) :
    Pad.row r.d s ⋙ (r.glance D).obj F =
      (r.curtain.on (r.d s) D).obj (F.ob ((cpx.ι S).obj s)) := by
  rw [glance_obj]
  exact r.curtain.survey_row r.d ((atGens _).obj F) s

lemma glance_step (F : r.Pack D) {a b} (u : a ⟶ b) :
    ((r.glance D).obj F).map u =
      atV (F.h.map ((cpx.ι S).map u.s)) (r.curtain.vertex a.x) ≫
        ((r.curtain.view D).obj (F.ob ((cpx.ι S).obj b.s))).map u.x :=
  r.curtain.survey_step ((atGens _).obj F) u

lemma glance_app {F G : r.Pack D} (g : F ⟶ G) (a) :
    ((r.glance D).map g).app a =
      atV (atV g ((cpx.ι S).obj a.s)) (r.curtain.vertex a.x) :=
  r.curtain.view_app (atV g _) _

lemma glance_post (F : r.Pack D) (e : Enh D C) :
    (r.glance C).obj ((e.post r.K).comp F) = (r.glance D).obj F ⋙ e.h := by
  rw [glance_obj, glance_obj, atGens_post, Curtain.survey_post]

variable {r}

omit [Linear ℚ S] in
lemma Valid.room (v : r.Valid) : r.curtain.Room r.d := v.2

namespace Possible

variable {f g : Pad r.d ⥤ D.Obj}

lemma of_iso (p : r.Possible f) (i : f ≅ g) : r.Possible g := by
  obtain ⟨F,⟨j⟩⟩ := p
  exact ⟨F,⟨j ≪≫ i⟩⟩

lemma row (p : r.Possible f) (s : S) :
    r.curtain.Possible (r.d s) (Pad.row r.d s ⋙ f) := by
  obtain ⟨F,⟨j⟩⟩ := p
  exact ⟨_, ⟨(eqToIso (r.glance_row F s)).symm ≪≫
    Functor.isoWhiskerLeft _ j⟩⟩

lemma bi (p : r.Possible f) : Pad.Bi f where
  row s := (p.row s).additive
  col x := by
    obtain ⟨F,⟨j⟩⟩ := p
    let : ((atGens _).obj F).Additive := by
      change (cpx.ι _ ⋙ F.h).Additive
      infer_instance
    let : (Pad.col _ x ⋙ (r.glance _).obj F).Additive :=
      r.curtain.col_additive _ x
    exact Functor.additive_of_iso (Functor.isoWhiskerLeft _ j)

lemma post (p : r.Possible f) (e : Enh D C) : r.Possible (f ⋙ e.h) := by
  obtain ⟨F,⟨j⟩⟩ := p
  exact ⟨_, ⟨eqToIso (r.glance_post F e) ≪≫ Functor.isoWhiskerRight j _⟩⟩

end Possible

variable [MoritaLaw] [Stable D]

namespace Valid

variable (v : r.Valid)
include v

lemma quietFF : QuietFF (r.glance D) := by
  exact v.room.quietFF.comp (atGens _) fun _ _ q => atGens_quietFF (v.room.quiet q)

lemma noNeg {F G : r.Pack D} (q : Quiet ((r.glance D).obj F) ((r.glance D).obj G)) :
    (cpx S ⇉ r.K ⤇ D).NoNeg F G := by
  rw [glance_obj, glance_obj] at q
  have k := v.room.quiet q
  exact (cpx.control (r.K ⤇ D)).noNeg (F := F) (G := G) k

lemma possible {f : Pad r.d ⥤ D.Obj}
    (m : Pad.Bi f) (q : Quiet f f)
    (p : ∀ s, r.curtain.Possible (r.d s) (Pad.row r.d s ⋙ f)) :
    r.Possible f := by
  obtain ⟨g,⟨i⟩⟩ := v.room.fold q (m.clean v.1) p
  have n := q.of_iso i.symm i.symm
  let := v.room.additive n (m.of_iso i.symm).col
  obtain ⟨F,h⟩ := cpx.enhance g (v.room.quiet n)
  refine ⟨F, ⟨?_⟩⟩
  change (atGens _).obj F = g at h
  rw [glance_obj]
  exact (r.curtain.survey _ _).mapIso (eqToIso h) ≪≫ i

/-- Packs can be recognized after postcomposition. -/
lemma of_detect [Stable C] {f : Pad r.d ⥤ D.Obj} (m : Pad.Bi f) (q : Quiet f f)
    {I : Type} (e : I → Enh D C)
    (detect : ∀ U, (∀ i, IsZero ((e i).ob U)) → IsZero U)
    (qui : ∀ i, Quiet (f ⋙ (e i).h) (f ⋙ (e i).h))
    (ps : ∀ i, r.Possible (f ⋙ (e i).h)) : r.Possible f := by
  refine v.possible m q fun s =>
    (v.room.resolves s).of_detect (m.row s) (fun _ _ => q _ _) e detect ?_ ?_
  · exact fun i _ _ => qui i _ _
  · exact fun i => (ps i).row _

end Valid

end Aisle

end OAI.NumberTheory.Langlands.LatticeModifications.Rees
