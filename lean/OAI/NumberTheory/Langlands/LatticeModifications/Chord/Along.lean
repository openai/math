module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Streak
public import OAI.NumberTheory.Langlands.DG.PostH

/-!
# Pre- and post-composition along rays
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

set_option backward.isDefEq.lazyProjDelta false

open CategoryTheory DG Collapse

variable {G : Graph} {C D E : DGCat.{0}}

def twice (x : G.Rep C.Obj) (M : Enh C D) (N : Enh D E) :
    x.post (N.comp M).h ≅ (x.post M.h).post N.h :=
  Graph.Rep.isoMk (fun _ => Iso.refl _) (fun e => by
    exact (Category.comp_id _).trans ((N.comp_h_map M (x.map e)).trans (Category.id_comp _).symm))

namespace Ray

/-- Observe a ray on a graph of test objects. -/
def atRep (s : Ray (Enh C D)) (x : G.Rep C.Obj) : Ray (G.Rep D.Obj) :=
  s.map (underlying C D ⋙ x.postMap)

def after (s : Ray (Enh D E)) (M : Enh C D) : Ray (Enh C E) :=
  s.map (M.pre E).h

def thenRun (s : Ray (Enh C D)) (N : Enh D E) : Ray (Enh C E) :=
  s.map (N.post C.bar).h

lemma after_atRep (s : Ray (Enh D E)) (M : Enh C D) (x : G.Rep C.Obj) :
    ((s.after M).atRep x).Tracks (s.atRep (x.post M.h)) := by
  refine ⟨⟨fun t => twice x M (s.obj t), fun a => Graph.Rep.hom_ext fun i => ?_⟩⟩
  exact (Category.comp_id _).trans ((atV_pre M (s.seg a) (x.obj i)).trans (Category.id_comp _).symm)

lemma thenRun_atRep (s : Ray (Enh C D)) (N : Enh D E) (x : G.Rep C.Obj) :
    ((s.thenRun N).atRep x).Tracks ((s.atRep x).post N.h) := by
  refine ⟨⟨fun t => twice x (s.obj t) N, fun a => Graph.Rep.hom_ext fun i => ?_⟩⟩
  exact (Category.comp_id _).trans
    ((atV_post_enh N (s.seg a) (x.obj i)).trans (Category.id_comp _).symm)

lemma atRep_iso (s : Ray (Enh C D)) {x y : G.Rep C.Obj} (i : x ≅ y) :
    (s.atRep x).Tracks (s.atRep y) := by
  refine ⟨⟨fun t => Graph.Rep.isoPost i (s.obj t).h,
    fun a => Graph.Rep.hom_ext (fun j => ?_)⟩⟩
  exact (atV_nat (s.seg a) (i.hom.app j)).symm

end Ray

section
variable {A B : Type*} [Category* A] [Category* B] {x y z w a b : A}

/-- Arrow isomorphism. -/
def Replay (f : x ⟶ y) (g : z ⟶ w) : Prop :=
  ∃ i : x ≅ z, ∃ j : y ≅ w, f ≫ j.hom = i.hom ≫ g

namespace Replay

variable {f : x ⟶ y} {g : z ⟶ w} {h : a ⟶ b}

lemma refl : Replay f f := ⟨.refl _, .refl _, by simp⟩

lemma symm : Replay f g → Replay g f := by
  rintro ⟨i, j, u⟩
  refine ⟨i.symm, j.symm, ?_⟩
  rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← u]
  simp

lemma trans : Replay f g → Replay g h → Replay f h := by
  rintro ⟨i, j, u⟩ ⟨k, l, v⟩
  exact ⟨i ≪≫ k, j ≪≫ l, by
    rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, u, Category.assoc, v, Category.assoc]⟩

lemma map (r : Replay f g) (F : A ⥤ B) : Replay (F.map f) (F.map g) := by
  obtain ⟨i, j, u⟩ := r
  refine ⟨F.mapIso i, F.mapIso j, ?_⟩
  rw [Functor.mapIso_hom, Functor.mapIso_hom, ← F.map_comp, u, F.map_comp]

lemma backs {x y : D.Obj} {f : x ⟶ y} {w : Mark D}
    (r : Replay f (w.arrow x)) :
    ∃ i : y ≅ w.obj x, f ≫ i.hom = w.arrow x := by
  obtain ⟨i, j, u⟩ := r
  refine ⟨j ≪≫ (w.h.mapIso i).symm, ?_⟩
  rw [Iso.trans_hom, ← Category.assoc, u, w.naturality, Iso.symm_hom]
  change (_ ≫ (w.h.mapIso i).hom) ≫ _ = _
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Replay
end

lemma Ray.Tracks.replay {A : Type*} [Category* A] {s t : Ray A}
    (e : s.Tracks t) (a : Seg) : Replay (s.seg a) (t.seg a) := by
  obtain ⟨e⟩ := e
  exact ⟨_, _, e.nat a⟩

lemma Streak.Hits.replay {S : Streak C} {u : Mark C}
    (e : S.Hits u) (x) : Replay (u.arrow x) (atV (S.seg all) x) := by
  obtain ⟨i, j, f⟩ := e x
  exact ⟨i, j.symm, by simp [f]⟩

lemma Ray.Tracks.replay_atV {K : Shape} {s t : Ray (Diag K D)}
    (e : s.Tracks t) (a : Seg) (x) :
    Replay (atV (s.seg a) x) (atV (t.seg a) x) :=
  (e.replay a).map (vert D x).h

lemma atV_after (s : Ray (Enh D E)) (M : Enh C D) (a) (x) :
    atV ((s.after M).seg a) x = atV (s.seg a) (M.h.obj x) :=
  atV_pre M (s.seg a) x

lemma atV_thenRun (s : Ray (Enh C D)) (M : Enh D E) (a) (x) :
    atV ((s.thenRun M).seg a) x = M.h.map (atV (s.seg a) x) :=
  atV_post_enh M (s.seg a) x

lemma Replay.congr {A : Type*} [Category* A] {x y z w : A}
    {f f' : x ⟶ y} {g g' : z ⟶ w} (r : Replay f g)
    (a : f = f') (b : g = g') : Replay f' g' := by rwa [← a, ← b]

/-- Two rays of streaks track via an enhancement, hence their markings
match via that enhancement. -/
lemma track_back {S : Streak C} {T : Streak D} {u w}
    (e : S.Hits u) (f : T.Hits w) (M : Enh C D)
    (t : (S.toRay.thenRun M).Tracks (T.toRay.after M)) :
    u.Backs w M.h := by
  intro x
  apply Replay.backs
  refine ((e.replay x).map M.h).trans (Replay.trans ?_ (f.replay (M.h.obj x)).symm)
  exact (t.replay_atV all x).congr (atV_thenRun S.toRay M all x) (atV_after T.toRay M all x)

end OAI.NumberTheory.Langlands.LatticeModifications.Chord
