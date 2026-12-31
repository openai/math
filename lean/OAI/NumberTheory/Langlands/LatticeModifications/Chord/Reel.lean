module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Side
public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Along
public import OAI.NumberTheory.Langlands.DG.DMap.DMapDiag
import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Trellis

/-!
# Packaging a ray vertically
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

set_option backward.isDefEq.lazyProjDelta false

open CategoryTheory DG

variable {C D E : DGCat.{0}} {G : Graph}

/-- A morphism to the chord category presenting a horizontal ray. -/
structure Reel (s : Ray (Enh C D)) (F : C ⟶ (shape ⤇ D)) : Prop where
  shot (t : I) : F ≫ (vert D t).arr = DMap.mk (s.obj t)
  hear {G : Graph} (x : G.Rep C.Obj) :
    ((hearGraph G D).obj (x.post F.h)).Tracks (s.atRep x)

lemma reel_twist (a : Diag shape (C ⇉ D)) :
    Reel ((hear _).obj a) (DMap.mk ((twist _ _ _).obj a)) where
  shot t := by
    rw [Strict.arr, ← DMap.mk_comp, Strict.enh_comp, twist_row]
    rfl
  hear x := Ray.tracks_iff.mpr ⟨
    (hearGraph _ _).mapIso (x.postIso (DMap.hMk _)) ≪≫
      (((Scout.on x).swapIso D).some.app a).symm⟩

lemma Ray.reel (s : Ray (Enh C D)) : ∃ F, Reel s F := by
  rw [← hear_diagram s]
  exact ⟨_, reel_twist s.diagram⟩

lemma horizontal (F : C ⟶ (shape ⤇ D)) : ∃ s, Reel s F := by
  obtain ⟨a, e⟩ := twist_lift F.rep
  rw [← DMap.mk_rep F, ← e]
  exact ⟨_, reel_twist a⟩

namespace Reel

variable {s : Ray (Enh C D)} {F : C ⟶ (shape ⤇ D)}

lemma streak (F : C ⟶ (shape ⤇ C)) (e : F ≫ (vert C (K := shape) (0 : I)).arr = 𝟙 _) :
    ∃ S : Streak C, Reel S.toRay F := by
  obtain ⟨s, f⟩ := horizontal F
  exact ⟨⟨s, DMap.mk_eq.mp ((f.shot 0).symm.trans e)⟩, f⟩

lemma listen_past (h : Reel s F) (P : E ⟶ C) (x : G.Rep E.Obj) :
    ((hearGraph _ _).obj (x.post (P ≫ F).h)).Tracks (s.atRep (x.post P.h)) :=
  Ray.Tracks.trans (Ray.tracks_iff.mpr ⟨
    (hearGraph _ _).mapIso (x.postIso (DMap.hComp P F))⟩)
    (h.hear (x.post P.h))

lemma listen_future (h : Reel s F) (P : D ⟶ E) (x : G.Rep C.Obj) :
    ((hearGraph _ _).obj (x.post (F ≫ P.diag shape).h)).Tracks ((s.atRep x).post P.h) := by
  refine Ray.Tracks.trans ?_ ((hear_post P.rep (x.post F.h)).trans
    ((h.hear x).map (Graph.Rep.postF P.h)))
  exact Ray.tracks_iff.mpr ⟨(hearGraph _ _).mapIso
    (x.postIso (DMap.hComp F (P.diag shape)) ≪≫
      (x.post F.h).postIso (DMap.hMk (P.rep.post shape)))⟩

lemma tracks {S : Streak C} {F : C ⟶ (shape ⤇ C)} (h : Reel S.toRay F)
    {T : Streak D} {H : D ⟶ (shape ⤇ D)} (k : Reel T.toRay H)
    (P : C ⟶ D) (e : F ≫ P.diag shape = P ≫ H) (x : G.Rep C.Obj) :
    ((S.on x).post P.h).Tracks (T.on (x.post P.h)) :=
  (h.listen_future P x).symm.trans (by rw [e]; exact k.listen_past P x)

lemma backs {S : Streak C} {F : C ⟶ (shape ⤇ C)} (h : Reel S.toRay F)
    {T : Streak D} {H : D ⟶ (shape ⤇ D)} (k : Reel T.toRay H)
    (P : C ⟶ D) (e : F ≫ P.diag shape = P ≫ H) :
    S.mark.BacksMap T.mark P := by
  intro x
  apply Replay.backs
  refine ((S.hits.replay x).map P.h).trans
    (Replay.trans ?_ (T.hits.replay (P.obj x)).symm)
  let pt : Graph := ⟨Unit, fun _ _ => Empty⟩
  let r : pt.Rep C.Obj := ⟨fun _ => x, fun e => Empty.elim e⟩
  exact ((h.tracks k P e r).replay all).map (Graph.Rep.atObj (G := pt) ())

abbrev initial (C : DGCat.{0}) :=
  (vert C (K := shape) (0 : I)).arr

lemma start {S : Streak C} {F : C ⟶ (shape ⤇ C)} (h : Reel S.toRay F) :
    F ≫ initial C = 𝟙 C :=
  (h.shot 0).trans (DMap.mk_eq.mpr S.base)

end Reel
end OAI.NumberTheory.Langlands.LatticeModifications.Chord
