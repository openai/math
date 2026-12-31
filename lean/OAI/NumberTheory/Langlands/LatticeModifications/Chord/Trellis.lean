module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Relay.Drift
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

/-!
# Seed instructions lift as coherent diagrams
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

set_option backward.isDefEq.lazyProjDelta false

open CategoryTheory DG Lab


variable {C D : DGCat.{0}} {G : Graph}

lemma hear_post (F : Enh C D) (k : G.Rep (Diag shape C)) :
    ((hearGraph G D).obj (k.post (F.post shape).h)).Tracks
      (((hearGraph G C).obj k).post F.h) := by
  refine ⟨⟨fun t => Graph.Rep.isoMk (fun _ => Iso.refl _) (fun e => ?_),
    fun a => Graph.Rep.hom_ext (fun i => ?_)⟩⟩
  · exact (Category.comp_id _).trans
      ((atV_post_enh F (k.map e) t).trans (Category.id_comp _).symm)
  · exact (Category.comp_id _).trans
      ((F.comp_arm (k.obj i) (edge_arrow a)).trans (Category.id_comp _).symm)

lemma layer_post {K L : Shape} (F : Enh C D)
    (k : Diag L (K ⤇ C)) (t : K.Obj) :
    ((vert D t).post L).obj ((F.post K).comp k) =
      F.comp (((vert C t).post L).obj k) := by
  rw [Strict.post_comp, F.vert_post, DGCat.Obj.comp_assoc, Strict.enh_comp]

namespace Relay

variable {ι κ : Type} {L : Lab ι} {M : Lab κ}
  {A : Scene L} {m : Seal.Mode} {W : Venue M} {p : Route ι κ}
  {P : (A.sec m).C ⟶ W.C}
  {v : ι → ℝ} {x : Score A m} {T : Streak W.C}
  (r : Relay A m W p P v x T)

lemma keeps {y} (h : (r.course.atRep (A.gen m)).Tracks y) (i) :
    Keeps A m r.dst i (fun t => (y.obj t).obj i) := by
  obtain ⟨j⟩ := h
  intro t z hz _ _ a
  let e := Graph.Rep.isoAt (j.app t) i
  exact ⟨(r.dst t z).high_iso ((r.entry t).high hz a.1) e,
    (r.dst t z).low_iso ((r.entry t).low hz a.2) e⟩

lemma srcKeeps (i) : Keeps A m r.src i (fun t => (x.obj t).obj i) := by
  intro t z hz _ _ a
  obtain ⟨_, s⟩ := r.shows
  obtain ⟨b, c⟩ := r.keeps r.course_atRep i t hz a
  exact ⟨(s t hz).high_iff.mp b, (s t hz).low_iff.mp c⟩

/-- The target ray seen vertically. -/
def top : Enh (A.sec m).C (shape ⤇ W.C) :=
  (twist _ _ _).obj r.course.diagram

lemma image (t) : frame t r.top = r.course.obj t :=
  twist_row r.course.diagram t

lemma pace : Pace A m r.dst r.top := by
  intro t
  rw [r.image]
  exact r.entry t

lemma top_hear : (r.course.atRep (A.gen m)).Tracks ((scorebook _ _ _).obj r.top) := by
  have h : ((listen _ _ _).obj r.course.diagram).Tracks ((scorebook _ _ _).obj r.top) :=
    Ray.tracks_iff.mpr ⟨listenIso.some.app _⟩
  rw [listen, Functor.comp_obj, hear_diagram] at h
  exact h

lemma piano (k : A.seed.Rep (Diag shape W.C))
    (h : (r.course.atRep (A.gen m)).Tracks ((hearGraph _ _).obj k)) :
    Nonempty (k ≅ (logbook _ _ _).obj r.top) := by
  let k' := (logbook _ _ _).obj r.top
  have h' : (r.course.atRep (A.gen m)).Tracks ((hearGraph _ _).obj k') := r.top_hear
  have d (a b : A.seed.Rep (Diag shape W.C))
      (u : (r.course.atRep (A.gen m)).Tracks ((hearGraph _ _).obj a))
      (v : (r.course.atRep (A.gen m)).Tracks ((hearGraph _ _).obj b)) :
      Double (hearGraph _ _) a b :=
    hearGraph_double (fun i j =>
      r.dst_beat.keeps r.tiny (r.keeps u i) (r.keeps v j))
  obtain ⟨i⟩ := Ray.tracks_iff.mp (h.symm.trans h')
  obtain ⟨j, -⟩ := Double.liftIso (d k k h h) (d k k' h h')
    (d k' k h' h) (d k' k' h' h') i
  exact ⟨j⟩

lemma sheet [SealLaw] :
    ∃ k, ((hearGraph _ (A.sec m).C).obj k).Tracks x ∧
      Nonempty (k.post (P.rep.post shape).h ≅ (logbook _ _ _).obj r.top) := by
  obtain ⟨k, -, h⟩ := hearGraph_lift x (fun i j =>
    r.src_beat.keeps r.tiny (r.srcKeeps i) (r.srcKeeps j))
  exact ⟨k, h, r.piano _ (r.course_atRep.trans
    ((h.symm.map (Graph.Rep.postF P.h)).trans (hear_post P.rep k).symm))⟩

lemma by_ready [SealLaw] (h : (A.seal m).Ready m (P.rep.post shape) r.top)
    (z : Nonempty (x.obj 0 ≅ A.gen m)) :
    ∃ S, Plays A m v x S := by
  obtain ⟨k, a, b⟩ := r.sheet
  obtain ⟨H, ⟨e⟩, ⟨i⟩⟩ := lift_logbook r.ready h k b
  obtain ⟨y, rfl⟩ := twist_lift H
  refine r.land z ((hear _).obj y) (Ray.Tracks.trans ?_ a) (fun t => ?_)
  · exact Ray.tracks_iff.mpr ⟨listenIso.some.app y ≪≫ (hearGraph _ _).mapIso i⟩
  · change Nonempty (P.rep.comp (y.ob t) ≅ _)
    rw [← twist_row y t, ← layer_post, ← r.image t]
    exact ⟨((vert W.C t).post _).h.mapIso e⟩

end Relay
end OAI.NumberTheory.Langlands.LatticeModifications.Chord
