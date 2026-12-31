module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Glide
public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Along
import OAI.NumberTheory.Langlands.QuotesUtil
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Moving prices in a relay; matching streaks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

set_option backward.isDefEq.lazyProjDelta false

open CategoryTheory DG Lab

namespace Relay

variable {ι κ : Type} {L : Lab ι} {M : Lab κ}
  {A : Scene L} {m : Seal.Mode} {W : Venue M} {p : Route ι κ}
  {P : (A.sec m).C ⟶ W.C}
  {v : ι → ℝ} {x : Score A m} {T : Streak W.C}
  (r : Relay A m W p P v x T)

abbrev src (_ : Relay A m W p P v x T) :=
  tide (A.sec m) v

abbrev dst (_ : Relay A m W p P v x T) (t : I) : Prices ι W.C :=
  tide W (p.vec v) t ∘ p

abbrev course (_ : Relay A m W p P v x T) : Ray (Enh (A.sec m).C W.C) :=
  T.toRay.after P.rep

lemma course_atRep :
    (r.course.atRep (A.gen m)).Tracks (x.post P.h) :=
  (T.toRay.after_atRep P.rep (A.gen m)).trans r.tracks.symm

lemma src_beat [SealLaw] : Beat L m r.src := by
  obtain ⟨_, b⟩ := r.source
  exact beat_tide b (r.ready.seated m) v

lemma dst_beat : Beat L m r.dst := by
  obtain ⟨_, b⟩ := r.target
  exact (beat_tide b r.seated _).comap r.enters

include r

lemma shows₀ :
    ∃ c, ∀ ⦃z⦄, z ∈ L.tube →
      P.Shows ((A.sec m).P.price z) (W.P.price (p z)) c := by
  obtain ⟨_, b⟩ := r.source
  obtain ⟨_, d⟩ := r.target
  obtain ⟨c, e⟩ := r.passport
  exact ⟨c, fun _ hz => (e.quotes (L.tube_subset_ctube hz)).shows b d hz (r.enters.maps hz)⟩


lemma shows :
    ∃ c, ∀ t ⦃z⦄, z ∈ L.tube → P.Shows (r.src t z) (r.dst t z) c := by
  obtain ⟨c, e⟩ := r.shows₀
  refine ⟨c, fun t z hz => ?_⟩
  simpa only [src, dst, tide, Function.comp_apply, glide_route] using e (z := glide v t z) (glide_tube.mpr hz)

lemma entry (t) : A.Entry m (r.dst t) (r.course.obj t) := by
  obtain ⟨_, e⟩ := r.shows₀
  obtain ⟨_, d⟩ := r.target
  have g : L.Access (A.sec m).P.price (W.P.price ∘ p) P.rep := Access.shows e
  exact g.comp (access_on (r.runs.access d t) p r.enters.maps)

lemma follow [SealLaw] {S} (b : Plays A m v x S) :
    (S.toRay.thenRun P.rep).Tracks r.course := by
  refine r.dst_beat.tracks r.ready r.tiny _ _ (fun t => ?_) r.entry ?_
  · obtain ⟨_, e⟩ := r.shows
    obtain ⟨_, d⟩ := r.source
    exact (b.1.access d t).comp (Access.shows (e t))
  · exact (S.toRay.thenRun_atRep P.rep (A.gen m)).trans
      ((b.2.map (Graph.Rep.postF P.h)).trans r.course_atRep.symm)

lemma pass_mark [SealLaw] {S u w} (b : Plays A m v x S)
    (e : S.Hits u) (f : T.Hits w) : u.BacksMap w P :=
  track_back e f P.rep (r.follow b)

lemma descend {t} {F}
    (e : Nonempty (P.rep.comp F ≅ r.course.obj t)) {z} (hz : z ∈ L.ctube) :
    (A.sec m).P.Quotes (A.sec m).P (DMap.mk F).obj z (glide v t z) 1 := by
  obtain ⟨c, h⟩ := r.passport
  apply (h.quotes (glide_ctube.mpr hz)).cancel_comp
  have e' : DMap.mk (P.rep.comp F) = DMap.mk ((T.obj t).comp P.rep) :=
    DMap.mk_eq.mpr e
  rw [DMap.mk_comp, DMap.mk_comp, DMap.mk_rep] at e'
  rw [e', glide_route, mul_comm]
  exact (h.quotes hz).comp ((Chart.Quotes.mk_iff _).mpr
    (runs_iff.mp r.runs t _ (h.safe.maps_closed hz)))

/-- It suffices to get a ray recording the instructions and lifting
each target snapshot (even without comparing ray maps in the target). -/
lemma land [SealLaw] (z : Nonempty (x.obj 0 ≅ A.gen m))
    (s : Ray (Enh (A.sec m).C (A.sec m).C))
    (k : (s.atRep (A.gen m)).Tracks x)
    (e : ∀ t, Nonempty (P.rep.comp (s.obj t) ≅ r.course.obj t)) :
    ∃ S, Plays A m v x S := by
  have b : Nonempty (s.obj 0 ≅ (A.sec m).C.eta) := by
    obtain ⟨_, d⟩ := r.source
    obtain ⟨k⟩ := k
    refine DMap.mk_eq.mp (r.ready.unique (r.ready.seated m)
      (r := 1) ⟨⟨?_⟩, fun w hw => ?_⟩ (Scene.At.refl A m))
    · exact (A.gen m).postIso (DMap.hMk _) ≪≫ k.app 0 ≪≫ z.some
    · have q := r.descend (e 0) (L.tube_subset_ctube hw)
      rw [glide_zero] at q
      exact q.shows d d hw hw
  exact ⟨⟨s, b⟩, runs_iff.mpr (fun t _ hz =>
    (Chart.Quotes.mk_iff _).mp (r.descend (e t) hz)), k⟩

end Relay
end OAI.NumberTheory.Langlands.LatticeModifications.Chord
