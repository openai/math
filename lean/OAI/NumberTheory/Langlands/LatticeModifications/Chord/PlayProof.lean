module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Play
import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Clutch
import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Razor
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Sweep laws

ArcPlay. Supply the stagehands by lifting to
enhanced streaks on a chord shape (matching included).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

set_option backward.isDefEq.lazyProjDelta false

open CategoryTheory DG Lab

private lemma shine {ι : Type} {L : Lab ι} {A : Scene L} {m} {D : DGCat.{0}} [Stable D]
    {q : I → Prices ι D} {F : Enh (A.sec m).C (shape ⤇ D)}
    (h : Pace A m q F) (i : A.base.I) {c} {X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z}
    (w : (A.seal m).S.Tri f g)
    (u : ((A.seal m).price i).High c X)
    (d : ((A.seal m).price i).Low c Z) :
    Sharp q i.val c (F.h.map f) := by
  intro t
  rw [← show _ = (A.seal m).price i from A.price_eq m i.2] at u d
  exact ⟨(h t).high i.2 u, _, _, (vert D (K := shape) t).exact (F.exact w),
    (h t).low i.2 d⟩

namespace Relay

variable {ι κ : Type} {L : Lab ι} {M : Lab κ}
  {A : Scene L} {m : Seal.Mode} {W : Venue M} {p : Route ι κ}
  {P : (A.sec m).C ⟶ W.C}
  {v : ι → ℝ} {x : Score A m} {T : Streak W.C}
  (r : Relay A m W p P v x T)

private lemma bound (i : A.base.I) (t) :
    ((A.seal m).price i).MapBounded (r.dst t i.val) (frame t r.top).h := by
  rw [← show _ = (A.seal m).price i from A.price_eq m i.2]
  exact (r.pace t).bounded i.2

private lemma sustain [SealLaw] :
    (A.seal m).Ready m (P.rep.post shape) r.top := by
  have b := r.src_beat
  have d := r.dst_beat
  obtain ⟨_, e⟩ := r.shows
  exact {
    conservative := reflect_post (K := shape) P.rep (e 0 (Lab.base_mem L)).reflectsIsomorphisms
    echo := Pace.echo d r.pace
    cuts i _ _ _ _ _ _ w u v _ iso :=
      Sharp.lift (fun t => e t i.2) b d i.2 (shine r.pace i w u v) iso
    up allow i _ s _ iso := clutch_up (K := shape)
      (fun t => (b.clear t i.2).direct allow) (fun t => (d.clear t i.2).direct allow)
      (r.bound i) (fun t => e t i.2) s iso
    down allow i _ s _ iso := clutch_down (K := shape)
      (fun t => (b.clear t i.2).inverse allow) (fun t => (d.clear t i.2).inverse allow)
      (r.bound i) (fun t => e t i.2) s iso
  }

end Relay

theorem play_of_seal [SealLaw] : PlayLaw where
  staff _ _ _ _ _ :=
    { stage := fun r => r.by_ready r.sustain
      backs := fun r => r.pass_mark }

end OAI.NumberTheory.Langlands.LatticeModifications.Chord
