module

public import OAI.NumberTheory.Langlands.LatticeModifications.Till.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Thrust
import OAI.NumberTheory.Langlands.QuotesUtil
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Showing a full cone till on sections
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG _root_.CategoryTheory Lab

namespace Till

variable [SealLaw]
    {σ : Type} {L : Lab σ} {d : Direction L} {T : Till d} {n}

theorem room_showcase [Chord.PlayLaw] (v : T.Ready n)
    {Q : Graph} {D : Type} [AddCommGroup D] {eff : D → Prop}
    {x : (Q.box (PIT.relief eff)).Rep T.home.C.Obj}
    {m} (w : (T.room x).Ready) (tiny : (T.room x).Tiny m)
    {u : d.desk.E → Chord.Tilt eff}
    (drive : ∀ e, Chord.Drives T.home (u e) x (d.desk.v e) (T.mark e)) :
    T.Showcase ((T.room x).sec m) ((T.room x).see m) := by
  let S := T.room x
  have b : (S.sec m).P.Bench n :=
    v.bench.pull (fun h => w.display m h) (fun _ => rfl)
  have j := w.see m
  have leg := Venue.Leg.of_shows (Venue.staffed b) (Venue.staffed v.bench) j.shows
  refine ⟨Venue.staffed b, subset_rfl, leg, ?_⟩
  intro e
  obtain ⟨streak,runs,path,k⟩ := (drive e).of_iso j.gen.some
  -- As in `Spark.thrust`, first get back the seed ray.
  have g : (u e).Steady (Q := Q) (S.gen m) :=
    .of_post _ (tiny.faithful j.shows) path.steady
  have enters := Route.enters_id d.cone
  have relay : Chord.Relay S m T.home (.id _) (S.see m)
      (d.desk.v e) g.ray streak :=
    ⟨inferInstance, inferInstance, enters, ⟨1,enters.toSafe,fun hz => leg hz⟩, w,
      tiny, fun _ hz => m.complete (w hz), ⟨_,b⟩, ⟨_,v.bench⟩, runs,
      (g.coaches.post _).tracks path⟩
  obtain ⟨s,p⟩ := relay.stage (u e).base
  exact ⟨s.mark,relay.backs p s.hits k⟩

end Till
end OAI.NumberTheory.Langlands.LatticeModifications
