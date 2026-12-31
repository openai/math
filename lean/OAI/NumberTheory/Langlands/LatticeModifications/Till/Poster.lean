module

public import OAI.NumberTheory.Langlands.LatticeModifications.Till.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Thrust
import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Score
import OAI.NumberTheory.Langlands.QuotesUtil
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Playing a full room
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG _root_.CategoryTheory

namespace Till

open Lab Chord

variable {σ : Type} {L : Lab σ} {d : Direction L} {T : Till d}

/-- Marking criterion depending only on the generator **objects**. -/
def Spinning (T : Till d) {J : Type} (x : J → T.home.C.Obj) : Prop :=
  ∀ e, ∃ S, Runs T.home S (d.desk.v e) ∧ S.Hits (T.mark e) ∧
    ∀ t i, ∃ j, Nonempty (x j ≅ (S.obj t).ob (x i))

theorem spinning
    {Q : Graph} {D : Type} [AddCommGroup D] {eff : D → Prop}
    {x : (Q.box (PIT.relief eff)).Rep T.home.C.Obj}
    {u : d.desk.E → Tilt eff}
    (drive : ∀ e, Drives T.home (u e) x (d.desk.v e) (T.mark e)) :
    T.Spinning x.obj := by
  intro e
  obtain ⟨S,r,⟨g⟩,h⟩ := drive e
  exact ⟨S,r,h,fun t i => ⟨_,⟨(Graph.Rep.isoAt (g.app t) i).symm⟩⟩⟩

variable [SealLaw]
    {G : Graph} {x : G.Rep T.home.C.Obj}
    (all : ∀ i j, Function.Surjective (fun e : G.edge i j => x.map e))
    {m : Seal.Mode} (w : (T.room x).Ready)
include all w

private theorem full (i j) :
    Function.Surjective (((T.room x).see m).h.map
      (X := ((T.room x).gen m).obj i) (Y := ((T.room x).gen m).obj j)) := by
  intro f
  let b := (w.see m).gen.some
  let u := Graph.Rep.isoAt b
  obtain ⟨e,h⟩ := all i j ((u i).inv ≫ f ≫ (u j).hom)
  refine ⟨((T.room x).gen m).map e, (cancel_mono (u j).hom).mp ?_⟩
  refine (b.hom.naturality e).trans ?_
  exact (u i).eq_inv_comp.mp h

theorem Spinning.showcase [PlayLaw] (spin : T.Spinning x.obj)
    {n} (v : T.Ready n) (tiny : (T.room x).Tiny m) :
    T.Showcase ((T.room x).sec m) ((T.room x).see m) := by
  let S := T.room x
  have b : (S.sec m).P.Bench n :=
    v.bench.pull (fun h => w.display m h) (fun _ => rfl)
  have a := w.see m
  have leg := Venue.Leg.of_shows (Venue.staffed b) (Venue.staffed v.bench) a.shows
  refine ⟨Venue.staffed b, subset_rfl, leg, ?_⟩
  intro e
  obtain ⟨streak,runs,k,c⟩ := spin e
  let u := Graph.Rep.isoAt a.gen.some
  obtain ⟨y,t,z⟩ := streak.score (S.gen m)
    (fun i j => ⟨tiny.faithful a.shows i j,full all w i j⟩) (fun t i => by
      obtain ⟨j,h⟩ := c t i
      exact ⟨j,⟨u j ≪≫ h.some ≪≫ (streak.obj t).h.mapIso (u i).symm⟩⟩)
  have enters := Route.enters_id d.cone
  have relay : Relay S m T.home (.id _) (S.see m) (d.desk.v e) y streak :=
    ⟨inferInstance, inferInstance, enters, ⟨1,enters.toSafe,fun hz => leg hz⟩, w,
      tiny, fun _ hz => m.complete (w hz), ⟨_,b⟩, ⟨_,v.bench⟩, runs, t⟩
  obtain ⟨s,p⟩ := relay.stage ⟨eqToIso z⟩
  exact ⟨s.mark,relay.backs p s.hits k⟩

end Till
end OAI.NumberTheory.Langlands.LatticeModifications
