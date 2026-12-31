module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Scores
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Cabinet

/-!
# Realization of test grid as a ride
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches

open _root_.CategoryTheory DG

open scoped Ac

open Probe Stem Month Functor DGCat

variable {ι : Type} {d : ι → ℕ} {s : Set (ι → ℚ)}

-- For elaboration performance at definitional equalities through stacked diagrams.

set_option backward.isDefEq.lazyProjDelta false


local instance (A B : DGCat.{0}) : (underlying A B).Additive where
  map_add {X Y f g} := by
    ext x
    exact (vert (K := A.bar) B x).h.map_add (f := f) (g := g)

private lemma play_dial {A B : DGCat.{0}} (w : (SubLine.cat d s (A ⇉ B)).Obj) :
    (play w).h ⋙ dial d s B = ((dial d s _).obj w ⋙ underlying _ _).flip := by
  refine congrArg Functor.flip (KillSpec.Allows.panel_ext
    (u := ((play w).h ⋙ dial d s B).flip)
    (v := (dial d s _).obj w ⋙ underlying _ _) ?_ ?_)
  · intro X
    have e : (play w).h.obj X = ((vert (K := A.bar) B X).post (SubLine.shape d s)).h.obj w :=
      congrArg (fun f => Strict.obj f w) (vert_swap _ A.bar B X)
    change (dial d s B).obj ((play w).h.obj X) = _
    rw [e]
    exact congrArg (fun f => Functor.obj f w) (dial_strict _)
  · exact fun f x => heq_of_eq (play_map w f x)

private lemma perform_dial {I : Type} {l : Filter I} {A B : I → DGCat.{0}}
    [RoofLaw] [∀ i, Stable (A i)] [∀ i, Stable (B i)]
    (w : (SubLine.cat d s (Stem.studio l A B)).Obj) :
    (perform w).h ⋙ dial d s _ =
      (((dial d s _).obj w ⋙ (Stem.eval l A B).h) ⋙ underlying _ _).flip := by
  have e := congrArg (fun f => Functor.obj f w) (dial_post d s (Stem.eval l A B))
  exact (play_dial _).trans (congrArg (fun f => (f ⋙ underlying _ _).flip) e)


open Filter Topology Stem Db

variable {I : Type} {U : UFrame I} {A B : I → Heart}
variable [Db.Law]

variable [RoofLaw]

namespace Scores
variable (t : Scores U A B d s)

abbrev channel :=
  (t.beat ⋙ (start U A B).h) ⋙ underlying _ _

private lemma masks_channel :
    Nonempty (seed U A ⋙ t.channel.flip ≅ t.band.flip ⋙ act (seed U B) _) := by
  let F := t.channel ⋙ (whiskeringLeft ..).obj (seed U A)
  let G := t.band ⋙ act (seed U B) _
  have : Nonempty (F ≅ G) := by
    let e x : F.obj x ≅ G.obj x := masks (t.paid x)
    refine ⟨NatIso.ofComponents e (fun f => per_arrow F G _ _ ?_ f)⟩
    intro m
    simp only [F,G,channel,Functor.comp_map,t.band_edge,t.beat_edge]
    ext X
    exact mask_make (t.paid _) (t.paid _) _ X
  exact ⟨(flipFunctor ..).mapIso this.some⟩

lemma realize : ∃ G : (yard U A ⇉ SubLine.cat d s (yard U B)).Obj,
    G.h ⋙ dial d s _ = t.channel.flip := by
  obtain ⟨w,e⟩ := lin.enhance t.beat
    (fun x y => script_neg (t.paid x) (t.paid y))
  refine ⟨perform w, (perform_dial w).trans ?_⟩
  change (dial d s _).obj w = t.beat at e
  rw [e]

variable [BUP.Law] [U.CI]

abbrev chart := t.band.flip ⋙ act (night U B) _

structure Rings (g : (harbor U A).Ride (harbor U B) (SubLine.shape d s)) : Prop where
  sync x : Follows (t.test x) (fun X => (g.ground.ob X).ob x)
  stage : Nonempty (seed U A ⋙ shore g ≅ t.chart)

omit [BUP.Law] [U.CI] in
private lemma sync_play
    (G : (yard U A ⇉ SubLine.cat d s (yard U B)).Obj)
    (e : G.h ⋙ dial d s _ = t.channel.flip) (x : SubLine d s) :
    Follows (t.test x) (fun X => (G.ob X).ob x) := by
  have h : (fun X => (G.ob X).ob x) = (actor U (t.test x)).ob :=
    congrArg (fun f => fun X => (Functor.obj f X).obj x) e
  rw [h]
  exact link_follows

lemma fair [RangeLaw.{0}] : ∃ g, t.Rings g := by
  obtain ⟨G,e⟩ := t.realize
  obtain ⟨g,rfl⟩ := Bay.ride G (fun x => (t.sync_play G e x).pays (t.paid x))
  refine ⟨g, t.sync_play _ e, ?_⟩
  rw [shore,Bay.Ride.glass,Functor.assoc g.ground.h,dial_post,
    ← Functor.assoc g.ground.h,e]
  exact ⟨isoWhiskerRight t.masks_channel.some (act (harbor U B).sail.h _)⟩

end Scores
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches
