module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn.Rudder

/-!
# The staggered film roll
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn

open Supply Emission PIT XP Keel Lab DG Probe Teller _root_.Filter
open scoped Ac Topology

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  {b : x.Buttons} {n : ℕ → ℕ} (P : Pawn x U F m p)

variable [Serre.Available.{0}]
open _root_.CategoryTheory

namespace Spine

variable {P} (t : Spine P)

namespace Cell

variable {t} (c : Cell t)

abbrev air := P.lamp.obj c.box

abbrev hPort := P.lamp.ports c.sheet

abbrev rowPort (d j) := (P.desk j).ports (c.atRow d j)

@[instance_reducible] def vPort (d : ℕ) : Ports P.lamp.ink :=
  fun i => c.rowPort d i.1 i.2

abbrev hObj : P.flatHeart.C := pixel P.V c.hPort

abbrev vObj (d : ℕ) : P.flatHeart.C := pixel P.V (c.vPort d)

abbrev rObj (d j : ℕ) : (P.rowHeart j).C := pixel U (c.rowPort d j)

variable (c' : Cell t) (d d' : ℕ)

abbrev hMap (f : c.By c') : Mor c.hObj c'.hObj :=
  flash P.V c.hPort c'.hPort (P.lamp.map f)

abbrev vMap (f : c.By c') : Mor (c.vObj d) (c'.vObj d') :=
  flash P.V (c.vPort d) (c'.vPort d') (P.lamp.map f)

abbrev rMap (f : c.By c') (j) : Mor (c.rObj d j) (c'.rObj d' j) :=
  flash U (c.rowPort d j) (c'.rowPort d' j) (fun i => P.lamp.map f ⟨j,i⟩)

end Cell

lemma base_out (v u) : t.axle.obj v u = (t.slot v u).hObj := rfl

lemma base_map (v) {u u'} (f : u ⟶ u') :
    t.axle.map v f = (t.slot v u).hMap (t.slot v u') (t.nav v f) := rfl

@[instance_reducible] def jib : Roll (yard.box P.scene.seed) (Line ℚ t.d) P.flatHeart.C where
  live r u := (t.slot r.2 u).On
  obj r u := (t.slot r.2 u).vObj (r.1+1)
  map r {u u'} f := (t.slot r.2 u).vMap (t.slot r.2 u') _ _ (t.nav _ f)
  stroke {r s} e u := (t.slot r.2 u).vMap (t.slot s.2 u) _ _ (t.sweepMX e u)

structure Spool where
  E : AF P.flatHeart.C (Heart.step P.J P.rowHeart).C
  scale : E.Scales 1
  clasp (c : Cell t) (d) : c.On → Heart.Clasp E (c.vObj d) (c.rObj d)
  rel {c c' d d' f} (k : Toll c c' d d' f) :
    (clasp c d k.src).Rel (clasp c' d' k.dst) (c.vMap c' d d' f) (c.rMap c' d d' f)

variable (h : P.Fits b n)

lemma vane_stroke (j) {r s} (e : (yard.box P.scene.seed).edge r s) (u) :
    (t.vane h j).stroke e u = (t.slot r.2 u).rMap (t.slot s.2 u) (r.1+1) (s.1+1) (t.sweepMX e u) j := by
  change (P.row j).reader.map _ _ ((t.cellsAt j).stroke (P.row j) ((h.parade j).map e) u) = _
  rw [t.sweep_at]
  rfl

variable {t h}

def Pilot.coils (H : t.Pilot h) (s : Spool t) :
    Heart.Coils P.J s.E t.jib (t.vane h) where
  clasp v := s.clasp (t.slot v.seed.2 v.pos) (v.seed.1+1) v.live
  rel e := by
    cases e with
    | @map r u u' k l f =>
      exact s.rel ((H.nav (v := r.2) f k l).row (r.1+1))
    | @stroke r r' u k l g =>
      change Heart.Clasp.Rel _ _ _ (fun j => (t.vane h j).stroke g u)
      simp only [vane_stroke]
      exact s.rel (H.sweep (u := u) g k l)

theorem Pilot.flies (H : t.Pilot h) (s : Spool t) (q : Tack t.axle t.jib) :
    t.Flies h := by
  refine ⟨t.jib,s.E,⟨q⟩,s.scale,⟨H.coils s⟩,fun r u k => ?_⟩
  exact Cell.On.late (c := t.slot r.2 u) k h (r.1+1)

end Spine
end OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn
