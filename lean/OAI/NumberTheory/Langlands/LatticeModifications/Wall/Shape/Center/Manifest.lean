module

import OAI.NumberTheory.Langlands.AG.Space.AlgPoint
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Flagship
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.BeaconRig
public import OAI.NumberTheory.Langlands.AG.Rig.Board
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cloak.Daylight

/-! # Two passengers off to their respective stages -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}

variable [Grass.API] {c : S.Center} {T : Trait S} {n : ℕ+} {l : ℕ}
    {M : Model (Layer.plain S l) T}

open GD Pennon

section
variable (w : c.Breeze) (h : S.Fits 1 l) (H : Cloak M n)

abbrev jetty := H.S.gdMap.trans (S.runMap h)
abbrev dock := H.Q.gdMap.trans (S.bridgeMap h)
abbrev fee := H.e.pull (H.s_equivariant.map.trans M.gdSp)
abbrev tollLine := H.e.L.pull (H.q_equivariant.map.trans M.gdSp)

abbrev strictGuest := PennonPass w.w.eqc (jetty h H) (fee H).L
abbrev bubbleGuest := PennonPass (w.pull (S.seatMap 1)).w.eqc.withOne (dock h H) (tollLine H)

structure Manifest where
  okS : Zariski H.S.space ∧ PerfectLocal R.p H.S.space
  okSa : Zariski H.S.gd.arr ∧ PerfectLocal R.p H.S.gd.arr
  okQ : Zariski H.Q.space ∧ PerfectLocal R.p H.Q.space
  okQa : Zariski H.Q.gd.arr ∧ PerfectLocal R.p H.Q.gd.arr
  strict : strictGuest w h H
  paid : ∀ ⦃A⦄ (y : H.S.space A), strict.v.hom.app y ((fee H).stamp.sec.eval y) =
    ((c.a.heading R.p R.k).pull (H.S.map ≫ S.run h ≫ c.landing)).eval y
  steady : (c.a.steady R.p R.k).Fair (strict.beam ≫ Pennon.pull _ c.landing)
  bubble : bubbleGuest w h H
  clear : (c.a.clearSky R.p R.k).Fair
    (bubble.beam ≫ Pennon.pull (c.a.sky ..) (S.seat 1 ≫ c.landing))

end
namespace Manifest

variable {w : c.Breeze} {h : S.Fits 1 l} {H : Cloak M n} (v : Manifest w h H)

omit [Grass.API] in
include v in
lemma focused :
    Set.range (ptMap (H.Q.map ≫ S.run h)) ⊆ c.aim := by
  rintro _ ⟨t,rfl⟩
  obtain ⟨_,_,_,_,_,_,x,rfl⟩ := pointAlgPerfect R.p t
  rw [ptMap_point,c.aim_field]
  exact (v.clear x).1

def outbound (q : WharfRig w) : q.Ticket v.strict :=
  have := v.okS.left
  have := v.okS.right
  have := v.okSa.left
  have := v.okSa.right
  Classical.choice (q.board _ v.steady)

def inbound (r : FleetRig w) : r.Ticket v.bubble :=
  have := v.okQ.left
  have := v.okQ.right
  have := v.okQa.left
  have := v.okQa.right
  Classical.choice (r.board _ v.clear)

lemma stamped (q : WharfRig w) :
    ((Mosaic.Breeze.stamp _ w q).pull (v.outbound q).n).Same (fee H) :=
  (v.outbound q).same w.heading _ (fee H) v.paid

structure Full (I : H.Hinge) where
  base : I.p ≫ I.c = H.Q.map
  x : I.C ⟶ c.orchard
  center : IsPullback x I.c c.bark (S.bridge h ≫ S.leave 1)
  test (g : H.Q.space ⟶ c.a.starlight R.p R.k)
    (over : g ≫ c.a.lofty R.p R.k = I.p ≫ x ≫ c.blossom)
    (onSky : g ≫ c.a.starboard R.p R.k =
      v.bubble.beam ≫ Pennon.pull (c.a.sky ..) (S.seat 1 ≫ c.landing)) :
    IsPullback g I.p (c.a.lofty R.p R.k) (x ≫ c.blossom)

lemma bubble_pb {I : H.Hinge} (r : FleetRig w) (g : v.Full I) :
    IsPullback ((v.inbound r).u ≫ c.fleetBarge) I.p c.bargeBase g.x := by
  let t := v.inbound r
  have e : (t.u ≫ c.fleetBarge) ≫ c.bargeBase = I.p ≫ g.x := by
    have : Mono c.bark := c.blossom_pb.flip.mono_fst_of_mono
    have pt : t.u ≫ c.fleetBase = H.Q.map ≫ S.bridge h := t.point
    rw [← cancel_mono c.bark,Category.assoc,Category.assoc,Category.assoc,
      ← c.fleetBase_pb.w,← Category.assoc,pt,g.center.w,← g.base]
    rfl
  have s := pb.isPullback (c.a.lofty R.p R.k) c.blossom
  refine .of_right (g.test _ ?_ ?_) e s
  · rw [Category.assoc,s.w,← Category.assoc]
    exact congrArg (· ≫ c.blossom) e
  · change t.u ≫ c.fleetGuest ≫ c.a.starboard R.p R.k = _
    rw [← Pennon.bridge_pull c.fleetSq,← Category.assoc]
    exact congrArg (· ≫ Pennon.pull (c.a.sky ..) (S.seat 1 ≫ c.landing)) t.beam

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Manifest
