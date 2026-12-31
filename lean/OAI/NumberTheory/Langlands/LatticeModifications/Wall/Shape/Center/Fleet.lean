module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Skiff
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Radiant
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tidy
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Luff
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Zenith

/-! # Setting the rigs -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

open Langlands
open _root_.CategoryTheory Langlands.AG Space

variable {R : Roster} {S : Shape R}

variable [Grass.API] (c : S.Center)
open GD Pennon

abbrev Breeze := c.a.Breeze (S.traffic 1) c.landing

abbrev wharf := pb (c.a.passage R.p R.k) c.landing
abbrev wharfGuest : c.wharf ⟶ c.a.gyre R.p R.k := pb.fst ..
lemma wharfSq : IsPullback c.wharfGuest (pb.snd ..) (c.a.passage ..) c.landing := pb.isPullback ..

abbrev barge := pb (c.a.lofty R.p R.k) c.blossom
abbrev bargeGuest : c.barge ⟶ c.a.starlight R.p R.k := pb.fst ..
abbrev bargeBase : c.barge ⟶ c.orchard := pb.snd ..

abbrev fleet := pb (c.bargeBase ≫ c.bark) (S.leave 1)
abbrev fleetBarge : c.fleet ⟶ c.barge := pb.fst ..
abbrev fleetGuest := c.fleetBarge ≫ c.bargeGuest
lemma fleetSq : IsPullback c.fleetGuest (pb.snd ..)
    (c.a.starboard R.p R.k ≫ π _) (S.seat 1 ≫ c.landing) :=
  (pb.isPullback ..).paste_horiz ((pb.isPullback ..).paste_vert c.blossom_pb)

variable {c}
abbrev WharfRig (w : c.Breeze) := Mosaic.Breeze.SteadyRig c.wharfSq w
abbrev FleetRig (w : c.Breeze) := Mosaic.Breeze.ClearRig (w.pull (S.seatMap 1)) c.fleetSq

variable [S.Tidy]

omit [Grass.API] in
lemma trafficArr : PerfectLocal R.p (S.traffic 1).arr :=
  perfectLocal_pb ..

omit [Grass.API] in
lemma streetArr : PerfectLocal R.p (S.street 1).arr :=
  have := trafficArr (S := S)
  (restrict_boundary_square ..).perfectLocal R.p

lemma wharf_zar : Zariski c.wharf :=
  have := c.a.gyre_zariski R.p R.k
  .of_isPullback c.wharfSq

def wharfRig (w : c.Breeze) : WharfRig w :=
  have := trafficArr (S := S)
  have := wharf_zar (c := c)
  have := c.a.gyre_local R.p R.k
  have := c.wharfSq.perfectLocal R.p
  Mosaic.Breeze.rigSteady _ _

def fleetRig (w : c.Breeze) : FleetRig w :=
  have := streetArr (S := S)
  have := c.a.starlight_local R.p R.k
  have := Pennon.zariski (c.a.stars_rank R.p R.k).isBundle
  have := Zariski.of_isPullback c.fleetSq
  have := c.fleetSq.perfectLocal R.p
  Mosaic.Breeze.rigClear _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
