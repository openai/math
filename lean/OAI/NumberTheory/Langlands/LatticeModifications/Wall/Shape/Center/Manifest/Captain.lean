module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Manifest
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Admiral

/-! # Captain certifies radiance and gilt -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}

variable [Grass.API] {c : S.Center} {T : Trait S} {n : ℕ+} {l : ℕ}
    {M : Model (Layer.plain S l) T}

open GD Pennon

namespace Manifest
variable {w : c.Breeze}
  (r : FleetRig w) (q : WharfRig w)

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [CarrierAPI R.k] [ChernAPI R.k]
  [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E] [S.Tidy]

  [CycleAPI R.k] [Good (pt R.k)] [ChowPointAPI R.k] [ChartedAPI R.k]
  (p : c.TrimCrest) (a : c.Harbor) (d : c.HasGyre)

section
variable {h : S.Fits 1 l} {H : Cloak M n} (v : Manifest w h H)

def captain {I : H.Hinge} (g : v.Full I) :
    Admiral (c.cometGyre d) I ((flagship r p).riding a) where
  fits := h
  x := g.x
  center := g.center
  v := (v.outbound q).u ≫ c.wharfGuest
  axis := by
    have e : (v.outbound q).u ≫ c.wharfBase = H.S.map ≫ S.run h := (v.outbound q).point
    change (_ ≫ c.wharfGuest) ≫ c.comf = _
    rw [Category.assoc,c.wharfBase_pb.w,← Category.assoc,e]
    rfl
  stamp := by
    change ((c.comd.pull c.wharfGuest).pull (v.outbound q).u).ideal = _
    rw [show c.comd.pull _ = _ from (Mosaic.Breeze.stamp_pull _ w q).symm]
    exact (v.stamped q).ideal
  u := (v.inbound r).u
  point := (v.inbound r).point
  bubble := v.bubble_pb r g
  ray := by
    change A.pull ((v.inbound r).u ≫ c.fleetBarge) (c1 c.rayLine) = c1 (tollLine H).val
    rw [A.pull_comp,← c1_pull,← fleetRay r,← c1_pull]
    exact c1_iso ((EQC.forget _).mapIso (v.inbound r).cloth.some)
  act := (v.inbound r).n
  arr := (v.inbound r).arr.symm
  tip := by
    change EPicR.pull (v.inbound r).n (EPicR.cls r.cloth.dual) = EPicR.pull _ _
    rw [EPicR.pull_cls,EPicR.pull_cls]
    exact congrArg RealCoeff.of (ELine.cls_eq (v.inbound r).cloth.some)
end

variable [TileOrientationLaws R.p R.k R.n R.E] [FlatAPI R.k] [EulerAPI R.k] [OpDetectAPI R.k]
  [Mosaic.LoomFrillLaw R.p R.k R.n R.E]
  {L : c.Latch T n} {h : S.Fits 1 L.level} (v : Manifest w h L.cloak)

def radiant (z : c.Seamless) : L.Radiant where
  bearing := bearing_of z (c.aim_stable w)
  P := (yardarm q d).polarizer
  fits := h
  sunny := (v.outbound q).u
  over := (v.outbound q).point
  sunnyMap := (v.outbound q).n
  arr := (v.outbound q).arr
  stamp := v.stamped q
  focused := v.focused

def gilt [ChartChow R.k] {I : L.cloak.Hinge} (g : v.Full I)
    (D : Cloak.Daylight I c.a.dim) :
    L.Gilt ((flagship r p).launch a) :=
  (captain r q p a d v g).gilt D

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Manifest
