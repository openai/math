module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Fleet

/-! # Equipping the flagship -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}

variable [Grass.API] (c : S.Center)
open GD Pennon

abbrev fleetBase : c.fleet ⟶ S.trim 1 := Pennon.bridge c.fleetSq ≫ π _

lemma fleetBase_pb : IsPullback c.fleetBase c.fleetBarge (S.leave 1) (c.bargeBase ≫ c.bark) := by
  rw [fleetBase,bridge_π]
  exact (pb.isPullback ..).flip

abbrev rayLine := (c.a.starGleam R.p R.k).pull c.bargeGuest

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChernAPI R.k]

abbrev rayClass := c1 c.rayLine

structure TrimCrest where
  op : Op c.bargeBase
  proper : PQPProper c.bargeBase
  strong : op.Strong (- (c.a.dim : ℤ))
  proj : op.ProjLaw c.rayClass (c.a.dim + 1)

theorem trimCrest [AmpleAPI] [ChartedAPI R.k] [ChowModelAPI R.k] [FlatAPI R.k] [ProjChowAPI R.k] :
    Nonempty c.TrimCrest := by
  have e : Crest c.bargeBase c.rayClass c.a.dim := by
    rw [rayClass,rayLine,c1_pull]
    exact (c.a.crest R.p R.k).base (pb.isPullback ..)
  obtain ⟨p,_,h,q⟩ := e
  exact ⟨_,p,h,q⟩

variable {c} {w : c.Breeze} (r : FleetRig w) (h : c.TrimCrest)

omit [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChernAPI R.k] in
lemma fleetRay : r.cloth.dual.val = c.rayLine.pull c.fleetBarge :=
  congrArg QC.Line.dual (bridge_flag c.fleetSq)

def flagship (r : FleetRig w) (h : c.TrimCrest) : Skiff c where
  Z := c.barge
  f := c.bargeBase
  proper := h.proper
  op := h.op
  strong := h.strong
  ξ := c.rayClass
  proj := h.proj
  X := c.fleet
  g := c.fleetBase
  w := c.fleetBarge
  sq := c.fleetBase_pb
  gd := r.gd
  port := r.port
  cart := pb.isPullback ..
  tip := RealCoeff.of r.cloth.dual.cls
  stain := by rw [stain_cls,fleetRay r,c1_pull,RA.pull_of]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
