module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable
public import OAI.NumberTheory.Langlands.Base.Transport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleGeneric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Scales.ScaleLMS
public import OAI.NumberTheory.Langlands.PhysSG.PhysResize
public import OAI.NumberTheory.Langlands.PhysSG.PhysRefinement
public import OAI.NumberTheory.Langlands.RowFun.RowSGFunctor
import OAI.NumberTheory.Langlands.LMS.Basic

/-! # Physical transport through a change of units -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

theorem PhysSG.map_unpack_resize (d : PosReal)
    {a w : PosReal} {k : ℕ} (h : RateCopies k a w) (L) :
    (PhysSG.resize d).map (PhysSG.unpack h L) = PhysSG.unpack (h.rebase d) L :=
  PhysSG.ext fun R =>
    (R.rebase d).unpack_eq h L (R.splits_unpack (h.rebase d) L)

namespace ArithmeticIntersections.Persistence
open Arith PhysSG

/-- Old rate to use for the new rate w. -/
def prior (c w : PosReal) : PosReal := w / (c*c)

namespace Portable

variable [HaveSys] {B : Base} [LengthComplete B.R.G] (c : PosReal)
    [LengthComplete (B.scale c).R.G] {T : PlaceTower}
    (P : Portable B T) (Q : Portable (B.scale c) T)

/-- Compatibility of the registers. -/
abbrev Reframe :=
  SGNat (((resize (c*c)).seq P.regs.toSGFun).seq (B.R.scaleRow c).asSGFun) Q.regs.toSGFun

variable {c P Q}
abbrev Reframe.iso (e : Reframe c P Q) (w) (L) :
    ((B.R.scaleRow c).row (P.row (prior c w) L)).Iso (Q.row w L) :=
  e.app (slot w L)

def Reframe.gen (e : Reframe c P Q) (w) {L}
    (x : B.R.generic (P.row (prior c w) L)) :
    (B.scale c).R.generic (Q.row w L) :=
  (B.scale c).R.generic.act (e.iso w L) (B.R.genericResize c x)

def Reframe.loc (e : Reframe c P Q) (w p) {L}
    (x : (B.prime p).system (P.row (prior c w) L)) :
    ((B.scale c).prime p).system (Q.row w L) :=
  ((B.scale c).prime p).system.act (e.iso w L)
    (((B.prime p).scales_scale c).resize x)

variable (c P Q)

/-- On multiplying units by c, use rate w/c² for w, and retain all
physical data transported literally. `regular` suffices since `Reframe.loc`
is a bijection. -/
structure Resizes where
  frame : Reframe c P Q
  line (w L t) :
    frame.gen w ((P.run (prior c w)).line L t) = (Q.run w).line L t
  shot (w j) :
    frame.gen w ((P.run (prior c w)).shot j) = (Q.run w).shot j
  sample (w p) (j : Meters.Physical.samples.Name p) :
    frame.loc w p ((P.run (prior c w)).sample j) = (Q.run w).sample j
  regular (w p L) (x : (B.prime p).system (P.row (prior c w) L)) :
    (Q.states w p).Regular (frame.loc w p x) ↔ (P.states (prior c w) p).Regular x

variable {c P Q}

theorem Reframe.bijective_loc (e : Reframe c P Q) (w p L) :
    Function.Bijective (e.loc w p (L := L)) := by
  refine Function.Bijective.comp ?_ (((B.prime p).scales_scale c).resize.bijective _)
  exact (((B.scale c).prime p).system.actIso _).bijective

end Portable
end ArithmeticIntersections.Persistence
end OAI.NumberTheory.Langlands
