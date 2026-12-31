module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Hot.Print
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkerSweepLaw.Sweep

/-!
# Reading marked exchange from the raw special cycle

This is a characterization for *each* adequate choice of frame levels.
For bounded input, choose m large enough to have both MarkRanges.
Then choose a roll with levels l, l' fitting m. Take the cycle
on the Basin given by the specialization push via Wake.

The marked action on this input, as used to transport through the Wall,
is characterized by the cycle:
1. Solve for the degree 0 operation on the slot-incidence; equality
   with the slot projection of the cycle, in raw frames.
2. Sweep in the marked branch with the operation thus found.

Here we characterize the bounded action itself. Passage to `MarkCH`
is as in `MarkCH.act_inject` and `MarkCH.inject_ext`.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space

namespace Shape.Rattle.Hot

variable {R : Roster} {S : Shape R} {r : S.Rattle} (z : r.Hot)
  {l m : ℕ} [NeZero l]

abbrev inWord := z.a.pre ++ ([z.a.y,z.a.x] ++ z.a.post)
abbrev outWord := z.a.pre ++ ([z.a.x,z.a.y] ++ z.a.post)

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)]
    [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
    [MarkerOrientation R.p R.k R.n R.E]
    [Crossing R.p R.k R.n R.E]

abbrev reverseCross : Corr R.p R.k z.inWord z.outWord :=
  Corr.cross R.p R.k z.a.pre z.a.y z.a.x z.a.post

structure Panorama (k : S.Fits m l) (Y : CH (r.basin k)) : Prop where
  paint : z.Print k Y (z.paintOp m)
  solve : ∃! c, z.Print k Y c
  read (c) (pc : z.Print k Y c) {a t : ℕ}
    (s : MarkRange z.outWord a t m) (s' : MarkRange z.inWord a t m)
    (x : Op (bounded R.p R.k R.σ z.inWord a).toPt)
    (y : Op (bounded R.p R.k R.σ z.outWord a).toPt) :
    y = bounded.act z.reverseCross x ↔
    bounded.pd t m y =
      c.cutPush (uGear.rim_pb ..)
        ((bounded.pd t m x).base (uGear.spoke_pb R.p R.k R.σ s s'))

end Shape.Rattle.Hot

class PanoramaAPI (R : Roster)
    [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)]
    [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
    [MarkerOrientation R.p R.k R.n R.E]
    [Crossing R.p R.k R.n R.E] : Prop where
  panorama {S : Shape R} {r : S.Rattle}
    {A : Ordnance S} {M : Model (Layer.plain S 1) A.T}
    {B : Ordnance r.dst} {l l' m : ℕ} [NeZero l]
    {p : r.Roll A M B l l'} {e : r.Hot → EStamp M.gd}
    {k : S.Fits m l} {k' : r.dst.Fits m l'}
    (v : p.Wave e k k') (w : p.Wake e k k')
    (z : r.Hot) (h : (e z).Vertical M.param) :
    z.Panorama k (push w.map p.spool.foam)

alias Shape.Rattle.Roll.Wave.panorama := PanoramaAPI.panorama

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
