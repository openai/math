module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Skiff
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch.Gilt
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Comet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cloak.Daylight.Peak
import OAI.NumberTheory.Langlands.AG.BlowupDefect

/-! # Two passenger maps determine the codex calibration -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}

open GD

variable {c : S.Center} {T : Trait S} {n : ℕ+} {l : ℕ}
    {M : Model (Layer.plain S l) T} {B : Cloak M n}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChernAPI R.k] [Grass.API]
  [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E] {P : c.Codex}

structure Admiral (G : c.Comet) (H : B.Hinge) (J : Riding P) where
  fits : S.Fits 1 l
  x : H.C ⟶ c.orchard
  center : IsPullback x H.c c.bark (S.bridge fits ≫ S.leave 1)
  v : B.S.space ⟶ G.Y
  axis : v ≫ G.f = B.S.map ≫ (S.bridge fits ≫ S.leave 1) ≫ c.trail
  stamp : (G.d.pull v).ideal = B.e.ideal.pull (B.s ≫ M.spIncl)
  u : B.Q.space ⟶ P.X
  point : u ≫ P.g = B.Q.map ≫ S.bridge fits
  bubble : IsPullback (u ≫ P.w) H.p J.f x
  ray : A.pull (u ≫ P.w) J.ξ = B.ray
  act : B.Q.gd.Map P.gd u
  arr : B.Q.gdMap.arr ≫ (S.bridgeMap fits).arr = act.arr ≫ P.port.arr
  tip : linePull act P.tip =
    linePull B.q_equivariant.map (EPicR.cls (B.e.L.pull M.gdSp))

namespace Admiral

variable {G : c.Comet} {J : Riding P}
   [Good (pt R.k)] [ChartChow R.k]

section
variable {H : B.Hinge} (A : Admiral G H J) (D : Cloak.Daylight H c.a.dim)
include D

lemma sq : IsPullback B.Q.map A.u (S.bridge A.fits) P.g :=
  .of_bot (by
    have h := A.bubble.paste_vert A.center
    rw [J.eq,D.base] at h
    exact h.flip) A.point.symm P.sq

lemma operation :
    P.op.base ((A.sq D).paste_vert P.sq).flip =
      (c.prune.base A.center).thenAs (J.op.base A.bubble) D.base := by
  rw [J.ride]
  exact Op.thenAs_base _ _ J.harbor.proper.rep J.proj.proper.rep
    A.center A.bubble D.base _

lemma strict_pb :
    IsPullback ((H.dq ≫ H.p) ≫ A.x ≫ c.blossom) H.ds c.incision (A.v ≫ G.f) := by
  rw [A.axis]
  exact D.sq.flip.paste_horiz (A.center.paste_horiz c.blossom_pb)

lemma strict_op :
    (c.prune.base A.center).base D.sq.flip =
      (c.a.weft R.p R.k).base (A.strict_pb D) := by
  rw [prune,Op.base_base]
  exact Op.base_base_as _ _ _ (A.strict_pb D) A.axis.symm rfl
end

variable [TileOrientationLaws R.p R.k R.n R.E]
  [CycleAPI R.k] [FlatAPI R.k] [EulerAPI R.k] [OpDetectAPI R.k]
  [Mosaic.LoomFrillLaw R.p R.k R.n R.E]

lemma eval [NeZero l] {H : B.Hinge} (A : Admiral G H J) (D : Cloak.Daylight H c.a.dim) :
    ((S.atlasOp l).thenAs
      (P.op.base ((A.sq D).paste_vert P.sq).flip)
      (show _ = toPt _ from rfl)).eval (ptClass R.k) = ECy.eval (𝟙 _) D.y := by
  rw [A.operation D]
  have p := J.proj.base A.bubble
  rw [A.ray] at p
  have e : AG.A.pull (A.x ≫ c.blossom) (chern c.ridge 0) = 1 := by
    rw [chern_zero (c.a.frill_rank ..).isBundle,map_one]
  refine D.peak c.pos _ _ p (AG.A.pull (A.x ≫ c.blossom) ∘ chern c.ridge)
    e _ A.stamp ?_
  rw [A.strict_op D,G.peak A.v (A.strict_pb D)]
  simp only [AG.A.excess,Function.comp_apply,AG.A.pull_comp]
  rfl

def gilt {L : c.Latch T n} {H : L.cloak.Hinge}
    (A : Admiral G H J) (D : Cloak.Daylight H c.a.dim) :
    L.Gilt P where
  fits := A.fits
  u := A.u
  sq := A.sq D
  act := A.act
  arr := A.arr
  tip := A.tip
  y := D.y
  eval := (A.eval D).symm
  dim := D.dim
  θ := D.θ
  push := D.push
  clip := D.clip

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Admiral
