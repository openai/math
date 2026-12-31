module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Palm
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Tale
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Payload
public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesCross
public import OAI.NumberTheory.Langlands.LatticeModifications.BoundedAction
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Faces

/-!
# Palette descent across exchange
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set _root_.CategoryTheory AG Space Mint

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)]
  [Crossing R.p R.k R.n R.E]

abbrev Shape.Rattle.flip {S : Shape R} (r : S.Rattle) {i : R.I}
    {τ} (h : (r.tip i).info = some τ) :
    Corr R.p R.k (r.dst.profile i).word (S.profile i).word :=
  Corr.cast ((r.tip i).tgt h).symm ((r.tip i).src h).symm
    (Corr.cross R.p R.k τ.pre τ.y τ.x τ.post)

variable [ReelBase R] [ReelLegend R] [ChowCharge R.k]

variable (R) in
class ReelFace : Prop where
  face_palm {S : Shape R} {q p : Eon} {a : ℕ} (r : S.Rattle)
    (lo : q.Valid r.dst a) (hi : p.Valid S a)
    {i : R.I} {τ} (h : (r.tip i).info = some τ)
    (et : q.t = p.t) (em : q.m = p.m)
    (Y : Node R.k) (high : Y.Map (hi.node i Unit)) (strict : high.Strict)
    {f} (F : GD.Map Y.gd (r.dst.gd q.l) f)
    {E} (payload : r.Payload h (hi.grounded i high) F E) :
    ∃ P : lo.Palm hi i (fun c d => c.g i = d.g i) 0 high F,
      ∀ (e : (S.profile i).Aux → ℕ) (x : r.dst.Scroll i a) (n),
        Node.Faces E n (P.low.pull (lo.legend i e x))
          (high.pull (hi.legend i e (bounded.act (r.flip h) x)))

alias Shape.Rattle.face_palm := ReelFace.face_palm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
