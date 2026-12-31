module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CenterOrchard
public import OAI.NumberTheory.Langlands.AG.API

/-! # Facts about the orchard -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E] (c : S.Center)

structure Harbor : Prop where
  strong : c.orchardOrient.Strong (- (c.tileDim : ℤ))
  degree : c.prune.HasDegree (c.a.dim : ℤ)
  arena : BProper S.arena.toPt
  proper : BProper c.bark
  bark : PQPProper c.bark
  pqp : PerfectQP c.orchard

lemma Harbor.orchard {c : S.Center} (h : c.Harbor) : BProper c.orchard.toPt :=
  h.proper.comp h.arena

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
