module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Harbor
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Fruit
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Piazza
import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Point
import OAI.NumberTheory.Langlands.AG.Affine

/-! # Verifying the harbor -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E]
  [ChainOrientationLaws R.p R.k R.n R.E] [TileOrientationLaws R.p R.k R.n R.E]
  [JetOrientation R.p R.k R.n R.E] [TrimOrientLaws R] [ArenaLaws R]
  [ChowModelAPI R.k] [ChartedAPI R.k] [FruitLaw R] [Grass.API] (c : S.Center)

lemma harbor (hi : ClosedImm (c.a.tileChain R.p R.k)) : c.Harbor := by
  have s : c.orchardOrient.Strong (- (c.tileDim : ℤ)) := by
    let := c.unique
    have e : - (c.tileDim : ℤ) = (- ∑ j, (auxD S j : ℤ)) + -(c.a.dim : ℤ) := by
      rw [tileDim,Nat.cast_add,Nat.cast_sum,neg_add_rev,Fintype.sum_sigma]
      symm
      rw [Fintype.sum_unique]
      rfl
    rw [c.orchard_orient,e]
    exact (FruitLaw.strong S).thenAs ((c.a.tileOrient_strong ..).base _) _
  have := S.neat
  have := s.rep.source
  have : PerfectLocal R.p c.orchard := perfectLocal_pb ..
  have pqp := perfectQP_via_model R.p c.orchard
  exact
    { strong := s
      degree := (c.a.weft_degree ..).base _
      arena := S.proper_arena
      proper := (c.a.tileChain_proper ..).base c.blossom_pb
      bark := .of_closedImm pqp.charted S.perfectQP_arena.charted (hi.base c.blossom_pb)
      pqp := pqp }

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
