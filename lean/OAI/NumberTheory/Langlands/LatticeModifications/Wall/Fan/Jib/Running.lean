module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.YachtBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallAngle
public import OAI.NumberTheory.Langlands.AG.ChartedDefs

/-!
# Contraction with dense calibrated open
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fan.Jib

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    {S : Shape R} {f : Fan S} (j : f.Jib)
    (ω : Op (toPt f.yacht)) (U : Set (R.meadow S.Rung).Pt)

def above := f.yachtOpen.space.onSet (ptMap j.delta ⁻¹' U)

structure Regular : Prop where
  op : IsOpen U
  dense : Dense U
  iso : IsoAbove j.delta U
  nz (i) : ptMap j.delta ⁻¹' U ⊆ (j.v i).zeroSetᶜ
  dense_above :
    Dense (Set.range (ptMap ((j.above U).ι ≫ f.yachtOpen.ι)))
  orientation :
    ω.thenAs (flatOp ((j.above U).ι ≫ f.yachtOpen.ι)) (Subsingleton.elim .. : _ = toPt _) =
    (R.meadowOp _).thenAs (flatOp ((j.above U).ι ≫ j.delta)) (Subsingleton.elim ..)

structure Running : Prop where
  proper : PQPProper j.delta
  exists_regular : ∃ V, j.Regular ω V

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fan.Jib
