module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FluorLaw.FluorAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch.Radiant.Light
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.PaneProof
import OAI.NumberTheory.Langlands.AG.GrassProperties
import OAI.NumberTheory.Langlands.AG.PerfectionScheme

/-!
# The fluor law assembled
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

variable (R : Roster)

private lemma zar (S : Shape R) : Zariski S.auxiliary := by
  have : ∀ i, Zariski (ProjSpace (pt R.k) (S.auxIndex i)) := fun _ => Grass.zariski ..
  unfold Shape.auxiliary
  infer_instance

variable [ReelBase R]
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E]
  [JetOrientation R.p R.k R.n R.E] [MarkerOrientation R.p R.k R.n R.E] [ReelLegend R]
variable [ChernAPI R.k]
  [CycleAPI R.k] [ChowModelAPI R.k] [GradeLaw (Space R.k)] [HomogeneousSeeds (Space R.k)]
  [FlatAPI R.k] [AffineEtaleAPI R.k]
  [MarkerProper R.p R.k R.n R.E] [MarkProper R.p R.k R.n R.E] [MarkerAPI R.p R.k R.n R.E]
  [JetAcyclic R.p R.k R.n R.E]
variable [TrayAPI R.p R.k R.n R.E]
  [PostmarkAPI R.p R.k R.n R.E] [Pristine R.p R.k R.n R.E]
  [ReelTap R] [ReelTrim R]
variable [Mosaic.DecorateLaw R.p R.k R.n R.E]
  [TotalChowAPI R.k] [EulerOnAPI R.k]

theorem fluorLaw [Good (pt R.k)] [ProjChowAPI R.k] : FluorLaw R where
  glimmer {S _ _ _ _} F := by
    have := zar R S
    have := S.paneLaw
    exact ⟨fun h k => F.see h k, fun h k => F.show_center h k (.std ..)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
