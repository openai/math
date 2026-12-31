module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Radiant
public import OAI.NumberTheory.Langlands.AG.Ideal
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Climate throughout the year
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Crewed

variable {R : Roster} {S : Shape R} {O P : Layer S}

namespace Crewed
variable [ChartDimAPI R.k] [DeltaAPI R.toGround] {M : Farm O} {n : ℕ}

omit [ChartDimAPI R.k] in
lemma climate_pure_sp (m : M.Climate) (h : PureDim M.space (n+1)) :
    PureDim M.special.space n := by
  intro x hx
  have c := m.closed.pt
  rw [← dimCl_of_closedEmbedding c]
  have r : M.job.param.RootPoint (ptMap M.spIncl x) := by
    change Minimal (· ∈ M.param.sec.zeroSet) _
    rw [← m.range]
    refine ⟨⟨x,rfl⟩,?_⟩
    rintro _ ⟨y,rfl⟩ l
    exact c.isInducing.specializes_iff.mpr (hx (c.isInducing.specializes_iff.mp l))
  exact ((m.toClean.dim_root h).mp r).2

lemma proveClimateAPI [RowsAPI R.k] [TouchAPI R.k] [LinkAPI R.toGround] :
    ClimateAPI S where
  joint m _ := climate_joint m
  arrow := arrow_test
  good := climate_good
  sees := climate_sees
  center {_} {M} m x :=
    Parameter.touch_at (t := M.param) m.charted m.dense (by rw [← m.range]; exact ⟨x,rfl⟩)
  rows := climate_rows
  vertical := climate_vertical
  bare := climate_bare
  bareR m := climate_bareR m (climate_bare m)
  pure_sp m _ := climate_pure_sp m
  dim_sp m _ h := by
    have := m.sp.quasiSober
    simpa [DimLE,dimBound] using (climate_pure_sp m h).dim_le
  transplant m n _ _ := climate_transplant m n

end Crewed
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
