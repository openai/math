module

public import OAI.NumberTheory.Langlands.Profile.StrictCover
public import OAI.NumberTheory.Langlands.TimeGroup.Test
import OAI.NumberTheory.Langlands.Roof
import OAI.NumberTheory.Langlands.FundamentalCurve.CylClosure
import OAI.NumberTheory.Langlands.Cyl
import OAI.NumberTheory.Langlands.LieInstance

/-! Roof-filling at Lie levels, using the patterned approximation. -/

namespace OAI.NumberTheory.Langlands.Profile

open TimeGroup

public theorem fillsRoofs_groupTest {K : Type} [Group K] [TopologicalSpace K]
    [IsCompactLie K] [MeasurableSpace K] [BorelSpace K] :
    FillsRoofs (fun A : Profile K => IsGroupTest A) := by
  have := _root_.OAI.NumberTheory.Langlands.FundamentalCurve.haveCylRules
  intro S hS
  obtain ⟨A, h⟩ := fillsRoofs_cyl hS
  refine ⟨A, {h with good := fun n => ?_}⟩
  exact (cylTest_map_iff (ContinuousMonoidHom.id K) Function.surjective_id).mp
    ⟨h.good n, (A n).hasCompactSupport⟩

end OAI.NumberTheory.Langlands.Profile
