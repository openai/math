module

public import OAI.NumberTheory.Langlands.TimeGroup.Incl
public import Mathlib.GroupTheory.Index

/-! Range and index of time-group maps. -/

public section

instance OAI.NumberTheory.Langlands.OpenSubgroup.finiteIndex {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K]
    (H : OpenSubgroup K) : H.toSubgroup.FiniteIndex :=
  Subgroup.finiteIndex_of_finite_quotient

namespace OAI.NumberTheory.Langlands.TimeGroup

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  (f : G →ₜ* H)

theorem range_map : (map f).toMonoidHom.range =
    (⊤ : Subgroup (Multiplicative ℝ)).prod f.toMonoidHom.range := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨trivial, x.2, rfl⟩
  · rcases z with ⟨t, y⟩
    rintro ⟨_, hy⟩
    obtain ⟨x, rfl⟩ := show y ∈ Set.range f from hy
    exact ⟨(t, x), rfl⟩

theorem index_range_map : (map f).toMonoidHom.range.index =
    f.toMonoidHom.range.index := by
  rw [range_map, Subgroup.index_prod, Subgroup.index_top, one_mul]

theorem finiteIndex_map [f.toMonoidHom.range.FiniteIndex] :
    (map f).toMonoidHom.range.FiniteIndex := by
  rw [Subgroup.finiteIndex_iff, index_range_map]
  exact Subgroup.FiniteIndex.index_ne_zero

end OAI.NumberTheory.Langlands.TimeGroup
