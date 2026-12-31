module

public import OAI.NumberTheory.Langlands.TimeGroup
public import OAI.NumberTheory.Langlands.OpenSubgroup

/-! Open subgroups and their time groups. -/

@[expose] public section
noncomputable section

open Set Topology

namespace OAI.NumberTheory.Langlands.TimeGroup

open Langlands

variable {K : Type*} [Group K] [TopologicalSpace K] (H : OpenSubgroup K)

/-- Inclusion of time groups. -/
def incl : TimeGroup H →ₜ* TimeGroup K := map H.subtypeₜ

@[simp] theorem incl_fst (x) : (incl H x).1 = x.1 := rfl
@[simp] theorem incl_snd (x) : (incl H x).2 = x.2 := rfl
@[simp] theorem incl_mk (x y) : incl H (x, y) = (x, y.1) := rfl

@[simp] theorem mem_range_incl (z : TimeGroup K) : z ∈ range (incl H) ↔ z.2 ∈ H := by
  constructor
  · rintro ⟨x, rfl⟩
    exact x.2.property
  · exact fun hz ↦ ⟨(z.1, ⟨z.2, hz⟩), rfl⟩

theorem isOpenEmbedding_incl : IsOpenEmbedding (incl H) :=
  IsOpenEmbedding.id.prodMap H.isOpen.isOpenEmbedding_subtypeVal

theorem isClosedEmbedding_incl [IsTopologicalGroup K] : IsClosedEmbedding (incl H) :=
  IsClosedEmbedding.id.prodMap H.isClosed.isClosedEmbedding_subtypeVal

end OAI.NumberTheory.Langlands.TimeGroup
