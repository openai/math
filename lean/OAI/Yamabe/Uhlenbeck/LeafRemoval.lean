module

public import OAI.Yamabe.Manifolds.FilterLimit.Space

namespace OAI

/-! Removing the missing leaf of a cloud product. -/

@[expose] public section

namespace Yamabe.Uhlenbeck.Compactness
open Manifolds Filter Topology Set

variable {I X : Type} {l : Filter I}

def regularSlices (s : Set (FilterLimit l × X)) : Set (FilterLimit l × X) :=
  s ∩ {p : FilterLimit l × X | p.1 ≠ .limitPoint}

variable {s : Set (FilterLimit l × X)}

theorem regularSlices_subset : regularSlices s ⊆ s := inter_subset_left

@[simp] theorem mem_regularSlices {p : FilterLimit l × X} : p ∈ regularSlices s ↔ p ∈ s ∧ p.1 ≠ .limitPoint := Iff.rfl

@[simp] theorem preimage_regularSlices_at (i : I) :
    Prod.mk (.at i) ⁻¹' regularSlices s = Prod.mk (.at i) ⁻¹' s := by
  ext; simp

variable [TopologicalSpace X]

theorem regularSlices_open (hs : IsOpen s) : IsOpen (regularSlices s) := by
  have h : IsOpen {p : FilterLimit l | p ≠ .limitPoint} :=
    FilterLimit.isOpen_iff.mpr fun e => (e rfl).elim
  exact hs.inter (h.preimage continuous_fst)

theorem subset_closure_regularSlices [NeBot l] (hs : IsOpen s) : s ⊆ closure (regularSlices s) := by
  rintro ⟨_ | ⟨i⟩, x⟩ hx
  · have h : Tendsto (fun i => ((.at i : FilterLimit l), x)) l (𝓝 (.limitPoint,x)) :=
      FilterLimit.tendsto_at.prodMk_nhds tendsto_const_nhds
    apply mem_closure_of_tendsto h
    exact (h.eventually (hs.mem_nhds hx)).mono fun i hi => ⟨hi, FilterLimit.at_ne_limitPoint _⟩
  · exact subset_closure ⟨hx, FilterLimit.at_ne_limitPoint _⟩

end Yamabe.Uhlenbeck.Compactness

end

end OAI
