module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard

/-!
# Completion in tests

Compactness criterion, always relative to the chosen cost space.
In particular an ultralimit of sites has a simultaneous evaluation
on all costs, represented by another site. No separation hypothesis.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard

open Filter
open scoped Topology

variable {σ : Type} (O : Orchard σ)

def Tucked : Prop :=
  ∀ s : Ultrafilter O.S, ∃ x, ∀ a ∈ O.costs, Tendsto a s (𝓝 (a x))

def costChart : O.S → O.costs → ℝ := fun x a => a.val x

variable {O}

lemma Tucked.limit (h : O.Tucked) {I : Type*} (U : Ultrafilter I) (y : I → O.S) :
    ∃ x, ∀ a ∈ O.costs, Tendsto (a ∘ y) U (𝓝 (a x)) := by
  simpa only [Ultrafilter.coe_map, tendsto_map'_iff] using h (U.map y)

lemma Tucked.compact_range (h : O.Tucked) : IsCompact (Set.range O.costChart) := by
  rw [isCompact_iff_ultrafilter_le_nhds']
  intro f hf
  have hf' : ∀ᶠ y in (f : Filter _), ∃ x, O.costChart x = y := hf
  obtain ⟨_, x₀, -⟩ := hf'.exists
  let : Nonempty O.S := ⟨x₀⟩
  obtain ⟨x,hx⟩ := h.limit f (Function.invFun O.costChart)
  refine ⟨O.costChart x, Set.mem_range_self _, tendsto_id'.mp ?_⟩
  have key : Tendsto (O.costChart ∘ Function.invFun O.costChart) f (𝓝 (O.costChart x)) :=
    tendsto_pi_nhds.mpr fun a => hx a a.property
  exact key.congr' (hf'.mono fun _ hy => Function.invFun_eq hy)

lemma tucked_of_compact_range (h : IsCompact (Set.range O.costChart)) : O.Tucked := by
  intro f
  rw [isCompact_iff_ultrafilter_le_nhds'] at h
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := h (f.map O.costChart)
    (show ∀ᶠ x in (f : Filter _), O.costChart x ∈ Set.range O.costChart from
      .of_forall fun _ => Set.mem_range_self _)
  exact ⟨x, fun a ha => tendsto_pi_nhds.mp
    (show Tendsto O.costChart f (𝓝 (O.costChart x)) from hx) ⟨a,ha⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard
