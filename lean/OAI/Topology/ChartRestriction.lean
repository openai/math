module

public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
public import Mathlib.Topology.Homotopy.LocallyContractible

/-!
# Constraints in open partial homeomorphisms

A chart on an ambient space restricts to a chart on a subset cut out locally
by a split embedding. Charts with strongly locally contractible targets
give strong local contractibility of the ambient space.
-/

public section

open Set Filter Topology

namespace OAI.Topology

universe u

/-- Restrict an ambient chart to a local constraint described by a split embedding. -/
theorem exists_subtype_chart_of_locally_split {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z]
    (e : OpenPartialHomeomorph X Z) {u : Z → Y} {i : Y → Z}
    (hu : Continuous u) (hi : Continuous i) (hui : Function.LeftInverse u i)
    {s : Set X} {x : s} (hx : x.val ∈ e.source)
    (hs : ∀ᶠ a in 𝓝 x.val, a ∈ s ↔ e a = i (u (e a))) :
    ∃ h : OpenPartialHomeomorph s Y, x ∈ h.source ∧ ⇑h = u ∘ e ∘ Subtype.val ∧
      MapsTo i h.target e.target ∧ EqOn (Subtype.val ∘ h.symm) (e.symm ∘ i) h.target := by
  classical
  -- Shrink e.
  let g := e.restr {a | a ∈ s ↔ e a = i (u (e a))}
  have hx' : x.val ∈ g.source := ⟨hx, mem_interior_iff_mem_nhds.mpr hs⟩
  have hg {a} (ha : a ∈ g.source) : a ∈ s ↔ g a = i (u (g a)) :=
    show a ∈ {b | b ∈ s ↔ e b = i (u (e b))} from interior_subset ha.2
  let S := (Subtype.val : s → X) ⁻¹' g.source
  let T := i ⁻¹' g.target
  let f (b : s) := u (g b.val)
  have h₁ {b} (hb : b ∈ S) : i (f b) = g b.val := ((hg hb).mp b.property).symm
  have hf : MapsTo f S T := fun b hb => show i (f b) ∈ g.target from
    (h₁ hb).symm ▸ g.map_source hb
  have hm {y} (hy : y ∈ T) : g.symm (i y) ∈ s := by
    rw [hg (g.map_target hy), g.right_inv hy, hui]
  let r (y : Y) : s := if hy : y ∈ T then ⟨_, hm hy⟩ else x
  have hr {y} (hy : y ∈ T) : (r y).val = g.symm (i y) :=
    congrArg Subtype.val (dite_eq_left hy)
  let h : OpenPartialHomeomorph s Y := {
    toFun := f
    invFun := r
    source := S
    target := T
    open_source := g.open_source.preimage continuous_subtype_val
    open_target := g.open_target.preimage hi
    continuousOn_toFun := hu.comp_continuousOn (g.continuousOn.comp
      continuous_subtype_val.continuousOn (fun _ h => h))
    continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.mpr
      ((g.symm.continuousOn.comp hi.continuousOn (fun _ h => h)).congr (fun _ h => hr h))
    map_source' := hf
    map_target' y hy := show (r y).val ∈ g.source from (hr hy).symm ▸ g.map_target hy
    left_inv' b hb := Subtype.ext (by rw [hr (hf hb), h₁ hb, g.left_inv hb])
    right_inv' y hy := show u (g (r y).val) = y by rw [hr hy, g.right_inv hy, hui]
  }
  exact ⟨h, hx', rfl, fun _ h => h.1, fun _ h => hr h⟩

theorem stronglyLocallyContractibleSpace_of_charts {X : Type*} [TopologicalSpace X]
    (h : ∀ x : X, ∃ (Y : Type u) (_ : TopologicalSpace Y),
      StronglyLocallyContractibleSpace Y ∧
      ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source) :
    StronglyLocallyContractibleSpace X where
  contractible_basis x := by
    obtain ⟨Y, _, _, e, hx⟩ := h x
    have hy := e.map_source hx
    rw [hasBasis_self]
    intro t ht
    obtain ⟨s, ⟨hs, hc, hs'⟩, hst⟩ := (contractible_subset_basis e.open_target hy).mem_iff.mp
      ((e.symm.continuousAt hy) (show t ∈ 𝓝 (e.symm (e x)) by rwa [e.left_inv hx]))
    refine ⟨e.symm '' s, ?_, ?_, image_subset_iff.mpr hst⟩
    · simpa only [e.left_inv hx] using e.symm.image_mem_nhds hy hs
    · exact (e.symm.homeomorphOfImageSubsetSource hs' rfl).contractibleSpace_iff.mp hc

end OAI.Topology
