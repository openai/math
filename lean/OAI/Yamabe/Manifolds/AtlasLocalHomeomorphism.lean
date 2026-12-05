module

public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Topology.IsLocalHomeomorph

namespace OAI

/-!
# Pointwise local homeomorphisms
-/

@[expose] public section

open Set Filter Topology

namespace Yamabe.Manifolds

variable {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]

/-- Pointwise version of `IsLocalHomeomorph`: the germ at `x` is a homeomorphism.
This definition unfolds to `∃ e, x ∈ e.source ∧ f = e`. -/
def LocalHomeomorphismAt (f : X → Y) (x : X) : Prop :=
  ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ f = e

namespace LocalHomeomorphismAt

variable {f f' : X → Y} {x : X} {s : Set X}

theorem iff_singleton : LocalHomeomorphismAt f x ↔ IsLocalHomeomorphOn f {x} :=
  ⟨fun h _ hy ↦ (mem_singleton_iff.mp hy).symm ▸ h, fun h ↦ h x rfl⟩

theorem iff_isOpenEmbedding_restrict :
    LocalHomeomorphismAt f x ↔ ∃ s ∈ 𝓝 x, IsOpenEmbedding (s.domRestrict f) := by
  rw [iff_singleton, isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  simp

theorem map_nhds_eq (h : LocalHomeomorphismAt f x) : map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨e, hx, rfl⟩ := h
  exact e.map_nhds_eq hx

theorem image_mem (h : LocalHomeomorphismAt f x) (hs : s ∈ 𝓝 x) : f '' s ∈ 𝓝 (f x) := by
  rw [← h.map_nhds_eq]
  exact image_mem_map hs

protected theorem continuousAt (h : LocalHomeomorphismAt f x) : ContinuousAt f x :=
  h.map_nhds_eq.le

theorem eventually_iff (h : LocalHomeomorphismAt f x) {P : Y → Prop} :
    (∀ᶠ y in 𝓝 (f x), P y) ↔ ∀ᶠ z in 𝓝 x, P (f z) := by
  rw [← h.map_nhds_eq]
  exact eventually_map

theorem eventually (h : LocalHomeomorphismAt f x) : ∀ᶠ z in 𝓝 x, LocalHomeomorphismAt f z := by
  obtain ⟨e, hx, rfl⟩ := h
  filter_upwards [e.open_source.mem_nhds hx] with z hz
  exact ⟨e, hz, rfl⟩

theorem exists_injOn (h : LocalHomeomorphismAt f x) : ∃ s ∈ 𝓝 x, InjOn f s := by
  obtain ⟨e, hx, rfl⟩ := h
  exact ⟨_, e.open_source.mem_nhds hx, e.injOn⟩

theorem cancel_iff (h : LocalHomeomorphismAt f x) {ι : Type*} {l : Filter ι} {g₁ g₂ : ι → X}
    (h₁ : Tendsto g₁ l (𝓝 x)) (h₂ : Tendsto g₂ l (𝓝 x)) :
    f ∘ g₁ =ᶠ[l] f ∘ g₂ ↔ g₁ =ᶠ[l] g₂ := by
  refine ⟨fun he ↦ ?_, fun he ↦ he.fun_comp f⟩
  obtain ⟨s, hs, hinj⟩ := h.exists_injOn
  filter_upwards [he, h₁.eventually (eventually_mem_set.mpr hs),
    h₂.eventually (eventually_mem_set.mpr hs)] with i hi h₁i h₂i
  exact hinj h₁i h₂i hi

theorem exists_subset (h : LocalHomeomorphismAt f x) (hs : s ∈ 𝓝 x) :
    ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ e.source ⊆ s ∧ f = e := by
  obtain ⟨e, hx, rfl⟩ := h
  exact ⟨e.restr s, ⟨hx, mem_interior_iff_mem_nhds.mpr hs⟩,
    fun _ hz ↦ interior_subset hz.2, rfl⟩

theorem congr (h : LocalHomeomorphismAt f x) (he : f' =ᶠ[𝓝 x] f) : LocalHomeomorphismAt f' x := by
  obtain ⟨e, hx, hsub, rfl⟩ := h.exists_subset he
  rw [iff_singleton]
  apply IsLocalHomeomorphOn.mk
  rintro y (rfl : y = x)
  exact ⟨e, hx, fun _ hz ↦ hsub hz⟩

theorem of_homeomorph (e : X ≃ₜ Y) : LocalHomeomorphismAt e x :=
  e.isLocalHomeomorph x

theorem of_isOpenEmbedding (hf : IsOpenEmbedding f) : LocalHomeomorphismAt f x :=
  hf.isLocalHomeomorph x

protected theorem id : LocalHomeomorphismAt id x :=
  of_homeomorph (Homeomorph.refl X)

theorem subtype_val {y : s} (h : s ∈ 𝓝 (y : X)) : LocalHomeomorphismAt ((↑) : s → X) y := by
  rw [iff_isOpenEmbedding_restrict]
  refine ⟨Subtype.val ⁻¹' interior s, continuous_subtype_val.continuousAt.preimage_mem_nhds
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr h)), ?_⟩
  refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
  suffices range _ = interior s by rw [this]; exact isOpen_interior
  exact Subset.antisymm (range_subset_iff.mpr (fun x ↦ x.property))
    (fun x hx ↦ ⟨⟨⟨x, interior_subset hx⟩, hx⟩, rfl⟩)

protected theorem comp {g : Y → Z} (hg : LocalHomeomorphismAt g (f x))
    (hf : LocalHomeomorphismAt f x) :
    LocalHomeomorphismAt (g ∘ f) x := by
  obtain ⟨e, hx, rfl⟩ := hf
  obtain ⟨e', hx', rfl⟩ := hg
  exact ⟨e.trans e', ⟨hx, hx'⟩, rfl⟩

theorem of_comp_right {g : Y → Z} (h : LocalHomeomorphismAt (g ∘ f) x)
    (hf : LocalHomeomorphismAt f x) :
    LocalHomeomorphismAt g (f x) :=
  (iff_singleton.mp h).of_comp_right (iff_singleton.mp hf) _ ⟨x, rfl, rfl⟩

theorem of_comp_left {g : Y → Z} (h : LocalHomeomorphismAt (g ∘ f) x)
    (hg : LocalHomeomorphismAt g (f x))
    (hf : ContinuousAt f x) : LocalHomeomorphismAt f x := by
  rw [iff_singleton] at *
  exact h.of_comp_left (by rwa [image_singleton]) (by simpa)

theorem prodMap {g : Z → W} {z : Z} (hf : LocalHomeomorphismAt f x) (hg : LocalHomeomorphismAt g z) :
    LocalHomeomorphismAt (Prod.map f g) (x, z) := by
  obtain ⟨e, hx, rfl⟩ := hf
  obtain ⟨e', hz, rfl⟩ := hg
  exact ⟨e.prod e', ⟨hx, hz⟩, rfl⟩

theorem partialHomeomorph_of_inverse {g : Y → X}
    (hf : ∀ᶠ z in 𝓝 x, ContinuousAt f z)
    (hg : ∀ᶠ w in 𝓝 (f x), ContinuousAt g w)
    (hl : ∀ᶠ z in 𝓝 x, g (f z) = z)
    (hr : ∀ᶠ w in 𝓝 (f x), f (g w) = w) :
    ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ f = e ∧ g = e.symm := by
  obtain ⟨s, sf, hs, sx⟩ := eventually_nhds_iff.mp (hf.and hl)
  obtain ⟨t, tg, ht, tx⟩ := eventually_nhds_iff.mp (hg.and hr)
  have cf : ContinuousOn f s := fun _ hz ↦ (sf _ hz).1.continuousWithinAt
  have cg : ContinuousOn g t := fun _ hz ↦ (tg _ hz).1.continuousWithinAt
  let e : OpenPartialHomeomorph X Y :=
    { toFun := f
      invFun := g
      source := s ∩ f ⁻¹' t
      target := t ∩ g ⁻¹' s
      map_source' := fun z hz ↦ ⟨hz.2, show g (f z) ∈ s from (sf z hz.1).2.symm ▸ hz.1⟩
      map_target' := fun w hw ↦ ⟨hw.2, show f (g w) ∈ t from (tg w hw.1).2.symm ▸ hw.1⟩
      left_inv' := fun _ hz ↦ (sf _ hz.1).2
      right_inv' := fun _ hw ↦ (tg _ hw.1).2
      open_source := cf.isOpen_inter_preimage hs ht
      open_target := cg.isOpen_inter_preimage ht hs
      continuousOn_toFun := cf.mono inter_subset_left
      continuousOn_invFun := cg.mono inter_subset_left }
  exact ⟨e, ⟨sx, tx⟩, rfl, rfl⟩

theorem of_inverse {g : Y → X}
    (hf : ∀ᶠ z in 𝓝 x, ContinuousAt f z)
    (hg : ∀ᶠ w in 𝓝 (f x), ContinuousAt g w)
    (hl : ∀ᶠ z in 𝓝 x, g (f z) = z)
    (hr : ∀ᶠ w in 𝓝 (f x), f (g w) = w) :
    LocalHomeomorphismAt f x := by
  obtain ⟨e, hx, hfe, _⟩ := partialHomeomorph_of_inverse hf hg hl hr
  exact ⟨e, hx, hfe⟩

theorem of_map_nhds (hf : ∀ᶠ z in 𝓝 x, map f (𝓝 z) = 𝓝 (f z))
    (hs : s ∈ 𝓝 x) (hi : InjOn f s) : LocalHomeomorphismAt f x := by
  obtain ⟨u, huf, hu, ux⟩ := eventually_nhds_iff.mp (hf.and (show ∀ᶠ z in 𝓝 x, z ∈ s from hs))
  rw [iff_isOpenEmbedding_restrict]
  refine ⟨u, hu.mem_nhds ux, isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨continuousOn_iff_continuous_domRestrict.mp ?_,
     injOn_iff_injective.mp (hi.mono (fun _ h ↦ (huf _ h).2)), ?_⟩⟩
  · exact continuousOn_of_forall_continuousAt fun _ h ↦ (huf _ h).1.le
  · intro t ht
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    change _ ∈ 𝓝 (f z)
    rw [← (huf z z.property).1]
    exact mem_map_iff_exists_image.mpr ⟨Subtype.val '' t,
      (hu.isOpenMap_subtype_val t ht).mem_nhds ⟨z, hz, rfl⟩,
      by rw [image_image]; exact Subset.rfl⟩

/-- A left inverse germ is automatically an inverse germ. -/
theorem of_left {g : Y → X} (hf : LocalHomeomorphismAt f x)
    (hl : ∀ᶠ z in 𝓝 x, g (f z) = z) :
    LocalHomeomorphismAt g (f x) ∧ ∀ᶠ w in 𝓝 (f x), f (g w) = w :=
  ⟨(LocalHomeomorphismAt.id.congr (show g ∘ f =ᶠ[𝓝 x] id from hl)).of_comp_right hf,
    hf.eventually_iff.mpr (hl.mono (fun _ hz ↦ congrArg f hz))⟩

theorem left_of_right {g : Y → X} (hf : LocalHomeomorphismAt f x)
    (hg : Tendsto g (𝓝 (f x)) (𝓝 x))
    (hr : ∀ᶠ w in 𝓝 (f x), f (g w) = w) :
    ∀ᶠ z in 𝓝 x, g (f z) = z :=
  (hf.cancel_iff (hg.comp hf.continuousAt) tendsto_id).mp
    (hf.continuousAt.eventually hr)

theorem isOpen_image (hs : IsOpen s) (hf : ∀ z ∈ s, LocalHomeomorphismAt f z) :
    IsOpen (f '' s) :=
  isOpen_iff_mem_nhds.mpr (by rintro _ ⟨z, hz, rfl⟩; exact (hf z hz).image_mem (hs.mem_nhds hz))

end LocalHomeomorphismAt
end Yamabe.Manifolds

end

end OAI
