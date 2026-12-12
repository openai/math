module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.Full
import OAI.NumberTheory.Transcendence.Exponential.Siegel.Sampling

/-!
# Transfer of compact sets, and sub-slice level compatibility

The Sp(ℤ) action transports slices. By the rational projector argument,
only finitely many translates can meet any given compact subset of Siegel
space.

1. A compact set intersected with each such translate can be pulled back
   to the original slice. This gives the transfer property, for full level.
   It then also holds for commensurable levels.
2. For nested slices, the stabilizer of the smaller slice thus makes only
   finitely many translates of the larger slice: all these translate-loci
   contain any given point of the smaller. Thus this stabilizer virtually
   acts on the larger slice too.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets

open Exponential.Siegel Groups
open scoped Matrix.Norms.Elementwise

variable {g : ℕ} {D E : Loc g}

lemma finite_translates (D : Loc g) {K : Set (Mat g)} (hc : IsCompact K)
    (hs : ∀ τ ∈ K, IsSiegel τ) :
    {L | (loc L ∩ K).Nonempty ∧ ∃ γ : Gamma g, γ.slice D = L}.Finite := by
  by_cases h : (loc D).Nonempty
  · obtain ⟨z,hz⟩ := h
    obtain ⟨d,hd⟩ := Loc.exists_projDen hz
    apply (Loc.finite_projDen hc hs d).subset
    rintro _ ⟨he,γ,rfl⟩
    exact ⟨hd.slice hz γ,he⟩
  · refine Set.finite_empty.subset ?_
    rintro _ ⟨⟨τ,hτ,-⟩,γ,rfl⟩
    exact (h ⟨_,γ.inv_act_mem hτ⟩).elim

lemma same_slice_stab {α β : Gamma g} (h : α.slice D = β.slice D) :
    α * β⁻¹ ∈ stab D :=
  mem_stab_of_slice (by rw [Gamma.mul_slice,h,← Gamma.mul_slice,mul_inv_cancel,Gamma.one_slice])

lemma transfer_full {K : Set (Mat g)} (hc : IsCompact K)
    (hs : ∀ τ ∈ K, IsSiegel τ) (D : Loc g) :
    ∃ L : Set (Dom D), IsCompact L ∧
      ∀ (τ : Dom D) (γ : Gamma g), γ.act τ.val ∈ K → ∃ e ∈ fullLevel D, e τ ∈ L := by
  let T := {J | (loc J ∩ K).Nonempty ∧ ∃ γ : Gamma g, γ.slice D = J}
  have : Finite T := (finite_translates D hc hs).to_subtype
  choose α ha using fun J : T => J.prop.2
  let X (J : T) := loc J.val ∩ K
  let f (J : T) (z : X J) : Dom D :=
    ⟨_,(α J).inv_act_mem (τ := z.val) (by rw [ha]; exact z.prop.1)⟩
  refine ⟨⋃ J, Set.range (f J), isCompact_iUnion fun J => ?_, ?_⟩
  · have : CompactSpace (X J) :=
      isCompact_iff_compactSpace.mp (SliceAtlas.compact_slice hc hs J.val)
    exact isCompact_range (continuous_induced_rng.mpr
      (continuous_iff_continuousAt.mpr fun z =>
        ((α J)⁻¹.analytic z.prop.1.1).continuousAt.comp continuous_subtype_val.continuousAt))
  intro τ γ hγ
  let z : ↥(loc (γ.slice D) ∩ K : Set _) := ⟨_,γ.act_mem τ.prop,hγ⟩
  let J : T := ⟨_,⟨z.val,z.prop⟩,γ,rfl⟩
  let b : stab D := ⟨_, same_slice_stab (α := γ) (ha J).symm⟩
  refine ⟨stabAction D (b⁻¹), by rw [← stabAction_range]; exact ⟨_,rfl⟩,
    Set.mem_iUnion.mpr ⟨J,z,Subtype.ext ?_⟩⟩
  rw [stabAction_apply, Subgroup.coe_inv, inv_inv]
  exact (Gamma.mul_act γ _ τ.prop.1).symm

lemma transfer_level {K : Set (Mat g)} (hc : IsCompact K)
    (hs : ∀ τ ∈ K, IsSiegel τ) {Γ : Level D} (hΓ : VLe (fullLevel D) Γ) :
    ∃ L : Set (Dom D), IsCompact L ∧
      ∀ (τ : Dom D) (γ : Gamma g), γ.act τ.val ∈ K → ∃ e ∈ Γ, e τ ∈ L := by
  obtain ⟨L,hL,hl⟩ := transfer_full hc hs D
  let Q := fullLevel D ⧸ Γ.subgroupOf (fullLevel D)
  have : Finite Q := hΓ.finite
  refine ⟨⋃ q : Q, (q.out.val⁻¹ : Equiv.Perm _) '' L, isCompact_iUnion (fun q =>
    hL.image (continuous_iff_continuousAt.mpr fun τ =>
      (hol_fullLevel D ((fullLevel D).inv_mem q.out.prop) τ).continuousAt)), ?_⟩
  intro τ γ h
  obtain ⟨e,he,hm⟩ := hl τ γ h
  let q : Q := (⟨e,he⟩ : fullLevel D)
  refine ⟨q.out.val⁻¹ * e, ?_, Set.mem_iUnion.mpr ⟨q,_,hm,rfl⟩⟩
  change q.out⁻¹ * ⟨e,he⟩ ∈ Γ.subgroupOf (fullLevel D)
  exact QuotientGroup.eq.mp (q.out_eq)

lemma stab_vle (h : loc E ⊆ loc D) (he : (loc E).Nonempty) :
    VLe (stab E) (stab D) := by
  obtain ⟨z,hz⟩ := he
  refine VLe.of_finite_range (fun γ => γ.val⁻¹.slice D) ?_ ?_
  · refine (finite_translates D (isCompact_singleton (x := z))
      (by simpa using hz.1)).subset ?_
    rintro _ ⟨γ,rfl⟩
    refine ⟨⟨z, ?_, rfl⟩, _,rfl⟩
    obtain ⟨τ,hτ⟩ := (stabAction E γ).surjective ⟨z,hz⟩
    rw [show z = (stabAction E γ τ).val from (congrArg Subtype.val hτ).symm, stabAction_apply]
    exact γ.val⁻¹.act_mem (h τ.prop)
  · intro α β h
    simpa using same_slice_stab h

theorem CompactTransfer.assemblyStep : CompactTransfer where
  transfer hΓ _ hc hs := transfer_level hc hs hΓ.commensurable.vle'
  common {g} {D} {E} {Γ} hΓ h he := by
    let Λ := (Γ.comap (stabAction D)).map (stab D).subtype
    have hv : VLe (stab E) Λ := by
      apply (stab_vle h he).trans
      have hx : VLe ⊤ (Γ.comap (stabAction D)) := (VLe.map_iff _).mp (by
        rw [← MonoidHom.range_eq_map, stabAction_range]
        exact hΓ.commensurable.vle')
      simpa [← MonoidHom.range_eq_map] using hx.map (stab D).subtype
    let Δ := (Λ.subgroupOf (stab E)).map (stabAction E)
    have hd : VLe (fullLevel E) Δ := by
      have hx : VLe ⊤ (Λ.subgroupOf (stab E)) := by simpa using hv.comap (stab E).subtype
      simpa [← MonoidHom.range_eq_map, stabAction_range] using hx.map (stabAction E)
    have hle : Δ ≤ fullLevel E := by rw [← stabAction_range]; exact Subgroup.map_le_range _ _
    have inc : ∀ e ∈ Δ, ∃ f ∈ Γ, ∀ τ, Set.inclusion h (e τ) = f (Set.inclusion h τ) := by
      rintro _ ⟨γ,hγ,rfl⟩
      obtain ⟨δ,hδ,heq⟩ := show γ.val ∈ Λ from hγ
      refine ⟨stabAction D δ,hδ,fun τ => Subtype.ext ?_⟩
      change (stabAction E γ τ).val = _
      rw [stabAction_apply, stabAction_apply, show δ.val = γ.val from heq]
    refine ⟨Δ,⟨(hd.commensurable_of_le hle).symm,fun e he' => hol_fullLevel E (hle he'),?_,?_⟩,inc⟩
    · intro e he' τ heτ
      obtain ⟨f,hf,hef⟩ := inc e he'
      have heq := hΓ.free f hf (Set.inclusion h τ) (by rw [← hef,heτ])
      exact Equiv.ext fun z => Set.inclusion_injective h (by rw [hef,heq]; rfl)
    · intro e he' τ hc
      obtain ⟨f,hf,hef⟩ := inc e he'
      have hp := hΓ.cm f hf (Set.inclusion h τ) hc
      rw [← hef] at hp
      exact hp

end OAI.NumberTheory.Transcendence.MixedTate.Jets
